import OMAReductions.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

namespace OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H2

open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1
open Turing Computability Equiv StateTransition
open scoped BigOperators

/-! ### Section 1: Pure Deterministic `AddApprox` Algorithm & Approximation Proof -/

private def paramB (num den : ℕ) : ℕ := (2 * den) / num + 1

private def paramS (B : ℕ) : ℕ := 4 * B ^ 4

private lemma paramB_pos (num den : ℕ) : 0 < paramB num den := Nat.succ_pos _

private lemma paramS_pos {B : ℕ} (hB : 0 < B) : 0 < paramS B := by
  unfold paramS; positivity

private lemma three_div_two_paramB_lt (δ : Tolerance) :
    (3 : ℚ) / (2 * (paramB δ.val.num.natAbs δ.val.den : ℚ)) < δ.val := by
  let B := paramB δ.val.num.natAbs δ.val.den
  change (3 : ℚ) / (2 * (B : ℚ)) < δ.val
  have hpos : (0 : ℚ) < δ.val := δ.2
  have hnum_pos : 0 < δ.val.num := Rat.num_pos.mpr hpos
  have hnat_pos : 0 < δ.val.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  have hden_pos : 0 < δ.val.den := δ.val.den_pos
  have hnum_eq : (δ.val.num.natAbs : ℚ) = (δ.val.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnum_pos)]
  have hδ_eq : δ.val = (δ.val.num.natAbs : ℚ) / (δ.val.den : ℚ) := by
    rw [hnum_eq]; exact (Rat.num_div_den δ.val).symm
  have hB_gt : 2 * δ.val.den < B * δ.val.num.natAbs := by
    dsimp [B, paramB]
    have hdiv := Nat.lt_div_mul_add hnat_pos (a := 2 * δ.val.den)
    nlinarith
  have hB_gt_q : (2 : ℚ) * (δ.val.den : ℚ) < (B : ℚ) * (δ.val.num.natAbs : ℚ) := by
    exact_mod_cast hB_gt
  have hB_pos_q : (0 : ℚ) < (B : ℚ) := by
    exact_mod_cast paramB_pos δ.val.num.natAbs δ.val.den
  have hden_pos_q : (0 : ℚ) < (δ.val.den : ℚ) := by exact_mod_cast hden_pos
  rw [hδ_eq, div_lt_div_iff₀ (by positivity) hden_pos_q]
  nlinarith

/-! #### Lexicographic Permutation from a Bucket Assignment -/

private def keyLt {n : ℕ} (f : Fin n → ℕ) (w u : Fin n) : Prop :=
  f w < f u ∨ (f w = f u ∧ w < u)

private instance instDecidableKeyLt {n : ℕ} (f : Fin n → ℕ) (w u : Fin n) :
    Decidable (keyLt f w u) :=
  inferInstanceAs (Decidable (_ ∨ _))

private lemma keyLt_irrefl {n : ℕ} (f : Fin n → ℕ) (u : Fin n) : ¬ keyLt f u u := by
  unfold keyLt; omega

private lemma keyLt_trans {n : ℕ} (f : Fin n → ℕ) {a b c : Fin n}
    (hab : keyLt f a b) (hbc : keyLt f b c) : keyLt f a c := by
  unfold keyLt at *
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

private lemma keyLt_trichotomy {n : ℕ} (f : Fin n → ℕ) (a b : Fin n) :
    keyLt f a b ∨ a = b ∨ keyLt f b a := by
  unfold keyLt
  rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a b with hlt' | heq' | hgt'
    · exact Or.inl (Or.inr ⟨heq, hlt'⟩)
    · exact Or.inr (Or.inl heq')
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hgt'⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private def keyRankVal {n : ℕ} (f : Fin n → ℕ) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => keyLt f w u)).card

private lemma keyRankVal_lt {n : ℕ} (f : Fin n → ℕ) (u : Fin n) : keyRankVal f u < n := by
  unfold keyRankVal
  have hsub : Finset.univ.filter (fun w : Fin n => keyLt f w u) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hu : u ∈ Finset.univ.filter (fun w : Fin n => keyLt f w u) := by
      rw [heq]; exact Finset.mem_univ u
    exact keyLt_irrefl f u (Finset.mem_filter.mp hu).2
  simpa using Finset.card_lt_card hsub

private lemma keyRankVal_strictMono {n : ℕ} (f : Fin n → ℕ) {u v : Fin n}
    (huv : keyLt f u v) : keyRankVal f u < keyRankVal f v := by
  unfold keyRankVal
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact keyLt_trans f hw huv
  · intro heq
    have hu : u ∈ Finset.univ.filter (fun w : Fin n => keyLt f w v) := by simp [huv]
    rw [← heq] at hu
    exact keyLt_irrefl f u (Finset.mem_filter.mp hu).2

private def keyRank {n : ℕ} (f : Fin n → ℕ) (u : Fin n) : Fin n :=
  ⟨keyRankVal f u, keyRankVal_lt f u⟩

private lemma keyRank_injective {n : ℕ} (f : Fin n → ℕ) : Function.Injective (keyRank f) := by
  intro u v huv
  rcases keyLt_trichotomy f u v with hlt | heq | hgt
  · have := keyRankVal_strictMono f hlt
    have hval : keyRankVal f u = keyRankVal f v := congrArg Fin.val huv
    omega
  · exact heq
  · have := keyRankVal_strictMono f hgt
    have hval : keyRankVal f u = keyRankVal f v := congrArg Fin.val huv
    omega

private noncomputable def permOfBuckets {n : ℕ} (f : Fin n → ℕ) : Perm (Fin n) :=
  Equiv.ofBijective (keyRank f) (Finite.injective_iff_bijective.mp (keyRank_injective f))

private lemma permOfBuckets_lt_iff {n : ℕ} (f : Fin n → ℕ) (u v : Fin n) :
    permOfBuckets f u < permOfBuckets f v ↔ keyLt f u v := by
  constructor
  · intro hlt
    rcases keyLt_trichotomy f u v with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · have hgt := keyRankVal_strictMono f h
      have hlt' : keyRankVal f u < keyRankVal f v := hlt
      omega
  · intro h
    exact keyRankVal_strictMono f h

/-! #### Bucket Cost of `bStar` vs `opt` -/

private lemma cost_bStar_le {n B : ℕ} (hn : 0 < n) (_hB : 0 < B)
    (adj : Fin n → Fin n → Bool) (opt : Perm (Fin n)) :
    let bStar : Fin n → ℕ := fun v => B * (opt v).val / n
    2 * (B : ℚ) * (cost adj (permOfBuckets bStar) : ℚ) ≤
      2 * (B : ℚ) * (cost adj opt : ℚ) + (n : ℚ) ^ 2 := by
  intro bStar
  -- Every backward arc (x, y) of permOfBuckets bStar either has bStar y < bStar x (hence opt y < opt x)
  -- or bStar y = bStar x ∧ y < x.
  have hsub :
      (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => adj e.1 e.2 = true ∧ permOfBuckets bStar e.2 < permOfBuckets bStar e.1) ⊆
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => adj e.1 e.2 = true ∧ opt e.2 < opt e.1)) ∪
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => bStar e.1 = bStar e.2 ∧ e.2 < e.1)) := by
    intro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      permOfBuckets_lt_iff, keyLt] at h ⊢
    rcases h with ⟨hadj, hlt | ⟨heq, hyltx⟩⟩
    · left
      refine ⟨hadj, ?_⟩
      by_contra hge
      have hle : (opt x).val ≤ (opt y).val := not_lt.mp hge
      have hdiv : B * (opt x).val / n ≤ B * (opt y).val / n :=
        Nat.div_le_div_right (Nat.mul_le_mul_left B hle)
      dsimp [bStar] at hlt
      omega
    · right
      exact ⟨heq.symm, hyltx⟩
  have hcard : cost adj (permOfBuckets bStar) ≤ cost adj opt +
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => bStar e.1 = bStar e.2 ∧ e.2 < e.1)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- Bound the within-bucket pairs: for each x, at most (n - 1) / B other y have bStar y = bStar x.
  -- In fact, 2 * #{(x, y) | bStar x = bStar y ∧ y < x} = #{(x, y) | bStar x = bStar y ∧ x ≠ y} ≤ n * ((n - 1) / B).
  have hdouble :
      2 * ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => bStar e.1 = bStar e.2 ∧ e.2 < e.1)).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => bStar e.1 = bStar e.2 ∧ e.1 ≠ e.2)).card := by
    let A := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => bStar e.1 = bStar e.2 ∧ e.2 < e.1)
    let A' := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => bStar e.1 = bStar e.2 ∧ e.1 < e.2)
    have hdisj : Disjoint A A' := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [A, A', Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hunion : A ∪ A' = (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => bStar e.1 = bStar e.2 ∧ e.1 ≠ e.2) := by
      ext ⟨x, y⟩
      simp only [A, A', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, ne_of_gt h2⟩
        · exact ⟨h1, ne_of_lt h2⟩
      · rintro ⟨h1, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨h1, hlt⟩
        · exact Or.inl ⟨h1, hgt⟩
    have hcard_eq : A'.card = A.card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro ⟨x, y⟩ h
        simp only [A, A', Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact ⟨h.1.symm, h.2⟩
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨x, y⟩ h
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ⟨(y, x), by simp [A', h.1.symm, h.2], rfl⟩
    change 2 * A.card = _
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    omega
  have hfiber : ∀ x : Fin n,
      B * (Finset.univ.filter (fun y : Fin n => bStar x = bStar y ∧ x ≠ y)).card ≤ n := by
    intro x
    let Sx := Finset.univ.filter (fun y : Fin n => bStar x = bStar y)
    have hcard_sub : (Finset.univ.filter (fun y : Fin n => bStar x = bStar y ∧ x ≠ y)).card + 1 = Sx.card := by
      have hx : x ∈ Sx := by simp [Sx]
      have heq : Finset.univ.filter (fun y : Fin n => bStar x = bStar y ∧ x ≠ y) = Sx.erase x := by
        ext y; simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
      rw [heq, Finset.card_erase_add_one hx]
    have hne : Sx.Nonempty := ⟨x, by simp [Sx]⟩
    let img := Sx.image (fun y : Fin n => (opt y).val)
    have himg_card : img.card = Sx.card :=
      Finset.card_image_of_injective Sx (fun a b h => opt.injective (Fin.ext h))
    have himg_ne : img.Nonempty := hne.image _
    let lo := img.min' himg_ne
    let hi := img.max' himg_ne
    have hlo_mem : lo ∈ img := Finset.min'_mem img himg_ne
    have hhi_mem : hi ∈ img := Finset.max'_mem img himg_ne
    obtain ⟨ylo, hylo, hylo_eq⟩ := Finset.mem_image.mp hlo_mem
    obtain ⟨yhi, hyhi, hyhi_eq⟩ := Finset.mem_image.mp hhi_mem
    have hsub_Icc : img ⊆ Finset.Icc lo hi := by
      intro z hz
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le img z hz, Finset.le_max' img z hz⟩
    have hcard_le : img.card ≤ hi - lo + 1 := by
      have := Finset.card_le_card hsub_Icc
      rw [Nat.card_Icc] at this
      omega
    have hlo_b : bStar ylo = bStar x := (Finset.mem_filter.mp hylo).2.symm
    have hhi_b : bStar yhi = bStar x := (Finset.mem_filter.mp hyhi).2.symm
    have hsame_q : B * lo / n = B * hi / n := by
      rw [← hylo_eq, ← hyhi_eq]; exact hlo_b.trans hhi_b.symm
    have hle_lh : lo ≤ hi := Finset.min'_le img hi hhi_mem
    have hdiff : B * (hi - lo) < n := by
      have h1 := Nat.div_add_mod (B * lo) n
      have h2 := Nat.div_add_mod (B * hi) n
      have h3 : B * lo % n < n := Nat.mod_lt _ hn
      have h4 : B * hi % n < n := Nat.mod_lt _ hn
      rw [hsame_q] at h1
      have hmul : B * (hi - lo) = B * hi - B * lo := Nat.mul_sub_left_distrib B hi lo
      omega
    have hcard_le2 : (Finset.univ.filter (fun y : Fin n => bStar x = bStar y ∧ x ≠ y)).card ≤ hi - lo := by
      omega
    calc B * (Finset.univ.filter (fun y : Fin n => bStar x = bStar y ∧ x ≠ y)).card
        ≤ B * (hi - lo) := Nat.mul_le_mul_left B hcard_le2
      _ ≤ n := le_of_lt hdiff
  have hsum_neq :
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => bStar e.1 = bStar e.2 ∧ e.1 ≠ e.2)).card =
      ∑ x : Fin n, (Finset.univ.filter (fun y : Fin n => bStar x = bStar y ∧ x ≠ y)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_
    · intro ⟨x, y⟩ h; simp at h ⊢; exact h
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
    · intro ⟨x, y⟩ h; simp at h; exact ⟨(x, y), by simp [h], rfl⟩
  have hB_bound :
      B * (2 * ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => bStar e.1 = bStar e.2 ∧ e.2 < e.1)).card) ≤ n * n := by
    rw [hdouble, hsum_neq, Finset.mul_sum]
    calc ∑ x : Fin n, B * (Finset.univ.filter (fun y : Fin n => bStar x = bStar y ∧ x ≠ y)).card
        ≤ ∑ _x : Fin n, n := Finset.sum_le_sum (fun x _ => hfiber x)
      _ = n * n := by simp
  have hnat : 2 * B * cost adj (permOfBuckets bStar) ≤ 2 * B * cost adj opt + n * n := by
    have : 2 * B * cost adj (permOfBuckets bStar) ≤
        2 * B * cost adj opt +
          B * (2 * ((Finset.univ : Finset (Fin n × Fin n)).filter
            (fun e => bStar e.1 = bStar e.2 ∧ e.2 < e.1)).card) := by
      have := Nat.mul_le_mul_left (2 * B) hcard
      linarith
    omega
  have hq : ((2 * B * cost adj (permOfBuckets bStar) : ℕ) : ℚ) ≤
      ((2 * B * cost adj opt + n * n : ℕ) : ℚ) := by exact_mod_cast hnat
  push_cast at hq
  nlinarith

/-! #### Sequential Greedy Bucket Placement & Hybrid Telescoping -/

private def pastScore {n : ℕ} (adj : Fin n → Fin n → Bool) (b : Fin n → ℕ) (u : Fin n) (β : ℕ) : ℕ :=
  ∑ w : Fin n, if w < u then
    (if b w ≤ β ∧ adj u w = true then 1 else 0) +
    (if β < b w ∧ adj w u = true then 1 else 0)
  else 0

private def trueFutScore {n : ℕ} (adj : Fin n → Fin n → Bool) (b : Fin n → ℕ) (u : Fin n) (β : ℕ) : ℕ :=
  ∑ w : Fin n, if u < w then
    (if b w < β ∧ adj u w = true then 1 else 0) +
    (if β ≤ b w ∧ adj w u = true then 1 else 0)
  else 0

private def empFutScore {n s : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (u : Fin n) (β : ℕ) : ℕ :=
  ∑ j : Fin s, if u < S j then
    (if g j < β ∧ adj u (S j) = true then 1 else 0) +
    (if β ≤ g j ∧ adj (S j) u = true then 1 else 0)
  else 0

private def hybridScore {n s : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (b : Fin n → ℕ) (u : Fin n) (β : ℕ) : ℕ :=
  s * pastScore adj b u β + n * empFutScore adj S g u β

private def bestBucketFrom {n s : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (b : Fin n → ℕ) (u : Fin n) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, bestB, _ => bestB
  | d + 1, cur, bestB, bestSc =>
    let sc := hybridScore adj S g b u cur
    if sc < bestSc then bestBucketFrom adj S g b u d (cur + 1) cur sc
    else bestBucketFrom adj S g b u d (cur + 1) bestB bestSc

private def bestBucket {n s : ℕ} (B : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (b : Fin n → ℕ) (u : Fin n) : ℕ :=
  bestBucketFrom adj S g b u (B - 1) 1 0 (hybridScore adj S g b u 0)

private lemma bestBucketFrom_spec {n s : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (b : Fin n → ℕ) (u : Fin n)
    (d cur bestB bestSc : ℕ) (hbestSc : bestSc = hybridScore adj S g b u bestB)
    (hbestB : bestB < cur + d) :
    let res := bestBucketFrom adj S g b u d cur bestB bestSc
    res < cur + d ∧
    hybridScore adj S g b u res ≤ bestSc ∧
    ∀ β, cur ≤ β → β < cur + d → hybridScore adj S g b u res ≤ hybridScore adj S g b u β := by
  induction d generalizing cur bestB bestSc with
  | zero =>
    simp only [bestBucketFrom, Nat.add_zero]
    refine ⟨hbestB, by omega, fun β h1 h2 => by omega⟩
  | succ d ih =>
    simp only [bestBucketFrom]
    by_cases hlt : hybridScore adj S g b u cur < bestSc
    · rw [if_pos hlt]
      have hrec := ih (cur + 1) cur (hybridScore adj S g b u cur) rfl (by omega)
      refine ⟨by omega, le_trans hrec.2.1 (le_of_lt hlt), fun β h1 h2 => ?_⟩
      by_cases hβ : β = cur
      · subst hβ; exact hrec.2.1
      · exact hrec.2.2 β (by omega) (by omega)
    · rw [if_neg hlt]
      have hrec := ih (cur + 1) bestB bestSc hbestSc (by omega)
      refine ⟨by omega, hrec.2.1, fun β h1 h2 => ?_⟩
      by_cases hβ : β = cur
      · subst hβ; exact le_trans hrec.2.1 (not_lt.mp hlt)
      · exact hrec.2.2 β (by omega) (by omega)

private lemma bestBucket_spec {n B s : ℕ} (hB : 0 < B) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (b : Fin n → ℕ) (u : Fin n) :
    bestBucket B adj S g b u < B ∧
    ∀ β < B, hybridScore adj S g b u (bestBucket B adj S g b u) ≤ hybridScore adj S g b u β := by
  unfold bestBucket
  have h := bestBucketFrom_spec adj S g b u (B - 1) 1 0 (hybridScore adj S g b u 0) rfl (by omega)
  refine ⟨by omega, fun β hβ => ?_⟩
  by_cases h0 : β = 0
  · subst h0; exact h.2.1
  · exact h.2.2 β (by omega) (by omega)

private def greedyBucketsFrom {n s : ℕ} (B : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) : ℕ → ℕ → (Fin n → ℕ) → (Fin n → ℕ)
  | 0, _, b => b
  | d + 1, k, b =>
    if hk : k < n then
      let β := bestBucket B adj S g b ⟨k, hk⟩
      greedyBucketsFrom B adj S g d (k + 1) (Function.update b ⟨k, hk⟩ β)
    else b

private def greedyBuckets {n s : ℕ} (B : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) : Fin n → ℕ :=
  greedyBucketsFrom B adj S g n 0 (fun _ => 0)

private lemma greedyBucketsFrom_lt_unchanged {n s : ℕ} (B : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (d k : ℕ) (b : Fin n → ℕ) (w : Fin n) (hw : w.val < k) :
    greedyBucketsFrom B adj S g d k b w = b w := by
  induction d generalizing k b with
  | zero => rfl
  | succ d ih =>
    unfold greedyBucketsFrom
    split_ifs with hk
    · rw [ih (k + 1) _ (by omega), Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
    · rfl

private lemma pastScore_congr {n : ℕ} (adj : Fin n → Fin n → Bool) (b₁ b₂ : Fin n → ℕ) (u : Fin n) (β : ℕ)
    (h : ∀ w : Fin n, w < u → b₁ w = b₂ w) :
    pastScore adj b₁ u β = pastScore adj b₂ u β := by
  unfold pastScore
  apply Finset.sum_congr rfl
  intro w _
  by_cases hwu : w < u
  · rw [if_pos hwu, if_pos hwu, h w hwu]
  · rw [if_neg hwu, if_neg hwu]

private lemma greedyBuckets_step_opt {n B s : ℕ} (hB : 0 < B) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (u : Fin n) :
    let b := greedyBuckets B adj S g
    b u < B ∧ ∀ β < B, hybridScore adj S g b u (b u) ≤ hybridScore adj S g b u β := by
  have hgen : ∀ (d k : ℕ) (b₀ : Fin n → ℕ), k + d = n → k ≤ u.val →
      let b := greedyBucketsFrom B adj S g d k b₀
      b u < B ∧ ∀ β < B, hybridScore adj S g b u (b u) ≤ hybridScore adj S g b u β := by
    intro d
    induction d with
    | zero => intro k _ hkd hku; have := u.isLt; omega
    | succ d ih =>
      intro k b₀ hkd hku
      have hk : k < n := by omega
      by_cases heq : k = u.val
      · have hueq : (⟨k, hk⟩ : Fin n) = u := Fin.ext heq
        let β := bestBucket B adj S g b₀ u
        have hspec := bestBucket_spec hB adj S g b₀ u
        have hstep : greedyBucketsFrom B adj S g (d + 1) k b₀ =
            greedyBucketsFrom B adj S g d (k + 1) (Function.update b₀ u β) := by
          simp only [greedyBucketsFrom, dif_pos hk, hueq, β]
        dsimp only
        rw [hstep]
        have hbu : greedyBucketsFrom B adj S g d (k + 1) (Function.update b₀ u β) u = β := by
          rw [greedyBucketsFrom_lt_unchanged B adj S g d (k + 1) _ u (by omega), Function.update_self]
        have hpast : ∀ γ, pastScore adj (greedyBucketsFrom B adj S g d (k + 1) (Function.update b₀ u β)) u γ =
            pastScore adj b₀ u γ := by
          intro γ
          apply pastScore_congr
          intro w hwu
          rw [greedyBucketsFrom_lt_unchanged B adj S g d (k + 1) _ w (by have : w.val < u.val := hwu; omega),
            Function.update_of_ne (ne_of_lt hwu)]
        rw [hbu]
        refine ⟨hspec.1, fun γ hγ => ?_⟩
        unfold hybridScore
        rw [hpast β, hpast γ]
        exact hspec.2 γ hγ
      · have hstep : greedyBucketsFrom B adj S g (d + 1) k b₀ =
            greedyBucketsFrom B adj S g d (k + 1) (Function.update b₀ ⟨k, hk⟩ (bestBucket B adj S g b₀ ⟨k, hk⟩)) := by
          simp only [greedyBucketsFrom, dif_pos hk]
        dsimp only; rw [hstep]
        exact ih (k + 1) _ (by omega) (by omega)
  exact hgen n 0 (fun _ => 0) (by omega) (Nat.zero_le _)

/-! #### Cost Change on Updating One Vertex's Bucket -/

private def oldCostAt {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) (u : Fin n) : ℕ :=
  ∑ w : Fin n,
    ((if w ≠ u ∧ π w < π u ∧ adj u w = true then 1 else 0) +
     (if w ≠ u ∧ π u < π w ∧ adj w u = true then 1 else 0))

private lemma cost_eq_sum_outside_add_at {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (u : Fin n) :
    cost adj π =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)).card +
      oldCostAt adj π u := by
  unfold cost oldCostAt
  have hpart :
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => adj e.1 e.2 = true ∧ π e.2 < π e.1)) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)) ∪
      (((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 = u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)) ∪
       ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 = u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨ha, hlt⟩
      by_cases hx : x = u <;> by_cases hy : y = u
      · subst hx; subst hy; exact absurd hlt (lt_irrefl _)
      · exact Or.inr (Or.inl ⟨hx, hy, ha, hlt⟩)
      · exact Or.inr (Or.inr ⟨hx, hy, ha, hlt⟩)
      · exact Or.inl ⟨hx, hy, ha, hlt⟩
    · rintro (⟨_, _, ha, hlt⟩ | ⟨_, _, ha, hlt⟩ | ⟨_, _, ha, hlt⟩) <;> exact ⟨ha, hlt⟩
  have hd1 : Disjoint
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1))
      (((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 = u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)) ∪
       ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 = u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1))) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
    rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · exact h1.1 rfl
    · exact h1.2.1 rfl
  have hd2 : Disjoint
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 = u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1))
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 = u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [← Finset.card_filter]
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨rfl, hy, ha, hlt⟩
      exact ⟨hy, hlt, ha⟩
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.1.trans h₂.1.symm) heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(u, w), by simp [hw.1, hw.2.1, hw.2.2], rfl⟩
  · rw [← Finset.card_filter]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨hx, rfl, ha, hlt⟩
      exact ⟨hx, hlt, ha⟩
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext heq (h₁.2.1.trans h₂.2.1.symm)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(w, u), by simp [hw.1, hw.2.1, hw.2.2], rfl⟩

private lemma cost_permOfBuckets_update_delta {n : ℕ} (adj : Fin n → Fin n → Bool)
    (h : Fin n → ℕ) (u : Fin n) (β : ℕ) :
    cost adj (permOfBuckets (Function.update h u β)) + (pastScore adj h u (h u) + trueFutScore adj h u (h u)) =
      cost adj (permOfBuckets h) + (pastScore adj h u β + trueFutScore adj h u β) := by
  let h' := Function.update h u β
  have hcost_split : ∀ (f : Fin n → ℕ),
      cost adj (permOfBuckets f) =
        ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ keyLt f e.2 e.1)).card +
        (pastScore adj f u (f u) + trueFutScore adj f u (f u)) := by
    intro f
    have h1 := cost_eq_sum_outside_add_at adj (permOfBuckets f) u
    rw [h1]
    congr 1
    · congr 1; ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, permOfBuckets_lt_iff]
    · unfold oldCostAt pastScore trueFutScore
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rcases lt_trichotomy w u with hlt | rfl | hgt
      · have hne : w ≠ u := ne_of_lt hlt
        have hnlt : ¬ u < w := not_lt_of_gt hlt
        simp only [hne, ne_eq, not_false_eq_true, true_and, hlt, hnlt, ↓reduceIte, Nat.add_zero,
          permOfBuckets_lt_iff, keyLt]
        have h1 : (f w < f u ∨ f w = f u ∧ True) ↔ f w ≤ f u := by
          simp only [and_true]; omega
        have h2 : (f u < f w ∨ f u = f w ∧ False) ↔ f u < f w := by
          simp
        congr 1
        · exact if_congr (and_congr_left' h1) rfl rfl
        · exact if_congr (and_congr_left' h2) rfl rfl
      · simp
      · have hne : w ≠ u := ne_of_gt hgt
        have hnlt : ¬ w < u := not_lt_of_gt hgt
        simp only [hne, ne_eq, not_false_eq_true, true_and, hgt, hnlt, ↓reduceIte, Nat.zero_add,
          permOfBuckets_lt_iff, keyLt]
        have h1 : (f w < f u ∨ f w = f u ∧ False) ↔ f w < f u := by
          simp
        have h2 : (f u < f w ∨ f u = f w ∧ True) ↔ f u ≤ f w := by
          simp only [and_true]; omega
        congr 1
        · exact if_congr (and_congr_left' h1) rfl rfl
        · exact if_congr (and_congr_left' h2) rfl rfl
  have hsame :
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ keyLt h' e.2 e.1)).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ keyLt h e.2 e.1)).card := by
    congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hy, ha, hk⟩
      exact ⟨hx, hy, ha, by simpa [h', keyLt, Function.update_of_ne hx, Function.update_of_ne hy] using hk⟩
    · rintro ⟨hx, hy, ha, hk⟩
      exact ⟨hx, hy, ha, by simpa [h', keyLt, Function.update_of_ne hx, Function.update_of_ne hy] using hk⟩
  have hpast' : pastScore adj h' u (h' u) = pastScore adj h u β := by
    simp only [h', Function.update_self]
    exact pastScore_congr adj _ h u β (fun w hw => Function.update_of_ne (ne_of_lt hw) β h)
  have hfut' : trueFutScore adj h' u (h' u) = trueFutScore adj h u β := by
    simp only [h', Function.update_self, trueFutScore]
    apply Finset.sum_congr rfl
    intro w _
    by_cases huw : u < w
    · rw [if_pos huw, if_pos huw, Function.update_of_ne (ne_of_gt huw)]
    · rw [if_neg huw, if_neg huw]
  rw [hcost_split h', hcost_split h, hsame, hpast', hfut']
  omega

private lemma hybrid_telescoping {n B s : ℕ} (hB : 0 < B) (adj : Fin n → Fin n → Bool)
    (bStar : Fin n → ℕ) (hbStar : ∀ v, bStar v < B) (S : Fin s → Fin n) :
    let g : Fin s → ℕ := fun j => bStar (S j)
    let b := greedyBuckets B adj S g
    (s : ℚ) * ((cost adj (permOfBuckets b) : ℚ) - (cost adj (permOfBuckets bStar) : ℚ)) ≤
      2 * ∑ u : Fin n, ∑ β : Fin B,
        |(n : ℚ) * (empFutScore adj S g u β.val : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β.val : ℚ)| := by
  intro g b
  let H : ℕ → Fin n → ℕ := fun t w => if w.val < t then b w else bStar w
  have hH0 : H 0 = bStar := by funext w; simp [H]
  have hHn : H n = b := by funext w; simp [H, w.isLt]
  have hstep : ∀ (t : ℕ) (ht : t < n),
      let u : Fin n := ⟨t, ht⟩
      (s : ℚ) * ((cost adj (permOfBuckets (H (t + 1))) : ℚ) - (cost adj (permOfBuckets (H t)) : ℚ)) ≤
        2 * ∑ β : Fin B,
          |(n : ℚ) * (empFutScore adj S g u β.val : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β.val : ℚ)| := by
    intro t ht u
    have hupd : H (t + 1) = Function.update (H t) u (b u) := by
      funext w
      by_cases hwu : w = u
      · subst hwu; simp [H, u]
      · rw [Function.update_of_ne hwu]
        have hne : w.val ≠ t := fun h => hwu (Fin.ext h)
        simp only [H]
        by_cases hlt : w.val < t
        · rw [if_pos (by omega), if_pos hlt]
        · rw [if_neg (by omega), if_neg hlt]
    have hHu : H t u = bStar u := by simp [H, u]
    have hdelta := cost_permOfBuckets_update_delta adj (H t) u (b u)
    rw [← hupd, hHu] at hdelta
    have hpast_eq : ∀ γ, pastScore adj (H t) u γ = pastScore adj b u γ := by
      intro γ; apply pastScore_congr; intro w hwu
      have : w.val < t := hwu
      simp [H, this]
    have hfut_eq : ∀ γ, trueFutScore adj (H t) u γ = trueFutScore adj bStar u γ := by
      intro γ; unfold trueFutScore; apply Finset.sum_congr rfl; intro w _
      by_cases huw : u < w
      · have : ¬ w.val < t := by have : t < w.val := huw; omega
        rw [if_pos huw, if_pos huw]
        simp only [H, if_neg this]
      · rw [if_neg huw, if_neg huw]
    rw [hpast_eq (bStar u), hpast_eq (b u), hfut_eq (bStar u), hfut_eq (b u)] at hdelta
    have hopt := greedyBuckets_step_opt hB adj S g u
    have hmin_le : hybridScore adj S g b u (b u) ≤ hybridScore adj S g b u (bStar u) :=
      hopt.2 (bStar u) (hbStar u)
    have hdelta_q :
        (cost adj (permOfBuckets (H (t + 1))) : ℚ) +
          ((pastScore adj b u (bStar u) : ℚ) + (trueFutScore adj bStar u (bStar u) : ℚ)) =
        (cost adj (permOfBuckets (H t)) : ℚ) +
          ((pastScore adj b u (b u) : ℚ) + (trueFutScore adj bStar u (b u) : ℚ)) := by
      exact_mod_cast hdelta
    have hdelta_s :
        (s : ℚ) * ((cost adj (permOfBuckets (H (t + 1))) : ℚ) - (cost adj (permOfBuckets (H t)) : ℚ)) =
          (s : ℚ) * ((pastScore adj b u (b u) : ℚ) - (pastScore adj b u (bStar u) : ℚ)) +
          (s : ℚ) * ((trueFutScore adj bStar u (b u) : ℚ) - (trueFutScore adj bStar u (bStar u) : ℚ)) := by
      have : (cost adj (permOfBuckets (H (t + 1))) : ℚ) - (cost adj (permOfBuckets (H t)) : ℚ) =
          ((pastScore adj b u (b u) : ℚ) - (pastScore adj b u (bStar u) : ℚ)) +
          ((trueFutScore adj bStar u (b u) : ℚ) - (trueFutScore adj bStar u (bStar u) : ℚ)) := by
        linarith
      rw [this, mul_add]
    have hmin_q :
        (s : ℚ) * (pastScore adj b u (b u) : ℚ) + (n : ℚ) * (empFutScore adj S g u (b u) : ℚ) ≤
        (s : ℚ) * (pastScore adj b u (bStar u) : ℚ) + (n : ℚ) * (empFutScore adj S g u (bStar u) : ℚ) := by
      exact_mod_cast hmin_le
    have hdiff :
        (s : ℚ) * ((cost adj (permOfBuckets (H (t + 1))) : ℚ) - (cost adj (permOfBuckets (H t)) : ℚ)) ≤
          ((s : ℚ) * (trueFutScore adj bStar u (b u) : ℚ) - (n : ℚ) * (empFutScore adj S g u (b u) : ℚ)) +
          ((n : ℚ) * (empFutScore adj S g u (bStar u) : ℚ) - (s : ℚ) * (trueFutScore adj bStar u (bStar u) : ℚ)) := by
      linarith
    let err : Fin B → ℚ := fun β =>
      |(n : ℚ) * (empFutScore adj S g u β.val : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β.val : ℚ)|
    have h1 : (s : ℚ) * (trueFutScore adj bStar u (b u) : ℚ) - (n : ℚ) * (empFutScore adj S g u (b u) : ℚ) ≤
        err ⟨b u, hopt.1⟩ := by
      dsimp only [err]; rw [abs_sub_comm]; exact le_abs_self _
    have h2 : (n : ℚ) * (empFutScore adj S g u (bStar u) : ℚ) - (s : ℚ) * (trueFutScore adj bStar u (bStar u) : ℚ) ≤
        err ⟨bStar u, hbStar u⟩ :=
      le_abs_self _
    have h3 : err ⟨b u, hopt.1⟩ ≤ ∑ β : Fin B, err β :=
      Finset.single_le_sum (f := err) (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨b u, hopt.1⟩ : Fin B))
    have h4 : err ⟨bStar u, hbStar u⟩ ≤ ∑ β : Fin B, err β :=
      Finset.single_le_sum (f := err) (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨bStar u, hbStar u⟩ : Fin B))
    linarith
  have htele :
      (s : ℚ) * ((cost adj (permOfBuckets (H n)) : ℚ) - (cost adj (permOfBuckets (H 0)) : ℚ)) =
      ∑ i : Fin n, (s : ℚ) * ((cost adj (permOfBuckets (H (i.val + 1))) : ℚ) - (cost adj (permOfBuckets (H i.val)) : ℚ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => (s : ℚ) * ((cost adj (permOfBuckets (H (t + 1))) : ℚ) - (cost adj (permOfBuckets (H t)) : ℚ)))]
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun t => (cost adj (permOfBuckets (H t)) : ℚ))]
  rw [← hHn, ← hH0, htele, Finset.mul_sum]
  exact Finset.sum_le_sum (fun u _ => hstep u.val u.isLt)

/-! #### Pure-ℚ Second-Moment Variance & Cauchy-Schwarz Sampling Bound -/

private lemma sum_centered_sq_le {n s : ℕ} (f : Fin n → ℚ)
    (hf : ∀ v : Fin n, 0 ≤ f v ∧ f v ≤ 1) :
    let μ : ℚ := ∑ v : Fin n, f v
    ∑ S : Fin s → Fin n, ((n : ℚ) * (∑ j : Fin s, f (S j)) - (s : ℚ) * μ) ^ 2 ≤
      ((n ^ s : ℕ) : ℚ) * (s : ℚ) * (n : ℚ) ^ 2 := by
  intro μ
  let g : Fin n → ℚ := fun v => (n : ℚ) * f v - μ
  have hg_sum : ∑ v : Fin n, g v = 0 := by
    dsimp [g, μ]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hg_sq : ∑ v : Fin n, (g v) ^ 2 ≤ (n : ℚ) ^ 3 := by
    have hμ_nn : 0 ≤ μ := Finset.sum_nonneg (fun v _ => (hf v).1)
    have hμ_le : μ ≤ (n : ℚ) := by
      calc μ ≤ ∑ _v : Fin n, (1 : ℚ) := Finset.sum_le_sum (fun v _ => (hf v).2)
        _ = (n : ℚ) := by simp
    calc ∑ v : Fin n, (g v) ^ 2
        ≤ ∑ _v : Fin n, (n : ℚ) ^ 2 := by
          apply Finset.sum_le_sum; intro v _
          have h1 : 0 ≤ (n : ℚ) * f v := mul_nonneg (Nat.cast_nonneg n) (hf v).1
          have h2 : (n : ℚ) * f v ≤ (n : ℚ) := by
            simpa using mul_le_mul_of_nonneg_left (hf v).2 (Nat.cast_nonneg n)
          dsimp [g]; nlinarith
      _ = (n : ℚ) ^ 3 := by simp [pow_succ]; ring
  have hrewrite : ∀ S : Fin s → Fin n,
      ((n : ℚ) * (∑ j : Fin s, f (S j)) - (s : ℚ) * μ) ^ 2 =
        ∑ j₁ : Fin s, ∑ j₂ : Fin s, g (S j₁) * g (S j₂) := by
    intro S
    have h1 : (n : ℚ) * (∑ j : Fin s, f (S j)) - (s : ℚ) * μ = ∑ j : Fin s, g (S j) := by
      dsimp [g]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [h1, sq, Finset.sum_mul_sum]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  have hcomm : ∀ j₁ : Fin s,
      (∑ S : Fin s → Fin n, ∑ j₂ : Fin s, g (S j₁) * g (S j₂)) =
      ∑ j₂ : Fin s, ∑ S : Fin s → Fin n, g (S j₁) * g (S j₂) :=
    fun _ => Finset.sum_comm
  simp_rw [hcomm]
  have hpair : ∀ j₁ j₂ : Fin s,
      (∑ S : Fin s → Fin n, g (S j₁) * g (S j₂)) =
        if j₁ = j₂ then ((n ^ (s - 1) : ℕ) : ℚ) * ∑ v : Fin n, (g v) ^ 2 else 0 := by
    intro j₁ j₂
    by_cases heq : j₁ = j₂
    · subst heq
      rw [if_pos rfl]
      let e : (Fin s → Fin n) ≃ (Fin n × ({k : Fin s // k ≠ j₁} → Fin n)) :=
        { toFun := fun S => (S j₁, fun k => S k.val)
          invFun := fun p k => if hk : k = j₁ then p.1 else p.2 ⟨k, hk⟩
          left_inv := fun S => by funext k; by_cases hk : k = j₁ <;> simp [hk]
          right_inv := fun ⟨v, r⟩ => by
            apply Prod.ext
            · simp
            · funext k; simp [k.2] }
      rw [← Equiv.sum_comp e.symm]
      simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte]
      rw [Fintype.sum_prod_type]
      simp_rw [← sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      have hcard_sub : Fintype.card {k : Fin s // k ≠ j₁} = s - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [Fintype.card_fun, Fintype.card_fin, hcard_sub]
    · rw [if_neg heq]
      let e : (Fin s → Fin n) ≃ (Fin n × ({k : Fin s // k ≠ j₁} → Fin n)) :=
        { toFun := fun S => (S j₁, fun k => S k.val)
          invFun := fun p k => if hk : k = j₁ then p.1 else p.2 ⟨k, hk⟩
          left_inv := fun S => by funext k; by_cases hk : k = j₁ <;> simp [hk]
          right_inv := fun ⟨v, r⟩ => by
            apply Prod.ext
            · simp
            · funext k; simp [k.2] }
      rw [← Equiv.sum_comp e.symm]
      simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, dif_neg (Ne.symm heq)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro r _
      dsimp only
      rw [← Finset.sum_mul, hg_sum, zero_mul]
  simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hs : s = 0
  · subst hs; simp
  · have hpow : n * n ^ (s - 1) = n ^ s := by
      have : s = (s - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ, mul_comm]
    calc (s : ℚ) * (((n ^ (s - 1) : ℕ) : ℚ) * ∑ v : Fin n, (g v) ^ 2)
        ≤ (s : ℚ) * (((n ^ (s - 1) : ℕ) : ℚ) * (n : ℚ) ^ 3) := by
          gcongr
      _ = ((n * n ^ (s - 1) : ℕ) : ℚ) * (s : ℚ) * (n : ℚ) ^ 2 := by
          push_cast; ring
      _ = ((n ^ s : ℕ) : ℚ) * (s : ℚ) * (n : ℚ) ^ 2 := by rw [hpow]

private lemma sum_abs_empFut_sub_trueFut_le {n B : ℕ} (hB : 0 < B)
    (adj : Fin n → Fin n → Bool) (bStar : Fin n → ℕ) (u : Fin n) (β : ℕ) :
    let s := paramS B
    let g : (Fin s → Fin n) → Fin s → ℕ := fun S j => bStar (S j)
    ∑ S : Fin s → Fin n,
      |(n : ℚ) * (empFutScore adj S (g S) u β : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β : ℚ)| ≤
      ((n ^ s : ℕ) : ℚ) * (2 * (B : ℚ) ^ 2 * (n : ℚ)) := by
  intro s g
  let f : Fin n → ℚ := fun w =>
    if u < w then
      (if bStar w < β ∧ adj u w = true then (1 : ℚ) else 0) +
      (if β ≤ bStar w ∧ adj w u = true then (1 : ℚ) else 0)
    else 0
  have hf : ∀ w : Fin n, 0 ≤ f w ∧ f w ≤ 1 := by
    intro w; dsimp [f]
    by_cases h1 : u < w
    · rw [if_pos h1]
      by_cases h2 : bStar w < β
      · have h2' : ¬ β ≤ bStar w := not_le.mpr h2
        by_cases h3 : adj u w = true <;> simp [h2, h2', h3]
      · have h2' : β ≤ bStar w := le_of_not_gt h2
        by_cases h3 : adj w u = true <;> simp [h2, h2', h3]
    · rw [if_neg h1]; norm_num
  have hemp : ∀ S : Fin s → Fin n, (empFutScore adj S (g S) u β : ℚ) = ∑ j : Fin s, f (S j) := by
    intro S; unfold empFutScore; push_cast; rfl
  have htrue : (trueFutScore adj bStar u β : ℚ) = ∑ w : Fin n, f w := by
    unfold trueFutScore; push_cast; rfl
  have hsq_sum :
      (∑ S : Fin s → Fin n,
        |(n : ℚ) * (empFutScore adj S (g S) u β : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β : ℚ)|) ^ 2 ≤
      (((n ^ s : ℕ) : ℚ) * (2 * (B : ℚ) ^ 2 * (n : ℚ))) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s → Fin n)))
      (f := fun S : Fin s → Fin n =>
        |(n : ℚ) * (empFutScore adj S (g S) u β : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β : ℚ)|)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, sq_abs] at hcs
    have hvar := sum_centered_sq_le (s := s) f hf
    simp_rw [← hemp, ← htrue] at hvar
    have hs_eq : (s : ℚ) = (2 * (B : ℚ) ^ 2) ^ 2 := by
      dsimp [s, paramS]; push_cast; ring
    calc (∑ S : Fin s → Fin n,
          |(n : ℚ) * (empFutScore adj S (g S) u β : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β : ℚ)|) ^ 2
        ≤ ((n ^ s : ℕ) : ℚ) * ∑ S : Fin s → Fin n,
            ((n : ℚ) * (empFutScore adj S (g S) u β : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β : ℚ)) ^ 2 := hcs
      _ ≤ ((n ^ s : ℕ) : ℚ) * (((n ^ s : ℕ) : ℚ) * (s : ℚ) * (n : ℚ) ^ 2) := by gcongr
      _ = (((n ^ s : ℕ) : ℚ) * (2 * (B : ℚ) ^ 2 * (n : ℚ))) ^ 2 := by rw [hs_eq]; ring
  have hnn1 : 0 ≤ ∑ S : Fin s → Fin n,
      |(n : ℚ) * (empFutScore adj S (g S) u β : ℚ) - (s : ℚ) * (trueFutScore adj bStar u β : ℚ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hnn2 : 0 ≤ ((n ^ s : ℕ) : ℚ) * (2 * (B : ℚ) ^ 2 * (n : ℚ)) := by positivity
  exact (sq_le_sq₀ hnn1 hnn2).mp hsq_sum

private lemma exists_good_sample_and_guess (δ : Tolerance) {n : ℕ} (hn : 0 < n)
    (adj : Fin n → Fin n → Bool) (opt : Perm (Fin n)) :
    let B := paramB δ.val.num.natAbs δ.val.den
    let s := paramS B
    ∃ (S : Fin s → Fin n) (g : Fin s → Fin B),
      (cost adj (permOfBuckets (greedyBuckets B adj S (fun j => (g j).val))) : ℚ) ≤
        (cost adj opt : ℚ) + δ.val * (n : ℚ) ^ 2 := by
  intro B s
  have hB : 0 < B := paramB_pos δ.val.num.natAbs δ.val.den
  have hs : 0 < s := paramS_pos hB
  let bStar : Fin n → ℕ := fun v => B * (opt v).val / n
  have hbStar_lt : ∀ v : Fin n, bStar v < B := by
    intro v; dsimp [bStar]
    exact Nat.div_lt_of_lt_mul (by have := (opt v).isLt; nlinarith)
  have hsum_tele :
      ∑ S : Fin s → Fin n,
        (s : ℚ) * ((cost adj (permOfBuckets (greedyBuckets B adj S (fun j => bStar (S j)))) : ℚ) -
          (cost adj (permOfBuckets bStar) : ℚ)) ≤
      ((n ^ s : ℕ) : ℚ) * (4 * (B : ℚ) ^ 3 * (n : ℚ) ^ 2) := by
    calc ∑ S : Fin s → Fin n,
          (s : ℚ) * ((cost adj (permOfBuckets (greedyBuckets B adj S (fun j => bStar (S j)))) : ℚ) -
            (cost adj (permOfBuckets bStar) : ℚ))
        ≤ ∑ S : Fin s → Fin n, 2 * ∑ u : Fin n, ∑ β : Fin B,
            |(n : ℚ) * (empFutScore adj S (fun j => bStar (S j)) u β.val : ℚ) -
              (s : ℚ) * (trueFutScore adj bStar u β.val : ℚ)| :=
          Finset.sum_le_sum (fun S _ => hybrid_telescoping hB adj bStar hbStar_lt S)
      _ = 2 * ∑ u : Fin n, ∑ β : Fin B, ∑ S : Fin s → Fin n,
            |(n : ℚ) * (empFutScore adj S (fun j => bStar (S j)) u β.val : ℚ) -
              (s : ℚ) * (trueFutScore adj bStar u β.val : ℚ)| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
      _ ≤ 2 * ∑ _u : Fin n, ∑ _β : Fin B, ((n ^ s : ℕ) : ℚ) * (2 * (B : ℚ) ^ 2 * (n : ℚ)) := by
          gcongr with u _ β _
          exact sum_abs_empFut_sub_trueFut_le hB adj bStar u β.val
      _ = ((n ^ s : ℕ) : ℚ) * (4 * (B : ℚ) ^ 3 * (n : ℚ) ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hne : (Finset.univ : Finset (Fin s → Fin n)).Nonempty :=
    ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
  have hns_pos : (0 : ℚ) < ((n ^ s : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_pos hn (n := s)
  have hex : ∃ S ∈ (Finset.univ : Finset (Fin s → Fin n)),
      (s : ℚ) * ((cost adj (permOfBuckets (greedyBuckets B adj S (fun j => bStar (S j)))) : ℚ) -
        (cost adj (permOfBuckets bStar) : ℚ)) ≤ 4 * (B : ℚ) ^ 3 * (n : ℚ) ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hgt : ((n ^ s : ℕ) : ℚ) * (4 * (B : ℚ) ^ 3 * (n : ℚ) ^ 2) <
        ∑ S : Fin s → Fin n,
          (s : ℚ) * ((cost adj (permOfBuckets (greedyBuckets B adj S (fun j => bStar (S j)))) : ℚ) -
            (cost adj (permOfBuckets bStar) : ℚ)) := by
      have hcard : ((Finset.univ : Finset (Fin s → Fin n)).card : ℚ) = ((n ^ s : ℕ) : ℚ) := by
        simp [Fintype.card_fin]
      calc ((n ^ s : ℕ) : ℚ) * (4 * (B : ℚ) ^ 3 * (n : ℚ) ^ 2)
          = ∑ _S : Fin s → Fin n, (4 * (B : ℚ) ^ 3 * (n : ℚ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ < ∑ S : Fin s → Fin n,
              (s : ℚ) * ((cost adj (permOfBuckets (greedyBuckets B adj S (fun j => bStar (S j)))) : ℚ) -
                (cost adj (permOfBuckets bStar) : ℚ)) :=
            Finset.sum_lt_sum_of_nonempty hne (fun S hS => hnot S hS)
    linarith
  obtain ⟨S, -, hS⟩ := hex
  refine ⟨S, fun j => ⟨bStar (S j), hbStar_lt (S j)⟩, ?_⟩
  have hB_pos_q : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
  have hs_eq : (s : ℚ) = 4 * (B : ℚ) ^ 4 := by dsimp [s, paramS]; push_cast; ring
  have h1 : (cost adj (permOfBuckets (greedyBuckets B adj S (fun j => bStar (S j)))) : ℚ) ≤
      (cost adj (permOfBuckets bStar) : ℚ) + (1 / (B : ℚ)) * (n : ℚ) ^ 2 := by
    rw [hs_eq] at hS
    have h4B4 : (0 : ℚ) < 4 * (B : ℚ) ^ 4 := by positivity
    have hdiv : (cost adj (permOfBuckets (greedyBuckets B adj S (fun j => bStar (S j)))) : ℚ) -
        (cost adj (permOfBuckets bStar) : ℚ) ≤ (4 * (B : ℚ) ^ 3 * (n : ℚ) ^ 2) / (4 * (B : ℚ) ^ 4) :=
      (le_div_iff₀' h4B4).mpr hS
    have hsimp : (4 * (B : ℚ) ^ 3 * (n : ℚ) ^ 2) / (4 * (B : ℚ) ^ 4) = (1 / (B : ℚ)) * (n : ℚ) ^ 2 := by
      field_simp
    linarith
  have h2 := cost_bStar_le hn hB adj opt
  have h2' : (cost adj (permOfBuckets bStar) : ℚ) ≤
      (cost adj opt : ℚ) + (1 / (2 * (B : ℚ))) * (n : ℚ) ^ 2 := by
    have h2B : (0 : ℚ) < 2 * (B : ℚ) := by positivity
    rw [← mul_le_mul_iff_right₀ h2B]
    have : 2 * (B : ℚ) * ((cost adj opt : ℚ) + 1 / (2 * (B : ℚ)) * (n : ℚ) ^ 2) =
        2 * (B : ℚ) * (cost adj opt : ℚ) + (n : ℚ) ^ 2 := by field_simp
    linarith
  have h3 := three_div_two_paramB_lt δ
  have h3' : (1 / (2 * (B : ℚ)) + 1 / (B : ℚ)) = 3 / (2 * (B : ℚ)) := by field_simp; ring
  have hnn : (0 : ℚ) ≤ (n : ℚ) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt h3) hnn
  have hcomb : (1 / (2 * (B : ℚ))) * (n : ℚ) ^ 2 + (1 / (B : ℚ)) * (n : ℚ) ^ 2 ≤ δ.val * (n : ℚ) ^ 2 := by
    have : (1 / (2 * (B : ℚ))) * (n : ℚ) ^ 2 + (1 / (B : ℚ)) * (n : ℚ) ^ 2 =
        (3 / (2 * (B : ℚ))) * (n : ℚ) ^ 2 := by rw [← add_mul, h3']
    linarith
  linarith

/-! #### Exhaustive Odometer Enumeration over `(S, g)` -/

private def tupleOfNat (base len idx : ℕ) : Fin len → ℕ :=
  fun j => (idx / base ^ j.val) % base

private lemma tupleOfNat_lt {base len idx : ℕ} (hb : 0 < base) (j : Fin len) :
    tupleOfNat base len idx j < base :=
  Nat.mod_lt _ hb

private lemma exists_idx_tupleOfNat {base len : ℕ} (hb : 0 < base) (f : Fin len → Fin base) :
    ∃ idx < base ^ len, ∀ j : Fin len, tupleOfNat base len idx j = (f j).val := by
  induction len with
  | zero => exact ⟨0, by simp, fun j => Fin.elim0 j⟩
  | succ len ih =>
    obtain ⟨idx', hlt', heq'⟩ := ih (fun j : Fin len => f j.succ)
    let idx := (f 0).val + base * idx'
    refine ⟨idx, ?_, ?_⟩
    · have h0 := (f 0).isLt
      have hmul : base * idx' + base ≤ base * base ^ len := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left base hlt'
      rw [pow_succ']
      dsimp only [idx]
      omega
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp only [tupleOfNat, Fin.val_zero, pow_zero, Nat.div_one, idx]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · intro k
        simp only [tupleOfNat, Fin.val_succ, pow_succ', idx]
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
        exact heq' k

private noncomputable def bestOverG {n : ℕ} (B s : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) : ℕ → ℕ → Perm (Fin n) → ℕ → Perm (Fin n) × ℕ
  | 0, _, bestP, bestC => (bestP, bestC)
  | d + 1, idxG, bestP, bestC =>
    let g := tupleOfNat B s idxG
    let π := permOfBuckets (greedyBuckets B adj S g)
    let c := cost adj π
    if c < bestC then bestOverG B s adj S d (idxG + 1) π c
    else bestOverG B s adj S d (idxG + 1) bestP bestC

private noncomputable def bestOverSG {n : ℕ} (hn : 0 < n) (B s : ℕ) (adj : Fin n → Fin n → Bool) :
    ℕ → ℕ → Perm (Fin n) → ℕ → Perm (Fin n) × ℕ
  | 0, _, bestP, bestC => (bestP, bestC)
  | d + 1, idxS, bestP, bestC =>
    let S : Fin s → Fin n := fun j => ⟨tupleOfNat n s idxS j, tupleOfNat_lt hn j⟩
    let res := bestOverG B s adj S (B ^ s) 0 bestP bestC
    bestOverSG hn B s adj d (idxS + 1) res.1 res.2

private noncomputable def densePerm (δ : Tolerance) (input : Input) : Perm (Fin input.1) :=
  if hn : 0 < input.1 then
    let B := paramB δ.val.num.natAbs δ.val.den
    let s := paramS B
    (bestOverSG hn B s input.2 (input.1 ^ s) 0 1 (cost input.2 1)).1
  else 1

noncomputable def denseRank (δ : Tolerance) (input : Input) : List ℕ :=
  List.ofFn (fun v : Fin input.1 => (densePerm δ input v).val)

private lemma bestOverG_le {n : ℕ} (B s : ℕ) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (d idxG : ℕ) (bestP : Perm (Fin n)) (bestC : ℕ)
    (hc : bestC = cost adj bestP) :
    let res := bestOverG B s adj S d idxG bestP bestC
    res.2 = cost adj res.1 ∧ res.2 ≤ bestC ∧
    ∀ k, idxG ≤ k → k < idxG + d →
      res.2 ≤ cost adj (permOfBuckets (greedyBuckets B adj S (tupleOfNat B s k))) := by
  induction d generalizing idxG bestP bestC with
  | zero => exact ⟨hc, le_rfl, fun k h1 h2 => by omega⟩
  | succ d ih =>
    simp only [bestOverG]
    by_cases hlt : cost adj (permOfBuckets (greedyBuckets B adj S (tupleOfNat B s idxG))) < bestC
    · rw [if_pos hlt]
      have hrec := ih (idxG + 1) (permOfBuckets (greedyBuckets B adj S (tupleOfNat B s idxG)))
        (cost adj (permOfBuckets (greedyBuckets B adj S (tupleOfNat B s idxG)))) rfl
      refine ⟨hrec.1, le_trans hrec.2.1 (le_of_lt hlt), fun k h1 h2 => ?_⟩
      by_cases hk : k = idxG
      · subst hk; exact hrec.2.1
      · exact hrec.2.2 k (by omega) (by omega)
    · rw [if_neg hlt]
      have hrec := ih (idxG + 1) bestP bestC hc
      refine ⟨hrec.1, hrec.2.1, fun k h1 h2 => ?_⟩
      by_cases hk : k = idxG
      · subst hk; exact le_trans hrec.2.1 (not_lt.mp hlt)
      · exact hrec.2.2 k (by omega) (by omega)

private lemma bestOverSG_le {n : ℕ} (hn : 0 < n) (B s : ℕ) (adj : Fin n → Fin n → Bool)
    (d idxS : ℕ) (bestP : Perm (Fin n)) (bestC : ℕ) (hc : bestC = cost adj bestP) :
    let res := bestOverSG hn B s adj d idxS bestP bestC
    res.2 = cost adj res.1 ∧ res.2 ≤ bestC ∧
    ∀ i j, idxS ≤ i → i < idxS + d → j < B ^ s →
      res.2 ≤ cost adj (permOfBuckets (greedyBuckets B adj
        (fun t => ⟨tupleOfNat n s i t, tupleOfNat_lt hn t⟩) (tupleOfNat B s j))) := by
  induction d generalizing idxS bestP bestC with
  | zero => exact ⟨hc, le_rfl, fun _ _ h1 h2 _ => by omega⟩
  | succ d ih =>
    simp only [bestOverSG]
    have hg := bestOverG_le B s adj
      (fun t => ⟨tupleOfNat n s idxS t, tupleOfNat_lt hn t⟩) (B ^ s) 0 bestP bestC hc
    have hrec := ih (idxS + 1) _ _ hg.1
    refine ⟨hrec.1, le_trans hrec.2.1 hg.2.1, fun i j h1 h2 hj => ?_⟩
    by_cases hi : i = idxS
    · subst hi
      exact le_trans hrec.2.1 (hg.2.2 j (Nat.zero_le _) (by omega))
    · exact hrec.2.2 i j (by omega) (by omega) hj

lemma densePerm_spec (δ : Tolerance) (input : Input) :
    ∃ π_d : Perm (Fin input.1),
      denseRank δ input = List.ofFn (fun v : Fin input.1 => (π_d v).val) ∧
      ∀ opt : Perm (Fin input.1),
        (cost input.2 π_d : ℚ) ≤ (cost input.2 opt : ℚ) + δ.val * (input.1 : ℚ) ^ 2 := by
  refine ⟨densePerm δ input, rfl, fun opt => ?_⟩
  by_cases hn : 0 < input.1
  · let B := paramB δ.val.num.natAbs δ.val.den
    let s := paramS B
    have hB : 0 < B := paramB_pos δ.val.num.natAbs δ.val.den
    obtain ⟨S, g, hgood⟩ := exists_good_sample_and_guess δ hn input.2 opt
    obtain ⟨idxS, hidxS, hSeq⟩ := exists_idx_tupleOfNat hn S
    obtain ⟨idxG, hidxG, hGeq⟩ := exists_idx_tupleOfNat hB g
    have hsg := bestOverSG_le hn B s input.2 (input.1 ^ s) 0 1 (cost input.2 1) rfl
    have hle := hsg.2.2 idxS idxG (Nat.zero_le _) (by simpa [s] using hidxS) hidxG
    have hS_fun : (fun t : Fin s => (⟨tupleOfNat input.1 s idxS t, tupleOfNat_lt hn t⟩ : Fin input.1)) = S := by
      funext t; exact Fin.ext (hSeq t)
    have hG_fun : tupleOfNat B s idxG = (fun j : Fin s => (g j).val) := by
      funext j; exact hGeq j
    rw [hS_fun, hG_fun] at hle
    have hdp : densePerm δ input =
        (bestOverSG hn B s input.2 (input.1 ^ s) 0 1 (cost input.2 1)).1 := by
      unfold densePerm; rw [dif_pos hn]
    rw [hdp]
    have hle_q : (cost input.2 (bestOverSG hn B s input.2 (input.1 ^ s) 0 1 (cost input.2 1)).1 : ℚ) ≤
        (cost input.2 (permOfBuckets (greedyBuckets B input.2 S (fun j => (g j).val))) : ℚ) := by
      rw [← hsg.1]; exact_mod_cast hle
    exact le_trans hle_q hgood
  · have h0 : input.1 = 0 := by omega
    have hcost0 : cost input.2 (densePerm δ input) = 0 := by
      unfold cost; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨a, _⟩ _; exact absurd a.isLt (by omega)
    rw [hcost0]
    have : (0 : ℚ) ≤ δ.val := le_of_lt δ.2
    positivity

/-! ### Section 2: Uniform-Alphabet Multi-Stack `FinTM2` and Verified Subroutines -/

private inductive K
  | kIn | kOut | kOutRev | kBin | kN | kAdj | kAdjT
  | kB | kSlen | kS | kG | kBestPerm | kBestCost
  | kBuckets | kPerm | kCurCost | kArrT
  | kI | kJ | kBeta | kBestB | kCurSc | kBestSc | kVal1 | kVal2
  | kT1 | kT2
  deriving DecidableEq

private def kToFin : K → Fin 27
  | .kIn => 0 | .kOut => 1 | .kOutRev => 2 | .kBin => 3 | .kN => 4 | .kAdj => 5 | .kAdjT => 6
  | .kB => 7 | .kSlen => 8 | .kS => 9 | .kG => 10 | .kBestPerm => 11 | .kBestCost => 12
  | .kBuckets => 13 | .kPerm => 14 | .kCurCost => 15 | .kArrT => 16
  | .kI => 17 | .kJ => 18 | .kBeta => 19 | .kBestB => 20 | .kCurSc => 21 | .kBestSc => 22
  | .kVal1 => 23 | .kVal2 => 24 | .kT1 => 25 | .kT2 => 26

private instance : Finite K := Finite.of_injective kToFin (by intro a b h; cases a <;> cases b <;> simp_all [kToFin])
private noncomputable instance : Fintype K := Fintype.ofFinite K

private structure Reg where
  sym : Γ'
  bit : Bool
  cmp : Ordering
  flag : Bool
  deriving DecidableEq

private instance : Finite Reg :=
  Finite.of_injective (fun r : Reg => (r.sym, r.bit, r.cmp, r.flag)) (by
    intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl)
private noncomputable instance : Fintype Reg := Fintype.ofFinite Reg

private def initReg : Reg := ⟨.blank, false, .eq, false⟩

private inductive Ret
  -- Phase 1
  | p1GotNum | p1GotDen | p1GotN | p1RevAdj1 | p1RevAdj2
  | p1ZeroClrI | p1ZeroClrJ
  | p1DblDen1 | p1DblDen2 | p1GotDiv | p1ClrI | p1ClrJ
  | p1MulB | p1GotB2 | p1ClrIB2 | p1MulB2 | p1GotB4 | p1ClrIB4 | p1ClrVal1 | p1AddS1 | p1AddS2 | p1AddS3 | p1AddS4 | p1ClrVal2
  | p1InitSGRest | p1InitPermCmp | p1InitPermApp | p1InitPermClrI | p1GotInitCost
  -- Phase 2a: greedyBuckets
  | gbCmpU | gbCmpB
  | gbPastCmpW | gbPastGotBW | gbPastCmpBW | gbPastAdj | gbPastAddS | gbPastClrV1 | gbPastDone
  | gbFutCmpJ | gbFutGotS | gbFutCmpUS | gbFutGotG | gbFutCmpGB | gbFutAdj | gbFutAddN
  | gbFutClrV2 | gbFutClrV1 | gbFutDone
  | gbInitSc | gbCmpSc | gbUpdClrSc | gbUpdMovSc | gbUpdClrB | gbUpdCopyB | gbSkipClrSc
  | gbDoneB1 | gbDoneB2 | gbAppB | gbClrBestB | gbDoneU
  -- Phase 2b: bucketsToPerm
  | bpCmpV | bpGotBV | bpCmpW | bpGotBW | bpCmpB | bpCmpTie | bpClrV2
  | bpDoneW1 | bpDoneW2 | bpAppRank | bpClrRank | bpDoneV1 | bpDoneV2
  -- Phase 2c: evalCand update
  | ecGotCost | ecCmpCost
  | ecUpdClrBC | ecUpdMovC | ecUpdClrBP | ecUpdMovP1 | ecUpdMovP2
  | ecSkipClrC | ecSkipClrP
  -- Phase 3: nested odometer driver
  | p3AfterIncG | p3AfterIncS
  | p3ClrS | p3ClrG | p3ClrB | p3ClrSlen | p3ClrBC
  -- computeCost (isCand = false: kBestPerm -> kBestCost -> p3Loop; true: kPerm -> kCurCost -> ecGotCost)
  | ccCmpX (b : Bool) | ccCmpY (b : Bool) | ccGotAdj (b : Bool) | ccGotPX (b : Bool)
  | ccGotPY (b : Bool) | ccCmpP (b : Bool) | ccClrV2 (b : Bool) | ccClrV1 (b : Bool)
  | ccClrY (b : Bool) | ccClrX (b : Bool)
  -- Phase 4: output encoding & halt
  | p4HalveRev | p4CleanN | p4CleanAdj | p4Halt
  deriving DecidableEq

private def retToFin : Ret → Fin 113
  | .p1GotNum => 0 | .p1GotDen => 1 | .p1GotN => 2 | .p1RevAdj1 => 3 | .p1RevAdj2 => 4
  | .p1ZeroClrI => 5 | .p1ZeroClrJ => 6
  | .p1DblDen1 => 7 | .p1DblDen2 => 8 | .p1GotDiv => 9 | .p1ClrI => 10 | .p1ClrJ => 11
  | .p1MulB => 89 | .p1GotB2 => 12 | .p1ClrIB2 => 90 | .p1MulB2 => 91 | .p1GotB4 => 13 | .p1ClrIB4 => 92
  | .p1ClrVal1 => 14 | .p1AddS1 => 15 | .p1AddS2 => 16
  | .p1AddS3 => 17 | .p1AddS4 => 18 | .p1ClrVal2 => 19
  | .p1InitSGRest => 20 | .p1InitPermCmp => 21 | .p1InitPermApp => 22 | .p1InitPermClrI => 23
  | .p1GotInitCost => 24
  | .gbCmpU => 25 | .gbCmpB => 26
  | .gbPastCmpW => 27 | .gbPastGotBW => 28 | .gbPastCmpBW => 29 | .gbPastAdj => 30
  | .gbPastAddS => 31 | .gbPastClrV1 => 32 | .gbPastDone => 33
  | .gbFutCmpJ => 34 | .gbFutGotS => 35 | .gbFutCmpUS => 36 | .gbFutGotG => 37
  | .gbFutCmpGB => 38 | .gbFutAdj => 39 | .gbFutAddN => 40
  | .gbFutClrV2 => 41 | .gbFutClrV1 => 42 | .gbFutDone => 43
  | .gbInitSc => 44 | .gbCmpSc => 45 | .gbUpdClrSc => 46 | .gbUpdMovSc => 47
  | .gbUpdClrB => 48 | .gbUpdCopyB => 49 | .gbSkipClrSc => 50
  | .gbDoneB1 => 51 | .gbDoneB2 => 52 | .gbAppB => 53 | .gbClrBestB => 54 | .gbDoneU => 55
  | .bpCmpV => 56 | .bpGotBV => 57 | .bpCmpW => 58 | .bpGotBW => 59
  | .bpCmpB => 60 | .bpCmpTie => 61 | .bpClrV2 => 62
  | .bpDoneW1 => 63 | .bpDoneW2 => 64 | .bpAppRank => 65 | .bpClrRank => 66
  | .bpDoneV1 => 67 | .bpDoneV2 => 68
  | .ecGotCost => 69 | .ecCmpCost => 70
  | .ecUpdClrBC => 71 | .ecUpdMovC => 72 | .ecUpdClrBP => 73 | .ecUpdMovP1 => 74 | .ecUpdMovP2 => 75
  | .ecSkipClrC => 76 | .ecSkipClrP => 77
  | .p3AfterIncG => 78 | .p3AfterIncS => 79
  | .p3ClrS => 80 | .p3ClrG => 81 | .p3ClrB => 82 | .p3ClrSlen => 83 | .p3ClrBC => 84
  | .p4HalveRev => 85 | .p4CleanN => 86 | .p4CleanAdj => 87 | .p4Halt => 88
  | .ccCmpX false => 93 | .ccCmpX true => 94
  | .ccCmpY false => 95 | .ccCmpY true => 96
  | .ccGotAdj false => 97 | .ccGotAdj true => 98
  | .ccGotPX false => 99 | .ccGotPX true => 100
  | .ccGotPY false => 101 | .ccGotPY true => 102
  | .ccCmpP false => 103 | .ccCmpP true => 104
  | .ccClrV2 false => 105 | .ccClrV2 true => 106
  | .ccClrV1 false => 107 | .ccClrV1 true => 108
  | .ccClrY false => 109 | .ccClrY true => 110
  | .ccClrX false => 111 | .ccClrX true => 112

private def finToRet (i : Fin 113) : Option Ret :=
  match i.val with
  | 0 => some .p1GotNum | 1 => some .p1GotDen | 2 => some .p1GotN | 3 => some .p1RevAdj1 | 4 => some .p1RevAdj2
  | 5 => some .p1ZeroClrI | 6 => some .p1ZeroClrJ
  | 7 => some .p1DblDen1 | 8 => some .p1DblDen2 | 9 => some .p1GotDiv | 10 => some .p1ClrI | 11 => some .p1ClrJ
  | 12 => some .p1GotB2 | 13 => some .p1GotB4 | 14 => some .p1ClrVal1 | 15 => some .p1AddS1 | 16 => some .p1AddS2
  | 89 => some .p1MulB | 90 => some .p1ClrIB2 | 91 => some .p1MulB2 | 92 => some .p1ClrIB4
  | 17 => some .p1AddS3 | 18 => some .p1AddS4 | 19 => some .p1ClrVal2
  | 20 => some .p1InitSGRest | 21 => some .p1InitPermCmp | 22 => some .p1InitPermApp | 23 => some .p1InitPermClrI
  | 24 => some .p1GotInitCost
  | 25 => some .gbCmpU | 26 => some .gbCmpB
  | 27 => some .gbPastCmpW | 28 => some .gbPastGotBW | 29 => some .gbPastCmpBW | 30 => some .gbPastAdj
  | 31 => some .gbPastAddS | 32 => some .gbPastClrV1 | 33 => some .gbPastDone
  | 34 => some .gbFutCmpJ | 35 => some .gbFutGotS | 36 => some .gbFutCmpUS | 37 => some .gbFutGotG
  | 38 => some .gbFutCmpGB | 39 => some .gbFutAdj | 40 => some .gbFutAddN
  | 41 => some .gbFutClrV2 | 42 => some .gbFutClrV1 | 43 => some .gbFutDone
  | 44 => some .gbInitSc | 45 => some .gbCmpSc | 46 => some .gbUpdClrSc | 47 => some .gbUpdMovSc
  | 48 => some .gbUpdClrB | 49 => some .gbUpdCopyB | 50 => some .gbSkipClrSc
  | 51 => some .gbDoneB1 | 52 => some .gbDoneB2 | 53 => some .gbAppB | 54 => some .gbClrBestB | 55 => some .gbDoneU
  | 56 => some .bpCmpV | 57 => some .bpGotBV | 58 => some .bpCmpW | 59 => some .bpGotBW
  | 60 => some .bpCmpB | 61 => some .bpCmpTie | 62 => some .bpClrV2
  | 63 => some .bpDoneW1 | 64 => some .bpDoneW2 | 65 => some .bpAppRank | 66 => some .bpClrRank
  | 67 => some .bpDoneV1 | 68 => some .bpDoneV2
  | 69 => some .ecGotCost | 70 => some .ecCmpCost
  | 71 => some .ecUpdClrBC | 72 => some .ecUpdMovC | 73 => some .ecUpdClrBP | 74 => some .ecUpdMovP1 | 75 => some .ecUpdMovP2
  | 76 => some .ecSkipClrC | 77 => some .ecSkipClrP
  | 78 => some .p3AfterIncG | 79 => some .p3AfterIncS
  | 80 => some .p3ClrS | 81 => some .p3ClrG | 82 => some .p3ClrB | 83 => some .p3ClrSlen | 84 => some .p3ClrBC
  | 85 => some .p4HalveRev | 86 => some .p4CleanN | 87 => some .p4CleanAdj | 88 => some .p4Halt
  | 93 => some (.ccCmpX false) | 94 => some (.ccCmpX true)
  | 95 => some (.ccCmpY false) | 96 => some (.ccCmpY true)
  | 97 => some (.ccGotAdj false) | 98 => some (.ccGotAdj true)
  | 99 => some (.ccGotPX false) | 100 => some (.ccGotPX true)
  | 101 => some (.ccGotPY false) | 102 => some (.ccGotPY true)
  | 103 => some (.ccCmpP false) | 104 => some (.ccCmpP true)
  | 105 => some (.ccClrV2 false) | 106 => some (.ccClrV2 true)
  | 107 => some (.ccClrV1 false) | 108 => some (.ccClrV1 true)
  | 109 => some (.ccClrY false) | 110 => some (.ccClrY true)
  | 111 => some (.ccClrX false) | 112 => some (.ccClrX true)
  | _ => none

private lemma finToRet_retToFin (r : Ret) : finToRet (retToFin r) = some r := by
  cases r with
  | ccCmpX b => cases b <;> rfl
  | ccCmpY b => cases b <;> rfl
  | ccGotAdj b => cases b <;> rfl
  | ccGotPX b => cases b <;> rfl
  | ccGotPY b => cases b <;> rfl
  | ccCmpP b => cases b <;> rfl
  | ccClrV2 b => cases b <;> rfl
  | ccClrV1 b => cases b <;> rfl
  | ccClrY b => cases b <;> rfl
  | ccClrX b => cases b <;> rfl
  | _ => rfl

private instance : Finite Ret := Finite.of_injective retToFin (fun a b h => by
  have := congrArg finToRet h
  rw [finToRet_retToFin, finToRet_retToFin] at this
  exact Option.some.inj this)
private noncomputable instance : Fintype Ret := Fintype.ofFinite Ret

private inductive Lab
  -- Primitives
  | clear (k : K) (r : Ret)
  | revMove (src dst : K) (r : Ret)
  | copyU1 (src dst : K) (r : Ret)
  | copyU2 (src : K) (r : Ret)
  | cmpU1 (a b : K) (r : Ret)
  | cmpU2 (a b : K) (r : Ret)
  -- appendU(arr, src, r): appends uList (len src) ++ [.comma] to end of arr, preserving src
  | appURev1 (arr src : K) (r : Ret)
  | appUCopy1 (arr src : K) (r : Ret)
  | appUCopy2 (arr src : K) (r : Ret)
  | appURev2 (arr : K) (r : Ret)
  -- mulU(a, b, dst, r): adds a * b ticks to dst, preserving a and b
  | mulULoop (a b dst : K) (r : Ret)
  | mulUCopy1 (a b dst : K) (r : Ret)
  | mulUCopy2 (a b dst : K) (r : Ret)
  | mulURest (a : K) (r : Ret)
  -- divU(dividend, divisor, quot, r): computes dividend / divisor into quot, clearing dividend, preserving divisor
  | divUCmp1 (a b q : K) (r : Ret)
  | divUCmp2 (a b q : K) (r : Ret)
  | divUSub (a b q : K) (r : Ret)
  | divURest (a b q : K) (r : Ret)
  | divUClr (a : K) (r : Ret)
  -- getAdj(row, col, r): sets var.bit := adj[row, col]
  | getAdjRow (row col : K) (r : Ret)
  | getAdjShiftN (row col : K) (r : Ret)
  | getAdjRestN (row col : K) (r : Ret)
  | getAdjRestRow (row col : K) (r : Ret)
  | getAdjCol (col : K) (r : Ret)
  | getAdjRestCol (col : K) (r : Ret)
  | getAdjRestore (r : Ret)
  -- getList(arr, idx, dst, r): loads arr[idx] into dst (dst starts empty)
  | getListIdx (arr idx dst : K) (r : Ret)
  | getListSkip (arr idx dst : K) (r : Ret)
  | getListRestIdx (arr idx dst : K) (r : Ret)
  | getListRead (arr dst : K) (r : Ret)
  | getListRestore (arr : K) (r : Ret)
  -- incOdom(arr, base, r): increments base-`base` odometer `arr`, sets var.flag := overflow
  | incOdomLoop (arr base : K) (r : Ret)
  | incOdomRead (arr base : K) (r : Ret)
  | incOdomCmp1 (arr base : K) (r : Ret)
  | incOdomCmp2 (arr base : K) (r : Ret)
  | incOdomMov (arr : K) (r : Ret)
  | incOdomRev (arr : K) (r : Ret)
  | incOdomClr (arr base : K) (r : Ret)
  -- computeCost entry labels (isCand = false: kBestPerm/kBestCost; true: kPerm/kCurCost)
  | ccLoopX (b : Bool)
  | ccLoopY (b : Bool)
  -- Phase 1: binary nat reader + initSG
  | p1ReadNat (dst : K) (r : Ret)
  | p1DecNat (dst : K) (r : Ret)
  | p1Dbl1 (dst : K) (r : Ret)
  | p1Dbl2 (dst : K) (r : Ret)
  | p1InitSG
  | p1InitPermLoop
  -- Phase 2 & 3 entry labels
  | p3Loop
  | gbLoopU | gbLoopB | gbPastLoop | gbFutLoop
  | bpLoopV | bpLoopW
  -- Phase 4
  | p4Next | p4Read | p4EncLoop | p4Halve
  -- Dispatch
  | ret (r : Ret)
  deriving DecidableEq

private def labKey : Lab → Fin 79 × Option K × Option K × Option K × Option Ret
  | .clear k r => (0, some k, none, none, some r)
  | .revMove a b r => (1, some a, some b, none, some r)
  | .copyU1 a b r => (2, some a, some b, none, some r)
  | .copyU2 a r => (3, some a, none, none, some r)
  | .cmpU1 a b r => (4, some a, some b, none, some r)
  | .cmpU2 a b r => (5, some a, some b, none, some r)
  | .appURev1 a b r => (6, some a, some b, none, some r)
  | .appUCopy1 a b r => (7, some a, some b, none, some r)
  | .appUCopy2 a b r => (8, some a, some b, none, some r)
  | .appURev2 a r => (9, some a, none, none, some r)
  | .mulULoop a b c r => (10, some a, some b, some c, some r)
  | .mulUCopy1 a b c r => (11, some a, some b, some c, some r)
  | .mulUCopy2 a b c r => (12, some a, some b, some c, some r)
  | .mulURest a r => (13, some a, none, none, some r)
  | .divUCmp1 a b c r => (14, some a, some b, some c, some r)
  | .divUCmp2 a b c r => (15, some a, some b, some c, some r)
  | .divUSub a b c r => (16, some a, some b, some c, some r)
  | .divURest a b c r => (17, some a, some b, some c, some r)
  | .divUClr a r => (18, some a, none, none, some r)
  | .getAdjRow a b r => (19, some a, some b, none, some r)
  | .getAdjShiftN a b r => (20, some a, some b, none, some r)
  | .getAdjRestN a b r => (21, some a, some b, none, some r)
  | .getAdjRestRow a b r => (22, some a, some b, none, some r)
  | .getAdjCol a r => (23, some a, none, none, some r)
  | .getAdjRestCol a r => (24, some a, none, none, some r)
  | .getAdjRestore r => (25, none, none, none, some r)
  | .getListIdx a b c r => (26, some a, some b, some c, some r)
  | .getListSkip a b c r => (27, some a, some b, some c, some r)
  | .getListRestIdx a b c r => (28, some a, some b, some c, some r)
  | .getListRead a b r => (29, some a, some b, none, some r)
  | .getListRestore a r => (30, some a, none, none, some r)
  | .incOdomLoop a b r => (31, some a, some b, none, some r)
  | .incOdomRead a b r => (32, some a, some b, none, some r)
  | .incOdomCmp1 a b r => (33, some a, some b, none, some r)
  | .incOdomCmp2 a b r => (34, some a, some b, none, some r)
  | .incOdomMov a r => (35, some a, none, none, some r)
  | .incOdomRev a r => (36, some a, none, none, some r)
  | .incOdomClr a b r => (37, some a, some b, none, some r)
  | .ccLoopX false => (38, none, none, none, none)
  | .ccLoopX true => (39, none, none, none, none)
  | .ccLoopY false => (40, none, none, none, none)
  | .ccLoopY true => (41, none, none, none, none)
  | .p1ReadNat a r => (63, some a, none, none, some r)
  | .p1DecNat a r => (64, some a, none, none, some r)
  | .p1Dbl1 a r => (65, some a, none, none, some r)
  | .p1Dbl2 a r => (66, some a, none, none, some r)
  | .p1InitSG => (67, none, none, none, none)
  | .p1InitPermLoop => (68, none, none, none, none)
  | .p3Loop => (69, none, none, none, none)
  | .gbLoopU => (70, none, none, none, none)
  | .gbLoopB => (71, none, none, none, none)
  | .gbPastLoop => (72, none, none, none, none)
  | .gbFutLoop => (73, none, none, none, none)
  | .bpLoopV => (74, none, none, none, none)
  | .bpLoopW => (75, none, none, none, none)
  | .p4Next => (76, none, none, none, none)
  | .p4Read => (77, none, none, none, none)
  | .p4EncLoop => (78, none, none, none, none)
  | .p4Halve => (78, some .kIn, none, none, none)
  | .ret r => (78, none, none, none, some r)

private def labFromKey : Fin 79 × Option K × Option K × Option K × Option Ret → Option Lab
  | (⟨0, _⟩, some k, none, none, some r) => some (.clear k r)
  | (⟨1, _⟩, some a, some b, none, some r) => some (.revMove a b r)
  | (⟨2, _⟩, some a, some b, none, some r) => some (.copyU1 a b r)
  | (⟨3, _⟩, some a, none, none, some r) => some (.copyU2 a r)
  | (⟨4, _⟩, some a, some b, none, some r) => some (.cmpU1 a b r)
  | (⟨5, _⟩, some a, some b, none, some r) => some (.cmpU2 a b r)
  | (⟨6, _⟩, some a, some b, none, some r) => some (.appURev1 a b r)
  | (⟨7, _⟩, some a, some b, none, some r) => some (.appUCopy1 a b r)
  | (⟨8, _⟩, some a, some b, none, some r) => some (.appUCopy2 a b r)
  | (⟨9, _⟩, some a, none, none, some r) => some (.appURev2 a r)
  | (⟨10, _⟩, some a, some b, some c, some r) => some (.mulULoop a b c r)
  | (⟨11, _⟩, some a, some b, some c, some r) => some (.mulUCopy1 a b c r)
  | (⟨12, _⟩, some a, some b, some c, some r) => some (.mulUCopy2 a b c r)
  | (⟨13, _⟩, some a, none, none, some r) => some (.mulURest a r)
  | (⟨14, _⟩, some a, some b, some c, some r) => some (.divUCmp1 a b c r)
  | (⟨15, _⟩, some a, some b, some c, some r) => some (.divUCmp2 a b c r)
  | (⟨16, _⟩, some a, some b, some c, some r) => some (.divUSub a b c r)
  | (⟨17, _⟩, some a, some b, some c, some r) => some (.divURest a b c r)
  | (⟨18, _⟩, some a, none, none, some r) => some (.divUClr a r)
  | (⟨19, _⟩, some a, some b, none, some r) => some (.getAdjRow a b r)
  | (⟨20, _⟩, some a, some b, none, some r) => some (.getAdjShiftN a b r)
  | (⟨21, _⟩, some a, some b, none, some r) => some (.getAdjRestN a b r)
  | (⟨22, _⟩, some a, some b, none, some r) => some (.getAdjRestRow a b r)
  | (⟨23, _⟩, some a, none, none, some r) => some (.getAdjCol a r)
  | (⟨24, _⟩, some a, none, none, some r) => some (.getAdjRestCol a r)
  | (⟨25, _⟩, none, none, none, some r) => some (.getAdjRestore r)
  | (⟨26, _⟩, some a, some b, some c, some r) => some (.getListIdx a b c r)
  | (⟨27, _⟩, some a, some b, some c, some r) => some (.getListSkip a b c r)
  | (⟨28, _⟩, some a, some b, some c, some r) => some (.getListRestIdx a b c r)
  | (⟨29, _⟩, some a, some b, none, some r) => some (.getListRead a b r)
  | (⟨30, _⟩, some a, none, none, some r) => some (.getListRestore a r)
  | (⟨31, _⟩, some a, some b, none, some r) => some (.incOdomLoop a b r)
  | (⟨32, _⟩, some a, some b, none, some r) => some (.incOdomRead a b r)
  | (⟨33, _⟩, some a, some b, none, some r) => some (.incOdomCmp1 a b r)
  | (⟨34, _⟩, some a, some b, none, some r) => some (.incOdomCmp2 a b r)
  | (⟨35, _⟩, some a, none, none, some r) => some (.incOdomMov a r)
  | (⟨36, _⟩, some a, none, none, some r) => some (.incOdomRev a r)
  | (⟨37, _⟩, some a, some b, none, some r) => some (.incOdomClr a b r)
  | (⟨38, _⟩, none, none, none, none) => some (.ccLoopX false)
  | (⟨39, _⟩, none, none, none, none) => some (.ccLoopX true)
  | (⟨40, _⟩, none, none, none, none) => some (.ccLoopY false)
  | (⟨41, _⟩, none, none, none, none) => some (.ccLoopY true)
  | (⟨63, _⟩, some a, none, none, some r) => some (.p1ReadNat a r)
  | (⟨64, _⟩, some a, none, none, some r) => some (.p1DecNat a r)
  | (⟨65, _⟩, some a, none, none, some r) => some (.p1Dbl1 a r)
  | (⟨66, _⟩, some a, none, none, some r) => some (.p1Dbl2 a r)
  | (⟨67, _⟩, none, none, none, none) => some .p1InitSG
  | (⟨68, _⟩, none, none, none, none) => some .p1InitPermLoop
  | (⟨69, _⟩, none, none, none, none) => some .p3Loop
  | (⟨70, _⟩, none, none, none, none) => some .gbLoopU
  | (⟨71, _⟩, none, none, none, none) => some .gbLoopB
  | (⟨72, _⟩, none, none, none, none) => some .gbPastLoop
  | (⟨73, _⟩, none, none, none, none) => some .gbFutLoop
  | (⟨74, _⟩, none, none, none, none) => some .bpLoopV
  | (⟨75, _⟩, none, none, none, none) => some .bpLoopW
  | (⟨76, _⟩, none, none, none, none) => some .p4Next
  | (⟨77, _⟩, none, none, none, none) => some .p4Read
  | (⟨78, _⟩, none, none, none, none) => some .p4EncLoop
  | (⟨78, _⟩, some .kIn, none, none, none) => some .p4Halve
  | (⟨78, _⟩, none, none, none, some r) => some (.ret r)
  | _ => none

private lemma labFromKey_labKey (l : Lab) : labFromKey (labKey l) = some l := by
  cases l with
  | ccLoopX b => cases b <;> rfl
  | ccLoopY b => cases b <;> rfl
  | _ => rfl

private instance : Finite Lab :=
  Finite.of_injective labKey (fun a b h => by
    have := congrArg labFromKey h
    rw [labFromKey_labKey, labFromKey_labKey] at this
    exact Option.some.inj this)
private noncomputable instance : Fintype Lab := Fintype.ofFinite Lab

private abbrev DenseStmt := TM2.Stmt (fun _ : K => Γ') Lab Reg
private abbrev DenseCfg := TM2.Cfg (fun _ : K => Γ') Lab Reg

private def uList (k : ℕ) : List Γ' := List.replicate k .blank

private def encList (L : List ℕ) : List Γ' :=
  L.flatMap (fun x => uList x ++ [.comma])

private def adjList {n : ℕ} (adj : Fin n → Fin n → Bool) : List Γ' :=
  (List.ofFn fun v : Fin n => List.ofFn fun w : Fin n => Γ'.bit (adj v w)).flatten

private def retStmt : Ret → DenseStmt
  -- Phase 1
  | .p1GotNum => .goto (fun _ => .p1ReadNat .kJ .p1GotDen)
  | .p1GotDen => .goto (fun _ => .p1ReadNat .kN .p1GotN)
  | .p1GotN => .goto (fun _ => .revMove .kIn .kAdjT .p1RevAdj1)
  | .p1RevAdj1 => .goto (fun _ => .revMove .kAdjT .kAdj .p1RevAdj2)
  | .p1RevAdj2 =>
    .peek .kN (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .copyU1 .kJ .kVal1 .p1DblDen1))
        (.goto (fun _ => .clear .kI .p1ZeroClrI)))
  | .p1ZeroClrI => .goto (fun _ => .clear .kJ .p1ZeroClrJ)
  | .p1ZeroClrJ => .goto (fun _ => .p4Next)
  | .p1DblDen1 => .goto (fun _ => .copyU1 .kJ .kVal1 .p1DblDen2)
  | .p1DblDen2 => .goto (fun _ => .divUCmp1 .kVal1 .kI .kB .p1GotDiv)
  | .p1GotDiv => .push .kB (fun _ => .blank) (.goto (fun _ => .clear .kI .p1ClrI))
  | .p1ClrI => .goto (fun _ => .clear .kJ .p1ClrJ)
  | .p1ClrJ => .goto (fun _ => .copyU1 .kB .kI .p1MulB)
  | .p1MulB => .goto (fun _ => .mulULoop .kB .kI .kVal1 .p1GotB2)
  | .p1GotB2 => .goto (fun _ => .clear .kI .p1ClrIB2)
  | .p1ClrIB2 => .goto (fun _ => .copyU1 .kVal1 .kI .p1MulB2)
  | .p1MulB2 => .goto (fun _ => .mulULoop .kVal1 .kI .kVal2 .p1GotB4)
  | .p1GotB4 => .goto (fun _ => .clear .kI .p1ClrIB4)
  | .p1ClrIB4 => .goto (fun _ => .clear .kVal1 .p1ClrVal1)
  | .p1ClrVal1 => .goto (fun _ => .copyU1 .kVal2 .kSlen .p1AddS1)
  | .p1AddS1 => .goto (fun _ => .copyU1 .kVal2 .kSlen .p1AddS2)
  | .p1AddS2 => .goto (fun _ => .copyU1 .kVal2 .kSlen .p1AddS3)
  | .p1AddS3 => .goto (fun _ => .copyU1 .kVal2 .kSlen .p1AddS4)
  | .p1AddS4 => .goto (fun _ => .clear .kVal2 .p1ClrVal2)
  | .p1ClrVal2 => .goto (fun _ => .p1InitSG)
  | .p1InitSGRest => .goto (fun _ => .p1InitPermLoop)
  | .p1InitPermCmp =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kI .p1InitPermClrI))
      (.goto (fun _ => .appURev1 .kBestPerm .kI .p1InitPermApp))
  | .p1InitPermApp => .push .kI (fun _ => .blank) (.goto (fun _ => .p1InitPermLoop))
  | .p1InitPermClrI => .goto (fun _ => .ccLoopX false)
  | .p1GotInitCost => .goto (fun _ => .p3Loop)
  -- Phase 2a: greedyBuckets
  | .gbCmpU =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kI .gbDoneU))
      (.goto (fun _ => .gbLoopB))
  | .gbCmpB =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kBeta .gbDoneB1))
      (.goto (fun _ => .gbPastLoop))
  | .gbPastCmpW =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kJ .gbPastDone))
      (.goto (fun _ => .getListIdx .kBuckets .kJ .kVal1 .gbPastGotBW))
  | .gbPastGotBW => .goto (fun _ => .cmpU1 .kBeta .kVal1 .gbPastCmpBW)
  | .gbPastCmpBW =>
    .branch (fun s => s.cmp == .lt)
      (.goto (fun _ => .getAdjRow .kJ .kI .gbPastAdj))
      (.goto (fun _ => .getAdjRow .kI .kJ .gbPastAdj))
  | .gbPastAdj =>
    .branch (fun s => s.bit)
      (.goto (fun _ => .copyU1 .kSlen .kCurSc .gbPastAddS))
      (.goto (fun _ => .clear .kVal1 .gbPastClrV1))
  | .gbPastAddS => .goto (fun _ => .clear .kVal1 .gbPastClrV1)
  | .gbPastClrV1 => .push .kJ (fun _ => .blank) (.goto (fun _ => .gbPastLoop))
  | .gbPastDone => .goto (fun _ => .gbFutLoop)
  | .gbFutCmpJ =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kJ .gbFutDone))
      (.goto (fun _ => .getListIdx .kS .kJ .kVal1 .gbFutGotS))
  | .gbFutGotS => .goto (fun _ => .cmpU1 .kI .kVal1 .gbFutCmpUS)
  | .gbFutCmpUS =>
    .branch (fun s => s.cmp == .lt)
      (.goto (fun _ => .getListIdx .kG .kJ .kVal2 .gbFutGotG))
      (.goto (fun _ => .clear .kVal1 .gbFutClrV1))
  | .gbFutGotG => .goto (fun _ => .cmpU1 .kVal2 .kBeta .gbFutCmpGB)
  | .gbFutCmpGB =>
    .branch (fun s => s.cmp == .lt)
      (.goto (fun _ => .getAdjRow .kI .kVal1 .gbFutAdj))
      (.goto (fun _ => .getAdjRow .kVal1 .kI .gbFutAdj))
  | .gbFutAdj =>
    .branch (fun s => s.bit)
      (.goto (fun _ => .copyU1 .kN .kCurSc .gbFutAddN))
      (.goto (fun _ => .clear .kVal2 .gbFutClrV2))
  | .gbFutAddN => .goto (fun _ => .clear .kVal2 .gbFutClrV2)
  | .gbFutClrV2 => .goto (fun _ => .clear .kVal1 .gbFutClrV1)
  | .gbFutClrV1 => .push .kJ (fun _ => .blank) (.goto (fun _ => .gbFutLoop))
  | .gbFutDone =>
    .peek .kBeta (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .cmpU1 .kCurSc .kBestSc .gbCmpSc))
        (.goto (fun _ => .revMove .kCurSc .kBestSc .gbInitSc)))
  | .gbInitSc => .push .kBeta (fun _ => .blank) (.goto (fun _ => .gbLoopB))
  | .gbCmpSc =>
    .branch (fun s => s.cmp == .lt)
      (.goto (fun _ => .clear .kBestSc .gbUpdClrSc))
      (.goto (fun _ => .clear .kCurSc .gbSkipClrSc))
  | .gbUpdClrSc => .goto (fun _ => .revMove .kCurSc .kBestSc .gbUpdMovSc)
  | .gbUpdMovSc => .goto (fun _ => .clear .kBestB .gbUpdClrB)
  | .gbUpdClrB => .goto (fun _ => .copyU1 .kBeta .kBestB .gbUpdCopyB)
  | .gbUpdCopyB => .push .kBeta (fun _ => .blank) (.goto (fun _ => .gbLoopB))
  | .gbSkipClrSc => .push .kBeta (fun _ => .blank) (.goto (fun _ => .gbLoopB))
  | .gbDoneB1 => .goto (fun _ => .clear .kBestSc .gbDoneB2)
  | .gbDoneB2 => .goto (fun _ => .appURev1 .kBuckets .kBestB .gbAppB)
  | .gbAppB => .goto (fun _ => .clear .kBestB .gbClrBestB)
  | .gbClrBestB => .push .kI (fun _ => .blank) (.goto (fun _ => .gbLoopU))
  | .gbDoneU => .goto (fun _ => .bpLoopV)
  -- Phase 2b: bucketsToPerm
  | .bpCmpV =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kI .bpDoneV1))
      (.goto (fun _ => .getListIdx .kBuckets .kI .kVal1 .bpGotBV))
  | .bpGotBV => .goto (fun _ => .bpLoopW)
  | .bpCmpW =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kJ .bpDoneW1))
      (.goto (fun _ => .getListIdx .kBuckets .kJ .kVal2 .bpGotBW))
  | .bpGotBW => .goto (fun _ => .cmpU1 .kVal2 .kVal1 .bpCmpB)
  | .bpCmpB =>
    .branch (fun s => s.cmp == .lt)
      (.push .kCurSc (fun _ => .blank) (.goto (fun _ => .clear .kVal2 .bpClrV2)))
      (.branch (fun s => s.cmp == .eq)
        (.goto (fun _ => .cmpU1 .kJ .kI .bpCmpTie))
        (.goto (fun _ => .clear .kVal2 .bpClrV2)))
  | .bpCmpTie =>
    .branch (fun s => s.cmp == .lt)
      (.push .kCurSc (fun _ => .blank) (.goto (fun _ => .clear .kVal2 .bpClrV2)))
      (.goto (fun _ => .clear .kVal2 .bpClrV2))
  | .bpClrV2 => .push .kJ (fun _ => .blank) (.goto (fun _ => .bpLoopW))
  | .bpDoneW1 => .goto (fun _ => .clear .kVal1 .bpDoneW2)
  | .bpDoneW2 => .goto (fun _ => .appURev1 .kPerm .kCurSc .bpAppRank)
  | .bpAppRank => .goto (fun _ => .clear .kCurSc .bpClrRank)
  | .bpClrRank => .push .kI (fun _ => .blank) (.goto (fun _ => .bpLoopV))
  | .bpDoneV1 => .goto (fun _ => .clear .kBuckets .bpDoneV2)
  | .bpDoneV2 => .goto (fun _ => .ccLoopX true)
  -- Phase 2c: evalCand update
  | .ecGotCost => .goto (fun _ => .cmpU1 .kCurCost .kBestCost .ecCmpCost)
  | .ecCmpCost =>
    .branch (fun s => s.cmp == .lt)
      (.goto (fun _ => .clear .kBestCost .ecUpdClrBC))
      (.goto (fun _ => .clear .kCurCost .ecSkipClrC))
  | .ecUpdClrBC => .goto (fun _ => .revMove .kCurCost .kBestCost .ecUpdMovC)
  | .ecUpdMovC => .goto (fun _ => .clear .kBestPerm .ecUpdClrBP)
  | .ecUpdClrBP => .goto (fun _ => .revMove .kPerm .kArrT .ecUpdMovP1)
  | .ecUpdMovP1 => .goto (fun _ => .revMove .kArrT .kBestPerm .ecUpdMovP2)
  | .ecUpdMovP2 => .goto (fun _ => .incOdomLoop .kG .kB .p3AfterIncG)
  | .ecSkipClrC => .goto (fun _ => .clear .kPerm .ecSkipClrP)
  | .ecSkipClrP => .goto (fun _ => .incOdomLoop .kG .kB .p3AfterIncG)
  -- Phase 3: nested odometer driver
  | .p3AfterIncG =>
    .branch (fun s => s.flag)
      (.goto (fun _ => .incOdomLoop .kS .kN .p3AfterIncS))
      (.goto (fun _ => .p3Loop))
  | .p3AfterIncS =>
    .branch (fun s => s.flag)
      (.goto (fun _ => .clear .kS .p3ClrS))
      (.goto (fun _ => .p3Loop))
  | .p3ClrS => .goto (fun _ => .clear .kG .p3ClrG)
  | .p3ClrG => .goto (fun _ => .clear .kB .p3ClrB)
  | .p3ClrB => .goto (fun _ => .clear .kSlen .p3ClrSlen)
  | .p3ClrSlen => .goto (fun _ => .clear .kBestCost .p3ClrBC)
  | .p3ClrBC => .goto (fun _ => .p4Next)
  -- computeCost
  | .ccCmpX b =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kI (.ccClrX b)))
      (.goto (fun _ => .ccLoopY b))
  | .ccCmpY b =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kJ (.ccClrY b)))
      (.goto (fun _ => .getAdjRow .kI .kJ (.ccGotAdj b)))
  | .ccGotAdj b =>
    .branch (fun s => s.bit)
      (.goto (fun _ => .getListIdx (if b then .kPerm else .kBestPerm) .kI .kVal1 (.ccGotPX b)))
      (.push .kJ (fun _ => .blank) (.goto (fun _ => .ccLoopY b)))
  | .ccGotPX b =>
    .goto (fun _ => .getListIdx (if b then .kPerm else .kBestPerm) .kJ .kVal2 (.ccGotPY b))
  | .ccGotPY b => .goto (fun _ => .cmpU1 .kVal2 .kVal1 (.ccCmpP b))
  | .ccCmpP b =>
    .branch (fun s => s.cmp == .lt)
      (.push (if b then .kCurCost else .kBestCost) (fun _ => .blank)
        (.goto (fun _ => .clear .kVal2 (.ccClrV2 b))))
      (.goto (fun _ => .clear .kVal2 (.ccClrV2 b)))
  | .ccClrV2 b => .goto (fun _ => .clear .kVal1 (.ccClrV1 b))
  | .ccClrV1 b => .push .kJ (fun _ => .blank) (.goto (fun _ => .ccLoopY b))
  | .ccClrY b => .push .kI (fun _ => .blank) (.goto (fun _ => .ccLoopX b))
  | .ccClrX b => .goto (fun _ => if b then .ret .ecGotCost else .p3Loop)
  -- Phase 4
  | .p4HalveRev => .goto (fun _ => .p4EncLoop)
  | .p4CleanN => .goto (fun _ => .clear .kAdj .p4CleanAdj)
  | .p4CleanAdj => .goto (fun _ => .revMove .kOutRev .kOut .p4Halt)
  | .p4Halt => .load (fun _ => initReg) .halt

private def denseProg : Lab → DenseStmt
  | .clear k r =>
    .pop k (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .clear k r))
        (.goto (fun _ => .ret r)))
  | .revMove src dst r =>
    .pop src (fun s o =>
      match o with
      | none => { s with bit := false }
      | some c => { s with bit := true, sym := c })
      (.branch (fun s => s.bit)
        (.push dst (fun s => s.sym) (.goto (fun _ => .revMove src dst r)))
        (.goto (fun _ => .ret r)))
  | .copyU1 src dst r =>
    .pop src (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank)
          (.push dst (fun _ => .blank)
            (.goto (fun _ => .copyU1 src dst r))))
        (.goto (fun _ => .copyU2 src r)))
  | .copyU2 src r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push src (fun _ => .blank) (.goto (fun _ => .copyU2 src r)))
        (.goto (fun _ => .ret r)))
  | .cmpU1 a b r =>
    .pop a (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.pop b (fun s o => { s with bit := o.isSome })
          (.branch (fun s => s.bit)
            (.push .kT1 (fun _ => .blank) (.goto (fun _ => .cmpU1 a b r)))
            (.push a (fun _ => .blank)
              (.load (fun s => { s with cmp := .gt }) (.goto (fun _ => .cmpU2 a b r))))))
        (.peek b (fun s o => { s with cmp := if o.isSome then .lt else .eq })
          (.goto (fun _ => .cmpU2 a b r))))
  | .cmpU2 a b r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push a (fun _ => .blank)
          (.push b (fun _ => .blank)
            (.goto (fun _ => .cmpU2 a b r))))
        (.goto (fun _ => .ret r)))
  -- appendU(arr, src, r)
  | .appURev1 arr src r =>
    .pop arr (fun s o =>
      match o with
      | none => { s with bit := false }
      | some c => { s with bit := true, sym := c })
      (.branch (fun s => s.bit)
        (.push .kArrT (fun s => s.sym) (.goto (fun _ => .appURev1 arr src r)))
        (.goto (fun _ => .appUCopy1 arr src r)))
  | .appUCopy1 arr src r =>
    .pop src (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank)
          (.push .kArrT (fun _ => .blank)
            (.goto (fun _ => .appUCopy1 arr src r))))
        (.push .kArrT (fun _ => .comma) (.goto (fun _ => .appUCopy2 arr src r))))
  | .appUCopy2 arr src r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push src (fun _ => .blank) (.goto (fun _ => .appUCopy2 arr src r)))
        (.goto (fun _ => .appURev2 arr r)))
  | .appURev2 arr r =>
    .pop .kArrT (fun s o =>
      match o with
      | none => { s with bit := false }
      | some c => { s with bit := true, sym := c })
      (.branch (fun s => s.bit)
        (.push arr (fun s => s.sym) (.goto (fun _ => .appURev2 arr r)))
        (.goto (fun _ => .ret r)))
  -- mulU(a, b, dst, r)
  | .mulULoop a b dst r =>
    .pop a (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT2 (fun _ => .blank) (.goto (fun _ => .mulUCopy1 a b dst r)))
        (.goto (fun _ => .mulURest a r)))
  | .mulUCopy1 a b dst r =>
    .pop b (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank)
          (.push dst (fun _ => .blank) (.goto (fun _ => .mulUCopy1 a b dst r))))
        (.goto (fun _ => .mulUCopy2 a b dst r)))
  | .mulUCopy2 a b dst r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push b (fun _ => .blank) (.goto (fun _ => .mulUCopy2 a b dst r)))
        (.goto (fun _ => .mulULoop a b dst r)))
  | .mulURest a r =>
    .pop .kT2 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push a (fun _ => .blank) (.goto (fun _ => .mulURest a r)))
        (.goto (fun _ => .ret r)))
  -- divU(a, b, q, r)
  | .divUCmp1 a b q r =>
    .pop a (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.pop b (fun s o => { s with bit := o.isSome })
          (.branch (fun s => s.bit)
            (.push .kT1 (fun _ => .blank) (.goto (fun _ => .divUCmp1 a b q r)))
            (.push a (fun _ => .blank)
              (.load (fun s => { s with cmp := .gt }) (.goto (fun _ => .divUCmp2 a b q r))))))
        (.peek b (fun s o => { s with cmp := if o.isSome then .lt else .eq })
          (.goto (fun _ => .divUCmp2 a b q r))))
  | .divUCmp2 a b q r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push a (fun _ => .blank)
          (.push b (fun _ => .blank)
            (.goto (fun _ => .divUCmp2 a b q r))))
        (.branch (fun s => s.cmp == .lt)
          (.goto (fun _ => .divUClr a r))
          (.goto (fun _ => .divUSub a b q r))))
  | .divUSub a b q r =>
    .pop b (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT2 (fun _ => .blank)
          (.pop a (fun s _ => s) (.goto (fun _ => .divUSub a b q r))))
        (.push q (fun _ => .blank) (.goto (fun _ => .divURest a b q r))))
  | .divURest a b q r =>
    .pop .kT2 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push b (fun _ => .blank) (.goto (fun _ => .divURest a b q r)))
        (.goto (fun _ => .divUCmp1 a b q r)))
  | .divUClr a r =>
    .pop a (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .divUClr a r))
        (.goto (fun _ => .ret r)))
  -- getAdj(row, col, r)
  | .getAdjRow row col r =>
    .pop row (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank) (.goto (fun _ => .getAdjShiftN row col r)))
        (.goto (fun _ => .getAdjRestRow row col r)))
  | .getAdjShiftN row col r =>
    .pop .kN (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT2 (fun _ => .blank)
          (.pop .kAdj (fun s o => { s with sym := o.getD .blank })
            (.push .kAdjT (fun s => s.sym)
              (.goto (fun _ => .getAdjShiftN row col r)))))
        (.goto (fun _ => .getAdjRestN row col r)))
  | .getAdjRestN row col r =>
    .pop .kT2 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kN (fun _ => .blank) (.goto (fun _ => .getAdjRestN row col r)))
        (.goto (fun _ => .getAdjRow row col r)))
  | .getAdjRestRow row col r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push row (fun _ => .blank) (.goto (fun _ => .getAdjRestRow row col r)))
        (.goto (fun _ => .getAdjCol col r)))
  | .getAdjCol col r =>
    .pop col (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank)
          (.pop .kAdj (fun s o => { s with sym := o.getD .blank })
            (.push .kAdjT (fun s => s.sym)
              (.goto (fun _ => .getAdjCol col r)))))
        (.peek .kAdj (fun s o => { s with bit := (o == some (.bit true)) })
          (.goto (fun _ => .getAdjRestCol col r))))
  | .getAdjRestCol col r =>
    .pop .kT1 (fun s o => { s with sym := if o.isSome then .blank else .comma })
      (.branch (fun s => s.sym == .blank)
        (.push col (fun _ => .blank) (.goto (fun _ => .getAdjRestCol col r)))
        (.goto (fun _ => .getAdjRestore r)))
  | .getAdjRestore r =>
    .pop .kAdjT (fun s o =>
      match o with
      | none => { s with sym := .comma }
      | some c => { s with sym := c })
      (.branch (fun s => s.sym != .comma)
        (.push .kAdj (fun s => s.sym) (.goto (fun _ => .getAdjRestore r)))
        (.goto (fun _ => .ret r)))
  -- getList(arr, idx, dst, r)
  | .getListIdx arr idx dst r =>
    .pop idx (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank) (.goto (fun _ => .getListSkip arr idx dst r)))
        (.goto (fun _ => .getListRestIdx arr idx dst r)))
  | .getListSkip arr idx dst r =>
    .pop arr (fun s o => { s with sym := o.getD .comma })
      (.push .kArrT (fun s => s.sym)
        (.branch (fun s => s.sym == .comma)
          (.goto (fun _ => .getListIdx arr idx dst r))
          (.goto (fun _ => .getListSkip arr idx dst r))))
  | .getListRestIdx arr idx dst r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push idx (fun _ => .blank) (.goto (fun _ => .getListRestIdx arr idx dst r)))
        (.goto (fun _ => .getListRead arr dst r)))
  | .getListRead arr dst r =>
    .pop arr (fun s o => { s with sym := o.getD .comma })
      (.push .kArrT (fun s => s.sym)
        (.branch (fun s => s.sym == .comma)
          (.goto (fun _ => .getListRestore arr r))
          (.push dst (fun _ => .blank) (.goto (fun _ => .getListRead arr dst r)))))
  | .getListRestore arr r =>
    .pop .kArrT (fun s o =>
      match o with
      | none => { s with bit := false }
      | some c => { s with bit := true, sym := c })
      (.branch (fun s => s.bit)
        (.push arr (fun s => s.sym) (.goto (fun _ => .getListRestore arr r)))
        (.goto (fun _ => .ret r)))
  -- incOdom(arr, base, r)
  | .incOdomLoop arr base r =>
    .peek arr (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .incOdomRead arr base r))
        (.load (fun s => { s with flag := true }) (.goto (fun _ => .incOdomRev arr r))))
  | .incOdomRead arr base r =>
    .pop arr (fun s o => { s with sym := o.getD .comma })
      (.branch (fun s => s.sym == .comma)
        (.push .kT2 (fun _ => .blank) (.goto (fun _ => .incOdomCmp1 arr base r)))
        (.push .kT2 (fun _ => .blank) (.goto (fun _ => .incOdomRead arr base r))))
  | .incOdomCmp1 arr base r =>
    .pop .kT2 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.pop base (fun s o => { s with bit := o.isSome })
          (.branch (fun s => s.bit)
            (.push .kT1 (fun _ => .blank) (.goto (fun _ => .incOdomCmp1 arr base r)))
            (.push .kT2 (fun _ => .blank)
              (.load (fun s => { s with cmp := .gt }) (.goto (fun _ => .incOdomCmp2 arr base r))))))
        (.peek base (fun s o => { s with cmp := if o.isSome then .lt else .eq })
          (.goto (fun _ => .incOdomCmp2 arr base r))))
  | .incOdomCmp2 arr base r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT2 (fun _ => .blank)
          (.push base (fun _ => .blank)
            (.goto (fun _ => .incOdomCmp2 arr base r))))
        (.branch (fun s => s.cmp == .lt)
          (.load (fun s => { s with flag := false }) (.goto (fun _ => .incOdomMov arr r)))
          (.goto (fun _ => .incOdomClr arr base r))))
  | .incOdomMov arr r =>
    .pop .kT2 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kArrT (fun _ => .blank) (.goto (fun _ => .incOdomMov arr r)))
        (.push .kArrT (fun _ => .comma) (.goto (fun _ => .incOdomRev arr r))))
  | .incOdomRev arr r =>
    .pop .kArrT (fun s o =>
      match o with
      | none => { s with bit := false }
      | some c => { s with bit := true, sym := c })
      (.branch (fun s => s.bit)
        (.push arr (fun s => s.sym) (.goto (fun _ => .incOdomRev arr r)))
        (.goto (fun _ => .ret r)))
  | .incOdomClr arr base r =>
    .pop .kT2 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .incOdomClr arr base r))
        (.push .kArrT (fun _ => .comma) (.goto (fun _ => .incOdomLoop arr base r))))
  -- computeCost
  | .ccLoopX b => .goto (fun _ => .cmpU1 .kI .kN (.ccCmpX b))
  | .ccLoopY b => .goto (fun _ => .cmpU1 .kJ .kN (.ccCmpY b))
  -- Phase 1
  | .p1ReadNat dst r =>
    .pop .kIn (fun s o => { s with sym := o.getD .comma })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .p1DecNat dst r))
        (.push .kBin (fun s => s.sym) (.goto (fun _ => .p1ReadNat dst r))))
  | .p1DecNat dst r =>
    .pop .kBin (fun s o =>
      match o with
      | none => { s with sym := .comma }
      | some c => { s with sym := c, bit := (c == .bit true) })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .ret r))
        (.goto (fun _ => .p1Dbl1 dst r)))
  | .p1Dbl1 dst r =>
    .pop dst (fun s o => { s with sym := if o.isSome then .blank else .comma })
      (.branch (fun s => s.sym == .blank)
        (.push .kT1 (fun _ => .blank)
          (.push .kT1 (fun _ => .blank) (.goto (fun _ => .p1Dbl1 dst r))))
        (.goto (fun _ => .p1Dbl2 dst r)))
  | .p1Dbl2 dst r =>
    .pop .kT1 (fun s o => { s with sym := if o.isSome then .blank else .comma })
      (.branch (fun s => s.sym == .blank)
        (.push dst (fun _ => .blank) (.goto (fun _ => .p1Dbl2 dst r)))
        (.branch (fun s => s.bit)
          (.push dst (fun _ => .blank) (.goto (fun _ => .p1DecNat dst r)))
          (.goto (fun _ => .p1DecNat dst r))))
  | .p1InitSG =>
    .pop .kSlen (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank)
          (.push .kS (fun _ => .comma)
            (.push .kG (fun _ => .comma) (.goto (fun _ => .p1InitSG)))))
        (.goto (fun _ => .revMove .kT1 .kSlen .p1InitSGRest)))
  | .p1InitPermLoop => .goto (fun _ => .cmpU1 .kI .kN .p1InitPermCmp)
  -- Phase 2 & 3
  | .p3Loop => .goto (fun _ => .gbLoopU)
  | .gbLoopU => .goto (fun _ => .cmpU1 .kI .kN .gbCmpU)
  | .gbLoopB => .goto (fun _ => .cmpU1 .kBeta .kB .gbCmpB)
  | .gbPastLoop => .goto (fun _ => .cmpU1 .kJ .kI .gbPastCmpW)
  | .gbFutLoop => .goto (fun _ => .cmpU1 .kJ .kSlen .gbFutCmpJ)
  | .bpLoopV => .goto (fun _ => .cmpU1 .kI .kN .bpCmpV)
  | .bpLoopW => .goto (fun _ => .cmpU1 .kJ .kN .bpCmpW)
  -- Phase 4 (operates on .kBestPerm!)
  | .p4Next =>
    .peek .kBestPerm (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .p4Read))
        (.goto (fun _ => .clear .kN .p4CleanN)))
  | .p4Read =>
    .pop .kBestPerm (fun s o => { s with sym := o.getD .comma })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .p4EncLoop))
        (.push .kT1 (fun _ => .blank) (.goto (fun _ => .p4Read))))
  | .p4EncLoop =>
    .peek .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .p4Halve))
        (.push .kOutRev (fun _ => .comma) (.goto (fun _ => .p4Next))))
  | .p4Halve =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.pop .kT1 (fun s o => { s with bit := o.isSome })
          (.branch (fun s => s.bit)
            (.push .kT2 (fun _ => .blank) (.goto (fun _ => .p4Halve)))
            (.push .kOutRev (fun _ => .bit true)
              (.goto (fun _ => .revMove .kT2 .kT1 .p4HalveRev)))))
        (.push .kOutRev (fun _ => .bit false)
          (.goto (fun _ => .revMove .kT2 .kT1 .p4HalveRev))))
  | .ret r => retStmt r

private noncomputable def denseTM : FinTM2 where
  K := K
  k₀ := .kIn
  k₁ := .kOut
  Γ := fun _ => Γ'
  Λ := Lab
  main := .p1ReadNat .kI .p1GotNum
  σ := Reg
  initialState := initReg
  m := denseProg

noncomputable def denseAux : TM2ComputableAux Γ' Γ' where
  tm := denseTM
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

/-! ### Section 3: Reachability Combinators and Verified Primitive Subroutines -/

private def Reaches (c₁ c₂ : DenseCfg) (t : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step denseProg) c₁ (some c₂) t)

private lemma reaches_refl (c : DenseCfg) : Reaches c c 0 :=
  ⟨EvalsToInTime.refl (TM2.step denseProg) c⟩

private lemma reaches_trans {c₁ c₂ c₃ : DenseCfg} {t₁ t₂ : ℕ}
    (h₁ : Reaches c₁ c₂ t₁) (h₂ : Reaches c₂ c₃ t₂) :
    Reaches c₁ c₃ (t₁ + t₂) := by
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
  rw [Nat.add_comm]
  exact ⟨e₁.trans _ _ _ _ _ _ e₂⟩

private lemma reaches_mono {c₁ c₂ : DenseCfg} {t₁ t₂ : ℕ}
    (h : Reaches c₁ c₂ t₁) (hle : t₁ ≤ t₂) : Reaches c₁ c₂ t₂ := by
  rcases h with ⟨e⟩
  exact ⟨⟨e.toEvalsTo, le_trans e.steps_le_m hle⟩⟩

private lemma reaches_step {c₁ c₂ : DenseCfg} (h : TM2.step denseProg c₁ = some c₂) :
    Reaches c₁ c₂ 1 := by
  refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
  change TM2.step denseProg c₁ = some c₂
  exact h

private lemma uList_cons_append (m : ℕ) (L : List Γ') :
    uList m ++ .blank :: L = uList (m + 1) ++ L := by
  have h : uList m ++ [.blank] = uList (m + 1) := by
    simp only [uList, List.replicate_succ']
  calc uList m ++ .blank :: L = (uList m ++ [.blank]) ++ L := by simp [List.append_assoc]
    _ = uList (m + 1) ++ L := by rw [h]

private lemma step_some (l : Lab) (v : Reg) (s : K → List Γ') :
    TM2.step denseProg ⟨some l, v, s⟩ = some (TM2.stepAux (denseProg l) v s) := rfl

private lemma stepAux_goto (f : Reg → Lab) (v : Reg) (s : K → List Γ') :
    TM2.stepAux (.goto f) v s = ⟨some (f v), v, s⟩ := rfl

private lemma stepAux_halt (v : Reg) (s : K → List Γ') :
    TM2.stepAux (.halt : DenseStmt) v s = ⟨none, v, s⟩ := rfl

private lemma stepAux_push (k : K) (f : Reg → Γ') (q : DenseStmt) (v : Reg) (s : K → List Γ') :
    TM2.stepAux (.push k f q) v s = TM2.stepAux q v (Function.update s k (f v :: s k)) := rfl

private lemma stepAux_pop (k : K) (f : Reg → Option Γ' → Reg) (q : DenseStmt) (v : Reg) (s : K → List Γ') :
    TM2.stepAux (.pop k f q) v s =
      TM2.stepAux q (f v (s k).head?) (Function.update s k (s k).tail) := rfl

private lemma stepAux_peek (k : K) (f : Reg → Option Γ' → Reg) (q : DenseStmt) (v : Reg) (s : K → List Γ') :
    TM2.stepAux (.peek k f q) v s = TM2.stepAux q (f v (s k).head?) s := rfl

private lemma stepAux_load (f : Reg → Reg) (q : DenseStmt) (v : Reg) (s : K → List Γ') :
    TM2.stepAux (.load f q) v s = TM2.stepAux q (f v) s := rfl

private lemma stepAux_branch (f : Reg → Bool) (q₁ q₂ : DenseStmt) (v : Reg) (s : K → List Γ') :
    TM2.stepAux (.branch f q₁ q₂) v s =
      cond (f v) (TM2.stepAux q₁ v s) (TM2.stepAux q₂ v s) := rfl

private lemma update_self_list (s : K → List Γ') (k : K) (L : List Γ') (h : s k = L) :
    Function.update s k L = s := by
  funext j; by_cases hj : j = k
  · subst hj; simp [h]
  · simp [Function.update_of_ne hj]

private lemma update_same_list (s : K → List Γ') (k : K) (L₁ L₂ : List Γ') :
    Function.update (Function.update s k L₁) k L₂ = Function.update s k L₂ := by
  funext j; by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private lemma update_comm_list (s : K → List Γ') {k₁ k₂ : K} (hne : k₁ ≠ k₂) (L₁ L₂ : List Γ') :
    Function.update (Function.update s k₁ L₁) k₂ L₂ =
      Function.update (Function.update s k₂ L₂) k₁ L₁ := by
  funext j; by_cases h1 : j = k₁
  · subst h1; simp [Function.update_of_ne hne]
  · by_cases h2 : j = k₂
    · subst h2; simp [Function.update_of_ne (Ne.symm hne)]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma reaches_clear (k : K) (r : Ret) (v : Reg) (s : K → List Γ') :
    ∃ v', Reaches ⟨some (.clear k r), v, s⟩ ⟨some (.ret r), v', Function.update s k []⟩
      ((s k).length + 1) := by
  generalize hL : s k = L
  induction L generalizing v s with
  | nil =>
    refine ⟨{ v with bit := false }, ?_⟩
    apply reaches_step
    rw [step_some, denseProg, stepAux_pop, hL]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, stepAux_branch, cond_false,
      stepAux_goto, update_self_list s k [] hL]
  | cons a t ih =>
    have hstep : Reaches ⟨some (.clear k r), v, s⟩
        ⟨some (.clear k r), { v with bit := true }, Function.update s k t⟩ 1 := by
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, hL]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, stepAux_branch, cond_true,
        stepAux_goto]
    obtain ⟨v', hv'⟩ := ih { v with bit := true } (Function.update s k t) (by simp)
    rw [update_same_list] at hv'
    exact ⟨v', reaches_mono (reaches_trans hstep hv') (by simp; omega)⟩

private lemma reaches_revMove {src dst : K} (hne : src ≠ dst) (r : Ret)
    (v : Reg) (s : K → List Γ') :
    ∃ v', Reaches ⟨some (.revMove src dst r), v, s⟩
      ⟨some (.ret r), v', Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)⟩
      ((s src).length + 1) := by
  generalize hL : s src = L
  induction L generalizing v s with
  | nil =>
    refine ⟨{ v with bit := false }, ?_⟩
    apply reaches_step
    rw [step_some, denseProg, stepAux_pop, hL]
    simp only [List.head?_nil, List.tail_nil, List.reverse_nil, List.nil_append,
      stepAux_branch, cond_false, stepAux_goto,
      update_self_list s src [] hL, update_self_list s dst (s dst) rfl]
  | cons a t ih =>
    have hstep : Reaches ⟨some (.revMove src dst r), v, s⟩
        ⟨some (.revMove src dst r), { v with bit := true, sym := a },
          Function.update (Function.update s src t) dst (a :: s dst)⟩ 1 := by
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, hL]
      simp only [List.head?_cons, List.tail_cons, stepAux_branch, cond_true, stepAux_push,
        stepAux_goto, Function.update_of_ne hne.symm]
    obtain ⟨v', hv'⟩ := ih { v with bit := true, sym := a }
      (Function.update (Function.update s src t) dst (a :: s dst))
      (by simp [Function.update_of_ne hne])
    have hs_eq : Function.update
        (Function.update (Function.update (Function.update s src t) dst (a :: s dst)) src [])
        dst (t.reverse ++ (Function.update (Function.update s src t) dst (a :: s dst)) dst) =
      Function.update (Function.update s src []) dst ((a :: t).reverse ++ s dst) := by
      funext k
      by_cases hk1 : k = dst
      · subst hk1; simp [List.reverse_cons, List.append_assoc]
      · by_cases hk2 : k = src
        · subst hk2; simp [Function.update_of_ne hk1]
        · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
    rw [hs_eq] at hv'
    exact ⟨v', reaches_mono (reaches_trans hstep hv') (by simp; omega)⟩

private lemma reaches_copyU2 {src : K} (hne : src ≠ .kT1) (r : Ret)
    (v : Reg) (s : K → List Γ') (m : ℕ) (ht : s .kT1 = uList m) :
    ∃ v', Reaches ⟨some (.copyU2 src r), v, s⟩
      ⟨some (.ret r), v', Function.update (Function.update s .kT1 []) src (uList m ++ s src)⟩
      (m + 1) := by
  induction m generalizing v s with
  | zero =>
    refine ⟨{ v with bit := false }, ?_⟩
    apply reaches_step
    rw [step_some, denseProg, stepAux_pop, ht]
    simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, List.nil_append,
      Option.isSome_none, stepAux_branch, cond_false, stepAux_goto,
      update_self_list s .kT1 [] ht, update_self_list s src (s src) rfl]
  | succ m ih =>
    have hstep : Reaches ⟨some (.copyU2 src r), v, s⟩
        ⟨some (.copyU2 src r), { v with bit := true },
          Function.update (Function.update s .kT1 (uList m)) src (.blank :: s src)⟩ 1 := by
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, ht]
      simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        stepAux_branch, cond_true, stepAux_push, stepAux_goto, Function.update_of_ne hne]
    obtain ⟨v', hv'⟩ := ih { v with bit := true }
      (Function.update (Function.update s .kT1 (uList m)) src (.blank :: s src))
      (by simp [Function.update_of_ne hne.symm])
    have hs_eq : Function.update
        (Function.update (Function.update (Function.update s .kT1 (uList m)) src (.blank :: s src)) .kT1 [])
        src (uList m ++ (Function.update (Function.update s .kT1 (uList m)) src (.blank :: s src)) src) =
      Function.update (Function.update s .kT1 []) src (uList (m + 1) ++ s src) := by
      funext k
      by_cases hk1 : k = src
      · subst hk1; simp [uList_cons_append]
      · by_cases hk2 : k = .kT1
        · subst hk2; simp [Function.update_of_ne hk1]
        · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
    rw [hs_eq] at hv'
    exact ⟨v', reaches_mono (reaches_trans hstep hv') (by omega)⟩

private lemma reaches_copyU {src dst : K} (h1 : src ≠ dst) (h2 : src ≠ .kT1) (h3 : dst ≠ .kT1)
    (r : Ret) (v : Reg) (s : K → List Γ') (m : ℕ)
    (hs : s src = uList m) (ht : s .kT1 = []) :
    ∃ v', Reaches ⟨some (.copyU1 src dst r), v, s⟩
      ⟨some (.ret r), v', Function.update s dst (uList m ++ s dst)⟩
      (2 * m + 2) := by
  have hgen : ∀ (k acc : ℕ) (v : Reg) (s : K → List Γ'),
      s src = uList k → s .kT1 = uList acc →
      ∃ v', Reaches ⟨some (.copyU1 src dst r), v, s⟩
        ⟨some (.ret r), v',
          Function.update (Function.update (Function.update s .kT1 []) src (uList (k + acc)))
            dst (uList k ++ s dst)⟩
        (2 * k + acc + 2) := by
    intro k
    induction k with
    | zero =>
      intro acc v s hsrc ht1
      have hstep : Reaches ⟨some (.copyU1 src dst r), v, s⟩
          ⟨some (.copyU2 src r), { v with bit := false }, s⟩ 1 := by
        apply reaches_step
        rw [step_some, denseProg, stepAux_pop, hsrc]
        simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
          stepAux_branch, cond_false, stepAux_goto, update_self_list s src [] hsrc]
      obtain ⟨v', hv'⟩ := reaches_copyU2 h2 r { v with bit := false } s acc ht1
      have hs_eq : Function.update (Function.update s .kT1 []) src (uList acc ++ s src) =
          Function.update (Function.update (Function.update s .kT1 []) src (uList (0 + acc)))
            dst (uList 0 ++ s dst) := by
        funext j
        by_cases hj1 : j = dst
        · subst hj1; simp [uList, Function.update_of_ne h1.symm, Function.update_of_ne h3]
        · by_cases hj2 : j = src
          · subst hj2; simp [hsrc, uList, Function.update_of_ne hj1]
          · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
      rw [hs_eq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hstep hv') (by omega)⟩
    | succ k ih =>
      intro acc v s hsrc ht1
      have hstep : Reaches ⟨some (.copyU1 src dst r), v, s⟩
          ⟨some (.copyU1 src dst r), { v with bit := true },
            Function.update (Function.update (Function.update s src (uList k)) .kT1 (uList (acc + 1)))
              dst (.blank :: s dst)⟩ 1 := by
        apply reaches_step
        rw [step_some, denseProg, stepAux_pop, hsrc]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne h2.symm, Function.update_of_ne h3, Function.update_of_ne h1.symm]
        rw [ht1]; rfl
      obtain ⟨v', hv'⟩ := ih (acc + 1) { v with bit := true }
        (Function.update (Function.update (Function.update s src (uList k)) .kT1 (uList (acc + 1)))
          dst (.blank :: s dst))
        (by simp [Function.update_of_ne h1, Function.update_of_ne h2])
        (by simp [Function.update_of_ne h3.symm])
      have hs_eq :
          Function.update
            (Function.update
              (Function.update
                (Function.update (Function.update (Function.update s src (uList k)) .kT1 (uList (acc + 1)))
                  dst (.blank :: s dst))
                .kT1 [])
              src (uList (k + (acc + 1))))
            dst (uList k ++ (Function.update (Function.update (Function.update s src (uList k)) .kT1 (uList (acc + 1)))
              dst (.blank :: s dst)) dst) =
          Function.update (Function.update (Function.update s .kT1 []) src (uList (k + 1 + acc)))
            dst (uList (k + 1) ++ s dst) := by
        funext j
        by_cases hj1 : j = dst
        · subst hj1; simp [uList_cons_append]
        · by_cases hj2 : j = src
          · subst hj2; simp [Function.update_of_ne hj1, Nat.add_assoc, Nat.add_comm 1 acc]
          · by_cases hj3 : j = .kT1
            · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
            · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
      rw [hs_eq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hstep hv') (by omega)⟩
  obtain ⟨v', hv'⟩ := hgen m 0 v s hs ht
  have hs_eq :
      Function.update (Function.update (Function.update s .kT1 []) src (uList (m + 0)))
        dst (uList m ++ s dst) =
      Function.update s dst (uList m ++ s dst) := by
    funext j
    by_cases hj1 : j = dst
    · subst hj1; simp
    · by_cases hj2 : j = src
      · subst hj2; simp [Function.update_of_ne hj1, hs]
      · by_cases hj3 : j = .kT1
        · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2, ht]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
  rw [hs_eq] at hv'
  exact ⟨v', reaches_mono hv' (by omega)⟩

private lemma reaches_cmpU2 {a b : K} (hab : a ≠ b) (ha : a ≠ .kT1) (hb : b ≠ .kT1)
    (r : Ret) (v : Reg) (s : K → List Γ') (m : ℕ) (ht : s .kT1 = uList m) :
    ∃ v', v'.cmp = v.cmp ∧
      Reaches ⟨some (.cmpU2 a b r), v, s⟩
        ⟨some (.ret r), v',
          Function.update (Function.update (Function.update s .kT1 []) a (uList m ++ s a))
            b (uList m ++ s b)⟩
        (m + 1) := by
  induction m generalizing v s with
  | zero =>
    refine ⟨{ v with bit := false }, rfl, ?_⟩
    apply reaches_step
    rw [step_some, denseProg, stepAux_pop, ht]
    simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, List.nil_append,
      Option.isSome_none, stepAux_branch, cond_false, stepAux_goto,
      update_self_list s .kT1 [] ht, update_self_list s a (s a) rfl, update_self_list s b (s b) rfl]
  | succ m ih =>
    have hstep : Reaches ⟨some (.cmpU2 a b r), v, s⟩
        ⟨some (.cmpU2 a b r), { v with bit := true },
          Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a))
            b (.blank :: s b)⟩ 1 := by
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, ht]
      simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        stepAux_branch, cond_true, stepAux_push, stepAux_goto,
        Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hab.symm]
    obtain ⟨v', hcmp, hv'⟩ := ih { v with bit := true }
      (Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a))
        b (.blank :: s b))
      (by simp [Function.update_of_ne hb.symm, Function.update_of_ne ha.symm])
    have hs_eq :
        Function.update
          (Function.update
            (Function.update
              (Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a))
                b (.blank :: s b))
              .kT1 [])
            a (uList m ++ (Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a))
              b (.blank :: s b)) a))
          b (uList m ++ (Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a))
            b (.blank :: s b)) b) =
        Function.update (Function.update (Function.update s .kT1 []) a (uList (m + 1) ++ s a))
          b (uList (m + 1) ++ s b) := by
      have hrep : ∀ L : List Γ', uList m ++ .blank :: L = uList (m + 1) ++ L := uList_cons_append m
      funext k
      by_cases hk1 : k = b
      · subst hk1; simp [hrep]
      · by_cases hk2 : k = a
        · subst hk2; simp [Function.update_of_ne hk1, hrep]
        · by_cases hk3 : k = .kT1
          · subst hk3; simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
          · simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3]
    rw [hs_eq] at hv'
    exact ⟨v', hcmp, reaches_mono (reaches_trans hstep hv') (by omega)⟩

private lemma reaches_cmpU {a b : K} (hab : a ≠ b) (ha : a ≠ .kT1) (hb : b ≠ .kT1)
    (r : Ret) (v : Reg) (s : K → List Γ') (x y : ℕ)
    (hsa : s a = uList x) (hsb : s b = uList y) (ht : s .kT1 = []) :
    ∃ v', v'.cmp = compare x y ∧
      Reaches ⟨some (.cmpU1 a b r), v, s⟩ ⟨some (.ret r), v', s⟩ (2 * min x y + 2) := by
  have hgen : ∀ (x y acc : ℕ) (v : Reg) (s : K → List Γ'),
      s a = uList x → s b = uList y → s .kT1 = uList acc →
      ∃ v', v'.cmp = compare x y ∧
        Reaches ⟨some (.cmpU1 a b r), v, s⟩
          ⟨some (.ret r), v',
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + x)))
              b (uList (acc + y))⟩
          (2 * min x y + acc + 2) := by
    intro x
    induction x with
    | zero =>
      intro y acc v s hsa hsb ht1
      cases y with
      | zero =>
        have hstep : Reaches ⟨some (.cmpU1 a b r), v, s⟩
            ⟨some (.cmpU2 a b r), { v with bit := false, cmp := .eq }, s⟩ 1 := by
          apply reaches_step
          rw [step_some, denseProg, stepAux_pop, hsa]
          simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
            stepAux_branch, cond_false, stepAux_peek, update_self_list s a [] hsa, hsb,
            Bool.false_eq_true, ↓reduceIte, stepAux_goto]
        obtain ⟨v', hcmp, hv'⟩ := reaches_cmpU2 hab ha hb r { v with bit := false, cmp := .eq } s acc ht1
        have hs_eq :
            Function.update (Function.update (Function.update s .kT1 []) a (uList acc ++ s a))
              b (uList acc ++ s b) =
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + 0)))
              b (uList (acc + 0)) := by
          simp [hsa, hsb, uList]
        rw [hs_eq] at hv'
        exact ⟨v', by simpa using hcmp, reaches_mono (reaches_trans hstep hv') (by omega)⟩
      | succ y =>
        have hstep : Reaches ⟨some (.cmpU1 a b r), v, s⟩
            ⟨some (.cmpU2 a b r), { v with bit := false, cmp := .lt }, s⟩ 1 := by
          apply reaches_step
          rw [step_some, denseProg, stepAux_pop, hsa]
          simp only [uList, List.replicate_zero, List.replicate_succ, List.head?_nil, List.tail_nil,
            List.head?_cons, Option.isSome_none, Option.isSome_some,
            stepAux_branch, cond_false, stepAux_peek, update_self_list s a [] hsa, hsb,
            ↓reduceIte, stepAux_goto]
        obtain ⟨v', hcmp, hv'⟩ := reaches_cmpU2 hab ha hb r { v with bit := false, cmp := .lt } s acc ht1
        have hs_eq :
            Function.update (Function.update (Function.update s .kT1 []) a (uList acc ++ s a))
              b (uList acc ++ s b) =
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + 0)))
              b (uList (acc + (y + 1))) := by
          simp [hsa, hsb, uList]
        rw [hs_eq] at hv'
        exact ⟨v', hcmp.trans (Nat.compare_eq_lt.mpr (Nat.zero_lt_succ y)).symm,
          reaches_mono (reaches_trans hstep hv') (by omega)⟩
    | succ x ih =>
      intro y acc v s hsa hsb ht1
      cases y with
      | zero =>
        have hstep : Reaches ⟨some (.cmpU1 a b r), v, s⟩
            ⟨some (.cmpU2 a b r), { v with bit := false, cmp := .gt }, s⟩ 1 := by
          apply reaches_step
          rw [step_some, denseProg, stepAux_pop, hsa]
          simp only [uList, List.replicate_succ, List.replicate_zero, List.head?_cons, List.tail_cons,
            Option.isSome_some, stepAux_branch, cond_true, stepAux_pop, Function.update_of_ne hab.symm,
            hsb, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, stepAux_push,
            stepAux_load, stepAux_goto]
          congr 2; funext k
          by_cases hk1 : k = a
          · subst hk1; simp [hsa, uList, List.replicate_succ, Function.update_of_ne hab]
          · by_cases hk2 : k = b
            · subst hk2; simp [Function.update_of_ne hk1, hsb, uList]
            · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
        obtain ⟨v', hcmp, hv'⟩ := reaches_cmpU2 hab ha hb r { v with bit := false, cmp := .gt } s acc ht1
        have hs_eq :
            Function.update (Function.update (Function.update s .kT1 []) a (uList acc ++ s a))
              b (uList acc ++ s b) =
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + (x + 1))))
              b (uList (acc + 0)) := by
          simp [hsa, hsb, uList]
        rw [hs_eq] at hv'
        exact ⟨v', hcmp.trans (Nat.compare_eq_gt.mpr (Nat.zero_lt_succ x)).symm,
          reaches_mono (reaches_trans hstep hv') (by omega)⟩
      | succ y =>
        have hstep : Reaches ⟨some (.cmpU1 a b r), v, s⟩
            ⟨some (.cmpU1 a b r), { v with bit := true },
              Function.update (Function.update (Function.update s a (uList x)) b (uList y))
                .kT1 (uList (acc + 1))⟩ 1 := by
          apply reaches_step
          rw [step_some, denseProg, stepAux_pop, hsa]
          simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
            stepAux_branch, cond_true, stepAux_pop, Function.update_of_ne hab.symm, hsb,
            stepAux_push, Function.update_of_ne hb.symm, Function.update_of_ne ha.symm, stepAux_goto]
          rw [ht1]; rfl
        obtain ⟨v', hcmp, hv'⟩ := ih y (acc + 1) { v with bit := true }
          (Function.update (Function.update (Function.update s a (uList x)) b (uList y))
            .kT1 (uList (acc + 1)))
          (by simp [Function.update_of_ne ha, Function.update_of_ne hab])
          (by simp [Function.update_of_ne hb])
          (by simp)
        have hs_eq :
            Function.update
              (Function.update
                (Function.update
                  (Function.update (Function.update (Function.update s a (uList x)) b (uList y))
                    .kT1 (uList (acc + 1)))
                  .kT1 [])
                a (uList (acc + 1 + x)))
              b (uList (acc + 1 + y)) =
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + (x + 1))))
              b (uList (acc + (y + 1))) := by
          funext k
          by_cases hk1 : k = b
          · subst hk1; simp [Nat.add_assoc, Nat.add_comm 1 y]
          · by_cases hk2 : k = a
            · subst hk2; simp [Function.update_of_ne hk1, Nat.add_assoc, Nat.add_comm 1 x]
            · by_cases hk3 : k = .kT1
              · subst hk3; simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
              · simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3]
        rw [hs_eq] at hv'
        have hcmp' : compare x y = compare (x + 1) (y + 1) := by
          rcases lt_trichotomy x y with h | rfl | h
          · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (Nat.succ_lt_succ h)]
          · simp
          · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (Nat.succ_lt_succ h)]
        exact ⟨v', hcmp.trans hcmp', reaches_mono (reaches_trans hstep hv') (by omega)⟩
  obtain ⟨v', hcmp, hv'⟩ := hgen x y 0 v s hsa hsb ht
  have hs_eq :
      Function.update (Function.update (Function.update s .kT1 []) a (uList (0 + x)))
        b (uList (0 + y)) = s := by
    funext k
    by_cases hk1 : k = b
    · subst hk1; simp [hsb]
    · by_cases hk2 : k = a
      · subst hk2; simp [Function.update_of_ne hk1, hsa]
      · by_cases hk3 : k = .kT1
        · subst hk3; simp [Function.update_of_ne hk1, Function.update_of_ne hk2, ht]
        · simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3]
  rw [hs_eq] at hv'
  exact ⟨v', hcmp, reaches_mono hv' (by omega)⟩

private lemma uList_reverse (k : ℕ) : (uList k).reverse = uList k := by
  simp [uList]

private lemma encList_append_singleton (L : List ℕ) (x : ℕ) :
    encList (L ++ [x]) = encList L ++ (uList x ++ [.comma]) := by
  simp [encList]

private lemma reaches_appendU {arr src : K}
    (h1 : arr ≠ src) (h2 : arr ≠ .kArrT) (h3 : arr ≠ .kT1)
    (h4 : src ≠ .kArrT) (h5 : src ≠ .kT1) (r : Ret)
    (v : Reg) (s : K → List Γ') (L : List ℕ) (x : ℕ)
    (harr : s arr = encList L) (hsrc : s src = uList x)
    (hat : s .kArrT = []) (ht1 : s .kT1 = []) :
    ∃ v', Reaches ⟨some (.appURev1 arr src r), v, s⟩
      ⟨some (.ret r), v', Function.update s arr (encList (L ++ [x]))⟩
      (2 * (encList L).length + 3 * x + 5) := by
  -- Step 1: appURev1 moves arr reversed onto kArrT
  have hrev1 : ∀ (R : List Γ') (v : Reg) (s : K → List Γ'), s arr = R →
      ∃ v', Reaches ⟨some (.appURev1 arr src r), v, s⟩
        ⟨some (.appUCopy1 arr src r), v',
          Function.update (Function.update s arr []) .kArrT (R.reverse ++ s .kArrT)⟩
        (R.length + 1) := by
    intro R
    induction R with
    | nil =>
      intro v s hR
      refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, hR]
      simp [update_self_list s arr [] hR]
    | cons a t ih =>
      intro v s hR
      have hst : Reaches ⟨some (.appURev1 arr src r), v, s⟩
          ⟨some (.appURev1 arr src r), { v with bit := true, sym := a },
            Function.update (Function.update s arr t) .kArrT (a :: s .kArrT)⟩ 1 := by
        apply reaches_step
        rw [step_some, denseProg, stepAux_pop, hR]
        simp only [List.head?_cons, List.tail_cons, stepAux_branch, cond_true, stepAux_push,
          stepAux_goto, Function.update_of_ne h2.symm]
      obtain ⟨v', hv'⟩ := ih { v with bit := true, sym := a }
        (Function.update (Function.update s arr t) .kArrT (a :: s .kArrT))
        (by simp [Function.update_of_ne h2])
      have hseq : Function.update (Function.update (Function.update (Function.update s arr t) .kArrT (a :: s .kArrT)) arr []) .kArrT
          (t.reverse ++ (Function.update (Function.update s arr t) .kArrT (a :: s .kArrT)) .kArrT) =
          Function.update (Function.update s arr []) .kArrT ((a :: t).reverse ++ s .kArrT) := by
        funext k
        by_cases hk1 : k = .kArrT
        · subst hk1; simp [List.reverse_cons, List.append_assoc]
        · by_cases hk2 : k = arr
          · subst hk2; simp [Function.update_of_ne hk1]
          · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by simp; omega)⟩
  -- Step 4: appURev2 moves kArrT reversed onto arr
  have hrev2 : ∀ (R : List Γ') (v : Reg) (s : K → List Γ'), s .kArrT = R →
      ∃ v', Reaches ⟨some (.appURev2 arr r), v, s⟩
        ⟨some (.ret r), v',
          Function.update (Function.update s .kArrT []) arr (R.reverse ++ s arr)⟩
        (R.length + 1) := by
    intro R
    induction R with
    | nil =>
      intro v s hR
      refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, hR]
      simp [update_self_list s .kArrT [] hR]
    | cons a t ih =>
      intro v s hR
      have hst : Reaches ⟨some (.appURev2 arr r), v, s⟩
          ⟨some (.appURev2 arr r), { v with bit := true, sym := a },
            Function.update (Function.update s .kArrT t) arr (a :: s arr)⟩ 1 := by
        apply reaches_step
        rw [step_some, denseProg, stepAux_pop, hR]
        simp only [List.head?_cons, List.tail_cons, stepAux_branch, cond_true, stepAux_push,
          stepAux_goto, Function.update_of_ne h2]
      obtain ⟨v', hv'⟩ := ih { v with bit := true, sym := a }
        (Function.update (Function.update s .kArrT t) arr (a :: s arr))
        (by simp [Function.update_of_ne h2.symm])
      have hseq : Function.update (Function.update (Function.update (Function.update s .kArrT t) arr (a :: s arr)) .kArrT []) arr
          (t.reverse ++ (Function.update (Function.update s .kArrT t) arr (a :: s arr)) arr) =
          Function.update (Function.update s .kArrT []) arr ((a :: t).reverse ++ s arr) := by
        funext k
        by_cases hk1 : k = arr
        · subst hk1; simp [List.reverse_cons, List.append_assoc]
        · by_cases hk2 : k = .kArrT
          · subst hk2; simp [Function.update_of_ne hk1]
          · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by simp; omega)⟩
  -- Step 3: appUCopy2 restores src from kT1
  have hcopy2 : ∀ (m : ℕ) (v : Reg) (s : K → List Γ'), s .kT1 = uList m →
      ∃ v', Reaches ⟨some (.appUCopy2 arr src r), v, s⟩
        ⟨some (.appURev2 arr r), v',
          Function.update (Function.update s .kT1 []) src (uList m ++ s src)⟩
        (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v s hR
      refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, hR]
      simp [uList, update_self_list s .kT1 [] hR]
    | succ m ih =>
      intro v s hR
      have hst : Reaches ⟨some (.appUCopy2 arr src r), v, s⟩
          ⟨some (.appUCopy2 arr src r), { v with bit := true },
            Function.update (Function.update s .kT1 (uList m)) src (.blank :: s src)⟩ 1 := by
        apply reaches_step
        rw [step_some, denseProg, stepAux_pop, hR]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto, Function.update_of_ne h5]
      obtain ⟨v', hv'⟩ := ih { v with bit := true }
        (Function.update (Function.update s .kT1 (uList m)) src (.blank :: s src))
        (by simp [Function.update_of_ne h5.symm])
      have hrep : uList m ++ .blank :: s src = uList (m + 1) ++ s src := uList_cons_append m (s src)
      have hseq : Function.update (Function.update (Function.update (Function.update s .kT1 (uList m)) src (.blank :: s src)) .kT1 []) src
          (uList m ++ (Function.update (Function.update s .kT1 (uList m)) src (.blank :: s src)) src) =
          Function.update (Function.update s .kT1 []) src (uList (m + 1) ++ s src) := by
        funext k
        by_cases hk1 : k = src
        · subst hk1; simp [hrep]
        · by_cases hk2 : k = .kT1
          · subst hk2; simp [Function.update_of_ne hk1]
          · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
  -- Step 2: appUCopy1 copies src onto kArrT and pushes .comma
  have hcopy1 : ∀ (k acc : ℕ) (v : Reg) (s : K → List Γ'),
      s src = uList k → s .kT1 = uList acc →
      ∃ v', Reaches ⟨some (.appUCopy1 arr src r), v, s⟩
        ⟨some (.appUCopy2 arr src r), v',
          Function.update (Function.update (Function.update s src []) .kT1 (uList (k + acc)))
            .kArrT (.comma :: (uList k ++ s .kArrT))⟩
        (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro acc v s hsrc' ht1'
      refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, hsrc']
      simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
        stepAux_branch, cond_false, stepAux_push, stepAux_goto, List.nil_append, Nat.zero_add,
        update_self_list s src [] hsrc']
      congr 2; funext k
      by_cases hk : k = .kArrT
      · subst hk; simp
      · by_cases hk2 : k = .kT1
        · subst hk2; simp [ht1', uList]
        · simp [Function.update_of_ne hk, Function.update_of_ne hk2]
    | succ k ih =>
      intro acc v s hsrc' ht1'
      have hst : Reaches ⟨some (.appUCopy1 arr src r), v, s⟩
          ⟨some (.appUCopy1 arr src r), { v with bit := true },
            Function.update (Function.update (Function.update s src (uList k)) .kT1 (uList (acc + 1)))
              .kArrT (.blank :: s .kArrT)⟩ 1 := by
        apply reaches_step
        rw [step_some, denseProg, stepAux_pop, hsrc']
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne h5.symm, Function.update_of_ne h4.symm,
          Function.update_of_ne (by decide : K.kArrT ≠ K.kT1)]
        rw [ht1']; rfl
      obtain ⟨v', hv'⟩ := ih (acc + 1) { v with bit := true }
        (Function.update (Function.update (Function.update s src (uList k)) .kT1 (uList (acc + 1)))
          .kArrT (.blank :: s .kArrT))
        (by simp [Function.update_of_ne h4, Function.update_of_ne h5])
        (by simp)
      have hrep : uList k ++ .blank :: s .kArrT = uList (k + 1) ++ s .kArrT := uList_cons_append k (s .kArrT)
      have hseq :
          Function.update
            (Function.update
              (Function.update
                (Function.update (Function.update (Function.update s src (uList k)) .kT1 (uList (acc + 1)))
                  .kArrT (.blank :: s .kArrT))
                src [])
              .kT1 (uList (k + (acc + 1))))
            .kArrT (.comma :: (uList k ++ (Function.update (Function.update (Function.update s src (uList k)) .kT1 (uList (acc + 1)))
              .kArrT (.blank :: s .kArrT)) .kArrT)) =
          Function.update (Function.update (Function.update s src []) .kT1 (uList (k + 1 + acc)))
            .kArrT (.comma :: (uList (k + 1) ++ s .kArrT)) := by
        funext j
        by_cases hj1 : j = .kArrT
        · subst hj1; simp [hrep]
        · by_cases hj2 : j = .kT1
          · subst hj2; simp [Nat.add_assoc, Nat.add_comm 1 acc]
          · by_cases hj3 : j = src
            · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
            · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
  -- Compose all 4 steps
  obtain ⟨v1, hr1⟩ := hrev1 (encList L) v s harr
  let s1 := Function.update (Function.update s arr []) .kArrT ((encList L).reverse ++ s .kArrT)
  obtain ⟨v2, hr2⟩ := hcopy1 x 0 v1 s1
    (by simp [s1, Function.update_of_ne h4, Function.update_of_ne h1.symm, hsrc])
    (by simp [s1, Function.update_of_ne h3.symm, ht1, uList])
  let s2 := Function.update (Function.update (Function.update s1 src []) .kT1 (uList (x + 0)))
    .kArrT (.comma :: (uList x ++ s1 .kArrT))
  obtain ⟨v3, hr3⟩ := hcopy2 x v2 s2 (by simp [s2])
  let s3 := Function.update (Function.update s2 .kT1 []) src (uList x ++ s2 src)
  have hs3_at : s3 .kArrT = .comma :: (uList x ++ (encList L).reverse) := by
    simp [s3, s2, s1, Function.update_of_ne h4.symm, hat]
  obtain ⟨v4, hr4⟩ := hrev2 (.comma :: (uList x ++ (encList L).reverse)) v3 s3 hs3_at
  have hrev_eq : (.comma :: (uList x ++ (encList L).reverse)).reverse = encList (L ++ [x]) := by
    simp [encList_append_singleton, uList_reverse, List.append_assoc]
  have hs4_eq :
      Function.update (Function.update s3 .kArrT []) arr
        ((.comma :: (uList x ++ (encList L).reverse)).reverse ++ s3 arr) =
      Function.update s arr (encList (L ++ [x])) := by
    have hs3_arr : s3 arr = [] := by
      simp [s3, s2, s1, Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]
    funext k
    by_cases hk1 : k = arr
    · subst hk1; simp [hs3_arr, hrev_eq]
    · by_cases hk2 : k = .kArrT
      · subst hk2; simp [Function.update_of_ne hk1, hat]
      · by_cases hk3 : k = src
        · subst hk3
          simp [s3, s2, Function.update_of_ne hk1, h4, h5, hsrc]
        · by_cases hk4 : k = .kT1
          · subst hk4; simp [s3, Function.update_of_ne hk1, Function.update_of_ne hk3, ht1]
          · simp [s3, s2, s1, Function.update_of_ne hk1, Function.update_of_ne hk2,
              Function.update_of_ne hk3, Function.update_of_ne hk4]
  rw [hs4_eq] at hr4
  have hlen : (.comma :: (uList x ++ (encList L).reverse)).length = x + (encList L).length + 1 := by
    simp [uList]
  exact ⟨v4, reaches_mono (reaches_trans (reaches_trans (reaches_trans hr1 hr2) hr3) hr4) (by omega)⟩

/-! #### Verified `mulU`, `divU`, `getAdj`, `getList`, and `incOdom` Subroutines -/

private lemma reaches_mulURest {a : K} (ha2 : a ≠ .kT2) (r : Ret)
    (v : Reg) (s : K → List Γ') (m : ℕ) (ht2 : s .kT2 = uList m) :
    ∃ v', Reaches ⟨some (.mulURest a r), v, s⟩
      ⟨some (.ret r), v', Function.update (Function.update s .kT2 []) a (uList m ++ s a)⟩
      (m + 1) := by
  induction m generalizing v s with
  | zero =>
    refine ⟨{ v with bit := false }, ?_⟩
    apply reaches_step
    rw [step_some, denseProg, stepAux_pop, ht2]
    simp [uList, update_self_list s .kT2 [] ht2]
  | succ m ih =>
    have hst : Reaches ⟨some (.mulURest a r), v, s⟩
        ⟨some (.mulURest a r), { v with bit := true },
          Function.update (Function.update s .kT2 (uList m)) a (.blank :: s a)⟩ 1 := by
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, ht2]
      simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
        stepAux_branch, cond_true, stepAux_push, stepAux_goto, Function.update_of_ne ha2]
    obtain ⟨v', hv'⟩ := ih { v with bit := true }
      (Function.update (Function.update s .kT2 (uList m)) a (.blank :: s a))
      (by simp [Function.update_of_ne ha2.symm])
    have hs_eq : Function.update
        (Function.update (Function.update (Function.update s .kT2 (uList m)) a (.blank :: s a)) .kT2 [])
        a (uList m ++ (Function.update (Function.update s .kT2 (uList m)) a (.blank :: s a)) a) =
        Function.update (Function.update s .kT2 []) a (uList (m + 1) ++ s a) := by
      funext k
      by_cases hk1 : k = a
      · subst hk1; simp [uList_cons_append]
      · by_cases hk2 : k = .kT2
        · subst hk2; simp [Function.update_of_ne hk1]
        · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
    rw [hs_eq] at hv'
    exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩

private lemma reaches_mulU {a b dst : K}
    (hab : a ≠ b) (ha_dst : a ≠ dst) (hb_dst : b ≠ dst)
    (ha1 : a ≠ .kT1) (ha2 : a ≠ .kT2) (hb1 : b ≠ .kT1) (hb2 : b ≠ .kT2)
    (hd1 : dst ≠ .kT1) (hd2 : dst ≠ .kT2) (r : Ret)
    (v : Reg) (s : K → List Γ') (x y : ℕ)
    (hsa : s a = uList x) (hsb : s b = uList y) (ht1 : s .kT1 = []) (ht2 : s .kT2 = []) :
    ∃ v', Reaches ⟨some (.mulULoop a b dst r), v, s⟩
      ⟨some (.ret r), v', Function.update s dst (uList (x * y) ++ s dst)⟩
      (x * (2 * y + 3) + x + 2) := by
  have hcopy2 : ∀ (m : ℕ) (v : Reg) (s : K → List Γ'), s .kT1 = uList m →
      ∃ v', Reaches ⟨some (.mulUCopy2 a b dst r), v, s⟩
        ⟨some (.mulULoop a b dst r), v', Function.update (Function.update s .kT1 []) b (uList m ++ s b)⟩
        (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v s h
      refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
      simp [uList, update_self_list s .kT1 [] h]
    | succ m ih =>
      intro v s h
      have hst : Reaches ⟨some (.mulUCopy2 a b dst r), v, s⟩
          ⟨some (.mulUCopy2 a b dst r), { v with bit := true },
            Function.update (Function.update s .kT1 (uList m)) b (.blank :: s b)⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto, Function.update_of_ne hb1]
      obtain ⟨v', hv'⟩ := ih { v with bit := true }
        (Function.update (Function.update s .kT1 (uList m)) b (.blank :: s b))
        (by simp [Function.update_of_ne hb1.symm])
      have hseq : Function.update
          (Function.update (Function.update (Function.update s .kT1 (uList m)) b (.blank :: s b)) .kT1 [])
          b (uList m ++ (Function.update (Function.update s .kT1 (uList m)) b (.blank :: s b)) b) =
          Function.update (Function.update s .kT1 []) b (uList (m + 1) ++ s b) := by
        funext k; by_cases hk1 : k = b
        · subst hk1; simp [uList_cons_append]
        · by_cases hk2 : k = .kT1
          · subst hk2; simp [Function.update_of_ne hk1]
          · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
  have hcopy1 : ∀ (k acc : ℕ) (v : Reg) (s : K → List Γ'),
      s b = uList k → s .kT1 = uList acc →
      ∃ v', Reaches ⟨some (.mulUCopy1 a b dst r), v, s⟩
        ⟨some (.mulULoop a b dst r), v',
          Function.update (Function.update (Function.update s .kT1 []) b (uList (k + acc)))
            dst (uList k ++ s dst)⟩
        (2 * k + acc + 2) := by
    intro k
    induction k with
    | zero =>
      intro acc v s hsb' ht1'
      have hst : Reaches ⟨some (.mulUCopy1 a b dst r), v, s⟩
          ⟨some (.mulUCopy2 a b dst r), { v with bit := false }, s⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsb']
        simp [uList, update_self_list s b [] hsb']
      obtain ⟨v', hv'⟩ := hcopy2 acc { v with bit := false } s ht1'
      have hseq : Function.update (Function.update s .kT1 []) b (uList acc ++ s b) =
          Function.update (Function.update (Function.update s .kT1 []) b (uList (0 + acc)))
            dst (uList 0 ++ s dst) := by
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [uList, Function.update_of_ne hb_dst.symm, Function.update_of_ne hd1]
        · by_cases hj2 : j = b
          · subst hj2; simp [hsb', uList, Function.update_of_ne hj1]
          · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
    | succ k ih =>
      intro acc v s hsb' ht1'
      have hst : Reaches ⟨some (.mulUCopy1 a b dst r), v, s⟩
          ⟨some (.mulUCopy1 a b dst r), { v with bit := true },
            Function.update (Function.update (Function.update s b (uList k)) .kT1 (uList (acc + 1)))
              dst (.blank :: s dst)⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsb']
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne hb1.symm, Function.update_of_ne hd1, Function.update_of_ne hb_dst.symm]
        rw [ht1']; rfl
      obtain ⟨v', hv'⟩ := ih (acc + 1) { v with bit := true }
        (Function.update (Function.update (Function.update s b (uList k)) .kT1 (uList (acc + 1)))
          dst (.blank :: s dst))
        (by simp [Function.update_of_ne hb_dst, Function.update_of_ne hb1])
        (by simp [Function.update_of_ne hd1.symm])
      have hseq :
          Function.update
            (Function.update
              (Function.update
                (Function.update (Function.update (Function.update s b (uList k)) .kT1 (uList (acc + 1)))
                  dst (.blank :: s dst))
                .kT1 [])
              b (uList (k + (acc + 1))))
            dst (uList k ++ (Function.update (Function.update (Function.update s b (uList k)) .kT1 (uList (acc + 1)))
              dst (.blank :: s dst)) dst) =
          Function.update (Function.update (Function.update s .kT1 []) b (uList (k + 1 + acc)))
            dst (uList (k + 1) ++ s dst) := by
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [uList_cons_append]
        · by_cases hj2 : j = b
          · subst hj2; simp [Function.update_of_ne hj1, Nat.add_assoc, Nat.add_comm 1 acc]
          · by_cases hj3 : j = .kT1
            · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
            · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
  have hloop : ∀ (k acc : ℕ) (v : Reg) (s : K → List Γ'),
      s a = uList k → s b = uList y → s .kT1 = [] → s .kT2 = uList acc →
      ∃ v', Reaches ⟨some (.mulULoop a b dst r), v, s⟩
        ⟨some (.ret r), v',
          Function.update (Function.update (Function.update s .kT2 []) a (uList (k + acc)))
            dst (uList (k * y) ++ s dst)⟩
        (k * (2 * y + 3) + (k + acc) + 2) := by
    intro k
    induction k with
    | zero =>
      intro acc v s hsa' _ _ ht2'
      have hst : Reaches ⟨some (.mulULoop a b dst r), v, s⟩
          ⟨some (.mulURest a r), { v with bit := false }, s⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsa']
        simp [uList, update_self_list s a [] hsa']
      obtain ⟨v', hv'⟩ := reaches_mulURest ha2 r { v with bit := false } s acc ht2'
      have hseq : Function.update (Function.update s .kT2 []) a (uList acc ++ s a) =
          Function.update (Function.update (Function.update s .kT2 []) a (uList (0 + acc)))
            dst (uList (0 * y) ++ s dst) := by
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [uList, Function.update_of_ne ha_dst.symm, Function.update_of_ne hd2]
        · by_cases hj2 : j = a
          · subst hj2; simp [hsa', uList, Function.update_of_ne hj1]
          · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
    | succ k ih =>
      intro acc v s hsa' hsb' ht1' ht2'
      let s1 := Function.update (Function.update s a (uList k)) .kT2 (uList (acc + 1))
      have hst : Reaches ⟨some (.mulULoop a b dst r), v, s⟩
          ⟨some (.mulUCopy1 a b dst r), { v with bit := true }, s1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsa']
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne ha2.symm, s1]
        rw [ht2']; rfl
      obtain ⟨v1, hc1⟩ := hcopy1 y 0 { v with bit := true } s1
        (by simp [s1, Function.update_of_ne hb2, Function.update_of_ne hab.symm, hsb'])
        (by simp [s1, Function.update_of_ne ha1.symm, ht1', uList])
      let s2 := Function.update (Function.update (Function.update s1 .kT1 []) b (uList (y + 0)))
        dst (uList y ++ s1 dst)
      obtain ⟨v2, hl2⟩ := ih (acc + 1) v1 s2
        (by simp [s2, s1, Function.update_of_ne ha_dst, Function.update_of_ne hab, Function.update_of_ne ha1, Function.update_of_ne ha2])
        (by simp [s2, Function.update_of_ne hb_dst])
        (by simp [s2, Function.update_of_ne hd1.symm, Function.update_of_ne hb1.symm])
        (by simp [s2, s1, Function.update_of_ne hd2.symm, Function.update_of_ne hb2.symm])
      have hseq :
          Function.update (Function.update (Function.update s2 .kT2 []) a (uList (k + (acc + 1))))
            dst (uList (k * y) ++ s2 dst) =
          Function.update (Function.update (Function.update s .kT2 []) a (uList (k + 1 + acc)))
            dst (uList ((k + 1) * y) ++ s dst) := by
        have hsdst : s2 dst = uList y ++ s dst := by
          simp [s2, s1, Function.update_of_ne hd2, Function.update_of_ne ha_dst.symm]
        have hrep : uList (k * y) ++ (uList y ++ s dst) = uList ((k + 1) * y) ++ s dst := by
          simp only [uList, ← List.append_assoc, ← List.replicate_add]
          congr 2; ring
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [hsdst, hrep]
        · by_cases hj2 : j = a
          · subst hj2; simp [Function.update_of_ne hj1, Nat.add_assoc, Nat.add_comm 1 acc]
          · by_cases hj3 : j = .kT2
            · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
            · by_cases hj4 : j = b
              · subst hj4; simp [s2, Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3, hsb']
              · by_cases hj5 : j = .kT1
                · subst hj5; simp [s2, Function.update_of_ne hj1, Function.update_of_ne hj2,
                    Function.update_of_ne hj4, ht1']
                · simp [s2, s1, Function.update_of_ne hj1, Function.update_of_ne hj2,
                    Function.update_of_ne hj3, Function.update_of_ne hj4, Function.update_of_ne hj5]
      rw [hseq] at hl2
      have hbound : 1 + (2 * y + 0 + 2) + (k * (2 * y + 3) + (k + (acc + 1)) + 2) ≤
          (k + 1) * (2 * y + 3) + (k + 1 + acc) + 2 := by nlinarith
      exact ⟨v2, reaches_mono (reaches_trans (reaches_trans hst hc1) hl2) hbound⟩
  obtain ⟨v', hv'⟩ := hloop x 0 v s hsa hsb ht1 ht2
  have hseq : Function.update (Function.update (Function.update s .kT2 []) a (uList (x + 0)))
      dst (uList (x * y) ++ s dst) = Function.update s dst (uList (x * y) ++ s dst) := by
    funext j; by_cases hj1 : j = dst
    · subst hj1; simp
    · by_cases hj2 : j = a
      · subst hj2; simp [Function.update_of_ne hj1, hsa]
      · by_cases hj3 : j = .kT2
        · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2, ht2]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
  rw [hseq] at hv'
  exact ⟨v', reaches_mono hv' (by omega)⟩

private lemma reaches_divU {a b q : K}
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (ha1 : a ≠ .kT1) (ha2 : a ≠ .kT2) (hb1 : b ≠ .kT1) (hb2 : b ≠ .kT2)
    (hq1 : q ≠ .kT1) (hq2 : q ≠ .kT2) (r : Ret)
    (v : Reg) (s : K → List Γ') (x y : ℕ) (hy : 0 < y)
    (hsa : s a = uList x) (hsb : s b = uList y) (ht1 : s .kT1 = []) (ht2 : s .kT2 = []) :
    ∃ v', Reaches ⟨some (.divUCmp1 a b q r), v, s⟩
      ⟨some (.ret r), v',
        Function.update (Function.update s a []) q (uList (x / y) ++ s q)⟩
      ((x / y + 1) * (4 * y + 5) + x + 2) := by
  have hclr : ∀ (m : ℕ) (v : Reg) (s : K → List Γ'), s a = uList m →
      ∃ v', Reaches ⟨some (.divUClr a r), v, s⟩ ⟨some (.ret r), v', Function.update s a []⟩ (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v s h; refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
      simp [uList, update_self_list s a [] h]
    | succ m ih =>
      intro v s h
      have hst : Reaches ⟨some (.divUClr a r), v, s⟩
          ⟨some (.divUClr a r), { v with bit := true }, Function.update s a (uList m)⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp [uList, List.replicate_succ]
      obtain ⟨v', hv'⟩ := ih { v with bit := true } (Function.update s a (uList m)) (by simp)
      rw [update_same_list] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
  have hrest : ∀ (m : ℕ) (v : Reg) (s : K → List Γ'), s .kT2 = uList m →
      ∃ v', Reaches ⟨some (.divURest a b q r), v, s⟩
        ⟨some (.divUCmp1 a b q r), v', Function.update (Function.update s .kT2 []) b (uList m ++ s b)⟩
        (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v s h; refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
      simp [uList, update_self_list s .kT2 [] h]
    | succ m ih =>
      intro v s h
      have hst : Reaches ⟨some (.divURest a b q r), v, s⟩
          ⟨some (.divURest a b q r), { v with bit := true },
            Function.update (Function.update s .kT2 (uList m)) b (.blank :: s b)⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto, Function.update_of_ne hb2]
      obtain ⟨v', hv'⟩ := ih { v with bit := true }
        (Function.update (Function.update s .kT2 (uList m)) b (.blank :: s b))
        (by simp [Function.update_of_ne hb2.symm])
      have hseq : Function.update (Function.update (Function.update (Function.update s .kT2 (uList m)) b (.blank :: s b)) .kT2 []) b
          (uList m ++ (Function.update (Function.update s .kT2 (uList m)) b (.blank :: s b)) b) =
          Function.update (Function.update s .kT2 []) b (uList (m + 1) ++ s b) := by
        funext k; by_cases hk1 : k = b
        · subst hk1; simp [uList_cons_append]
        · by_cases hk2 : k = .kT2
          · subst hk2; simp [Function.update_of_ne hk1]
          · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
  have hsub : ∀ (k d acc : ℕ) (v : Reg) (s : K → List Γ'),
      s a = uList (k + d) → s b = uList k → s .kT2 = uList acc →
      ∃ v', Reaches ⟨some (.divUSub a b q r), v, s⟩
        ⟨some (.divUCmp1 a b q r), v',
          Function.update (Function.update (Function.update (Function.update s .kT2 []) a (uList d))
            b (uList (k + acc))) q (.blank :: s q)⟩
        (2 * k + acc + 2) := by
    intro k
    induction k with
    | zero =>
      intro d acc v s hsa' hsb' ht2'
      have hst : Reaches ⟨some (.divUSub a b q r), v, s⟩
          ⟨some (.divURest a b q r), { v with bit := false }, Function.update s q (.blank :: s q)⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsb']
        simp [uList, update_self_list s b [] hsb']
      obtain ⟨v', hv'⟩ := hrest acc { v with bit := false } (Function.update s q (.blank :: s q))
        (by simp [Function.update_of_ne hq2.symm, ht2'])
      have hseq : Function.update (Function.update (Function.update s q (.blank :: s q)) .kT2 []) b
            (uList acc ++ (Function.update s q (.blank :: s q)) b) =
          Function.update (Function.update (Function.update (Function.update s .kT2 []) a (uList d))
            b (uList (0 + acc))) q (.blank :: s q) := by
        funext j; by_cases hj1 : j = q
        · subst hj1; simp [Function.update_of_ne hbq.symm, Function.update_of_ne hq2]
        · by_cases hj2 : j = b
          · subst hj2; simp [Function.update_of_ne hj1, hsb', uList]
          · by_cases hj3 : j = a
            · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne ha2, hsa']
            · by_cases hj4 : j = .kT2
              · subst hj4; simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
              · simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3, Function.update_of_ne hj4]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
    | succ k ih =>
      intro d acc v s hsa' hsb' ht2'
      have hsa2 : s a = .blank :: uList (k + d) := by
        rw [hsa']; simp [uList, Nat.succ_add, List.replicate_succ]
      let s1 := Function.update (Function.update (Function.update s b (uList k)) .kT2 (uList (acc + 1))) a (uList (k + d))
      have hst : Reaches ⟨some (.divUSub a b q r), v, s⟩
          ⟨some (.divUSub a b q r), { v with bit := true }, s1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsb']
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_pop, stepAux_goto,
          Function.update_of_ne hb2.symm, Function.update_of_ne ha2, Function.update_of_ne hab, s1]
        rw [ht2', hsa2]; rfl
      obtain ⟨v', hv'⟩ := ih d (acc + 1) { v with bit := true } s1
        (by simp [s1])
        (by simp [s1, Function.update_of_ne hab.symm, Function.update_of_ne hb2])
        (by simp [s1, Function.update_of_ne ha2.symm])
      have hseq :
          Function.update (Function.update (Function.update (Function.update s1 .kT2 []) a (uList d))
            b (uList (k + (acc + 1)))) q (.blank :: s1 q) =
          Function.update (Function.update (Function.update (Function.update s .kT2 []) a (uList d))
            b (uList (k + 1 + acc))) q (.blank :: s q) := by
        funext j; by_cases hj1 : j = q
        · subst hj1; simp [s1, Function.update_of_ne haq.symm, Function.update_of_ne hq2, Function.update_of_ne hbq.symm]
        · by_cases hj2 : j = b
          · subst hj2; simp [Function.update_of_ne hj1, Nat.add_assoc, Nat.add_comm 1 acc]
          · by_cases hj3 : j = a
            · subst hj3; simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
            · by_cases hj4 : j = .kT2
              · subst hj4; simp [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3]
              · simp [s1, Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_of_ne hj3, Function.update_of_ne hj4]
      rw [hseq] at hv'
      exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
  have hcmp2 : ∀ (m : ℕ) (v : Reg) (s : K → List Γ'), s .kT1 = uList m →
      ∃ v', v'.cmp = v.cmp ∧
        Reaches ⟨some (.divUCmp2 a b q r), v, s⟩
          ⟨some (if v.cmp == .lt then .divUClr a r else .divUSub a b q r), v',
            Function.update (Function.update (Function.update s .kT1 []) a (uList m ++ s a))
              b (uList m ++ s b)⟩
          (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v s h; refine ⟨{ v with bit := false }, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
      simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, List.nil_append,
        Option.isSome_none, stepAux_branch, cond_false, stepAux_goto,
        update_self_list s .kT1 [] h, update_self_list s a (s a) rfl, update_self_list s b (s b) rfl]
      cases hc : (v.cmp == .lt) <;> simp
    | succ m ih =>
      intro v s h
      have hst : Reaches ⟨some (.divUCmp2 a b q r), v, s⟩
          ⟨some (.divUCmp2 a b q r), { v with bit := true },
            Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a))
              b (.blank :: s b)⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne ha1, Function.update_of_ne hb1, Function.update_of_ne hab.symm]
      obtain ⟨v', hcmp, hv'⟩ := ih { v with bit := true }
        (Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a))
          b (.blank :: s b))
        (by simp [Function.update_of_ne hb1.symm, Function.update_of_ne ha1.symm])
      have hseq :
          Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a)) b (.blank :: s b))
            .kT1 []) a (uList m ++ (Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a)) b (.blank :: s b)) a))
            b (uList m ++ (Function.update (Function.update (Function.update s .kT1 (uList m)) a (.blank :: s a)) b (.blank :: s b)) b) =
          Function.update (Function.update (Function.update s .kT1 []) a (uList (m + 1) ++ s a))
            b (uList (m + 1) ++ s b) := by
        funext k; by_cases hk1 : k = b
        · subst hk1; simp [uList_cons_append]
        · by_cases hk2 : k = a
          · subst hk2; simp [Function.update_of_ne hk1, uList_cons_append]
          · by_cases hk3 : k = .kT1
            · subst hk3; simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
            · simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3]
      rw [hseq] at hv'
      exact ⟨v', hcmp, reaches_mono (reaches_trans hst hv') (by omega)⟩
  have hcmp1 : ∀ (k₁ k₂ acc : ℕ) (v : Reg) (s : K → List Γ'),
      s a = uList k₁ → s b = uList k₂ → s .kT1 = uList acc →
      ∃ v', Reaches ⟨some (.divUCmp1 a b q r), v, s⟩
        ⟨some (if k₁ < k₂ then .divUClr a r else .divUSub a b q r), v',
          Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + k₁)))
            b (uList (acc + k₂))⟩
        (2 * min k₁ k₂ + acc + 2) := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ acc v s hsa' hsb' ht1'
      cases k₂ with
      | zero =>
        have hst : Reaches ⟨some (.divUCmp1 a b q r), v, s⟩
            ⟨some (.divUCmp2 a b q r), { v with bit := false, cmp := .eq }, s⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsa']
          simp [uList, update_self_list s a [] hsa', hsb']
        obtain ⟨v', _, hv'⟩ := hcmp2 acc { v with bit := false, cmp := .eq } s ht1'
        have hseq : Function.update (Function.update (Function.update s .kT1 []) a (uList acc ++ s a))
            b (uList acc ++ s b) =
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + 0)))
              b (uList (acc + 0)) := by simp [hsa', hsb', uList]
        rw [hseq] at hv'
        exact ⟨v', reaches_mono (reaches_trans hst (by simpa using hv')) (by omega)⟩
      | succ k₂ =>
        have hst : Reaches ⟨some (.divUCmp1 a b q r), v, s⟩
            ⟨some (.divUCmp2 a b q r), { v with bit := false, cmp := .lt }, s⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsa']
          simp [uList, List.replicate_succ, update_self_list s a [] hsa', hsb']
        obtain ⟨v', _, hv'⟩ := hcmp2 acc { v with bit := false, cmp := .lt } s ht1'
        have hseq : Function.update (Function.update (Function.update s .kT1 []) a (uList acc ++ s a))
            b (uList acc ++ s b) =
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + 0)))
              b (uList (acc + (k₂ + 1))) := by simp [hsa', hsb', uList]
        rw [hseq] at hv'
        exact ⟨v', reaches_mono (reaches_trans hst (by simpa using hv')) (by omega)⟩
    | succ k₁ ih =>
      intro k₂ acc v s hsa' hsb' ht1'
      cases k₂ with
      | zero =>
        have hst : Reaches ⟨some (.divUCmp1 a b q r), v, s⟩
            ⟨some (.divUCmp2 a b q r), { v with bit := false, cmp := .gt }, s⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsa']
          simp only [uList, List.replicate_succ, List.replicate_zero, List.head?_cons, List.tail_cons,
            Option.isSome_some, stepAux_branch, cond_true, stepAux_pop, Function.update_of_ne hab.symm,
            hsb', List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, stepAux_push,
            stepAux_load, stepAux_goto]
          congr 2; funext k; by_cases hk1 : k = a
          · subst hk1; simp [hsa', uList, List.replicate_succ, Function.update_of_ne hab]
          · by_cases hk2 : k = b
            · subst hk2; simp [Function.update_of_ne hk1, hsb', uList]
            · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
        obtain ⟨v', _, hv'⟩ := hcmp2 acc { v with bit := false, cmp := .gt } s ht1'
        have hseq : Function.update (Function.update (Function.update s .kT1 []) a (uList acc ++ s a))
            b (uList acc ++ s b) =
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + (k₁ + 1))))
              b (uList (acc + 0)) := by simp [hsa', hsb', uList]
        rw [hseq] at hv'
        exact ⟨v', reaches_mono (reaches_trans hst (by simpa using hv')) (by omega)⟩
      | succ k₂ =>
        have hst : Reaches ⟨some (.divUCmp1 a b q r), v, s⟩
            ⟨some (.divUCmp1 a b q r), { v with bit := true },
              Function.update (Function.update (Function.update s a (uList k₁)) b (uList k₂))
                .kT1 (uList (acc + 1))⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hsa']
          simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
            stepAux_branch, cond_true, stepAux_pop, Function.update_of_ne hab.symm, hsb',
            stepAux_push, Function.update_of_ne hb1.symm, Function.update_of_ne ha1.symm, stepAux_goto]
          rw [ht1']; rfl
        obtain ⟨v', hv'⟩ := ih k₂ (acc + 1) { v with bit := true }
          (Function.update (Function.update (Function.update s a (uList k₁)) b (uList k₂))
            .kT1 (uList (acc + 1)))
          (by simp [Function.update_of_ne ha1, Function.update_of_ne hab])
          (by simp [Function.update_of_ne hb1])
          (by simp)
        have hseq :
            Function.update (Function.update (Function.update
              (Function.update (Function.update (Function.update s a (uList k₁)) b (uList k₂)) .kT1 (uList (acc + 1)))
              .kT1 []) a (uList (acc + 1 + k₁))) b (uList (acc + 1 + k₂)) =
            Function.update (Function.update (Function.update s .kT1 []) a (uList (acc + (k₁ + 1))))
              b (uList (acc + (k₂ + 1))) := by
          funext k; by_cases hk1 : k = b
          · subst hk1; simp [Nat.add_assoc, Nat.add_comm 1 k₂]
          · by_cases hk2 : k = a
            · subst hk2; simp [Function.update_of_ne hk1, Nat.add_assoc, Nat.add_comm 1 k₁]
            · by_cases hk3 : k = .kT1
              · subst hk3; simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
              · simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3]
        rw [hseq] at hv'
        have hlt_eq : (k₁ < k₂) ↔ (k₁ + 1 < k₂ + 1) := by omega
        simp only [hlt_eq] at hv'
        exact ⟨v', reaches_mono (reaches_trans hst hv') (by omega)⟩
  -- Strong induction on x
  have hmain : ∀ x : ℕ, ∀ (v : Reg) (s : K → List Γ'),
      s a = uList x → s b = uList y → s .kT1 = [] → s .kT2 = [] →
      ∃ v', Reaches ⟨some (.divUCmp1 a b q r), v, s⟩
        ⟨some (.ret r), v',
          Function.update (Function.update s a []) q (uList (x / y) ++ s q)⟩
        ((x / y + 1) * (4 * y + 5) + x + 2) := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro v s hsa' hsb' ht1' ht2'
      obtain ⟨v1, hc1⟩ := hcmp1 x y 0 v s hsa' hsb' ht1'
      have hs_same : Function.update (Function.update (Function.update s .kT1 []) a (uList (0 + x)))
          b (uList (0 + y)) = s := by
        funext k; by_cases hk1 : k = b
        · subst hk1; simp [hsb']
        · by_cases hk2 : k = a
          · subst hk2; simp [Function.update_of_ne hk1, hsa']
          · by_cases hk3 : k = .kT1
            · subst hk3; simp [Function.update_of_ne hk1, Function.update_of_ne hk2, ht1']
            · simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3]
      rw [hs_same] at hc1
      by_cases hlt : x < y
      · rw [if_pos hlt] at hc1
        obtain ⟨v2, hcl⟩ := hclr x v1 s hsa'
        have hdiv0 : x / y = 0 := Nat.div_eq_of_lt hlt
        have hseq : Function.update s a [] =
            Function.update (Function.update s a []) q (uList (x / y) ++ s q) := by
          rw [hdiv0]; funext k; by_cases hk : k = q
          · subst hk; simp [uList, Function.update_of_ne haq.symm]
          · simp [Function.update_of_ne hk]
        rw [hseq] at hcl
        have hbound : 2 * min x y + 0 + 2 + (x + 1) ≤ (x / y + 1) * (4 * y + 5) + x + 2 := by
          have : min x y ≤ y := min_le_right _ _
          nlinarith
        exact ⟨v2, reaches_mono (reaches_trans hc1 hcl) hbound⟩
      · rw [if_neg hlt] at hc1
        have hge : y ≤ x := not_lt.mp hlt
        let d := x - y
        have hxd : x = y + d := by omega
        obtain ⟨v2, hsb_r⟩ := hsub y d 0 v1 s (by rw [← hxd]; exact hsa') hsb' ht2'
        let s1 := Function.update (Function.update (Function.update (Function.update s .kT2 []) a (uList d))
          b (uList (y + 0))) q (.blank :: s q)
        obtain ⟨v3, hrec⟩ := ih d (by omega) v2 s1
          (by simp [s1, Function.update_of_ne haq, Function.update_of_ne hab])
          (by simp [s1, Function.update_of_ne hbq])
          (by simp [s1, Function.update_of_ne hq1.symm, Function.update_of_ne hb1.symm,
            Function.update_of_ne ha1.symm, ht1'])
          (by simp [s1, Function.update_of_ne hq2.symm, Function.update_of_ne hb2.symm, Function.update_of_ne ha2.symm])
        have hdiv_step : x / y = d / y + 1 := by
          have := Nat.div_eq_sub_div hy hge
          omega
        have hseq : Function.update (Function.update s1 a []) q (uList (d / y) ++ s1 q) =
            Function.update (Function.update s a []) q (uList (x / y) ++ s q) := by
          funext k; by_cases hk1 : k = q
          · subst hk1; simp [s1, uList_cons_append, hdiv_step]
          · by_cases hk2 : k = a
            · subst hk2; simp [Function.update_of_ne hk1]
            · by_cases hk3 : k = b
              · subst hk3; simp [s1, Function.update_of_ne hk1, Function.update_of_ne hk2, hsb']
              · by_cases hk4 : k = .kT2
                · subst hk4; simp [s1, Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3, ht2']
                · simp [s1, Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3, Function.update_of_ne hk4]
        rw [hseq] at hrec
        have hbound : 2 * min x y + 0 + 2 + (2 * y + 0 + 2) + ((d / y + 1) * (4 * y + 5) + d + 2) ≤
            (x / y + 1) * (4 * y + 5) + x + 2 := by
          have hmin : min x y = y := min_eq_right hge
          rw [hmin, hdiv_step]
          nlinarith
        exact ⟨v3, reaches_mono (reaches_trans (reaches_trans hc1 hsb_r) hrec) hbound⟩
  exact hmain x v s hsa hsb ht1 ht2

/-! #### Verified `getAdj`, `getList`, and `incOdom` Subroutines -/

private lemma adjList_length {n : ℕ} (adj : Fin n → Fin n → Bool) :
    (adjList adj).length = n * n := by
  unfold adjList
  rw [List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma adjList_mem_bit {n : ℕ} (adj : Fin n → Fin n → Bool) {x : Γ'}
    (hx : x ∈ adjList adj) : ∃ b : Bool, x = Γ'.bit b := by
  unfold adjList at hx
  rw [List.mem_flatten] at hx
  rcases hx with ⟨row, hrow, hxr⟩
  rw [List.mem_ofFn] at hrow
  rcases hrow with ⟨v, rfl⟩
  rw [List.mem_ofFn] at hxr
  rcases hxr with ⟨w, rfl⟩
  exact ⟨adj v w, rfl⟩

private lemma adjList_drop_head {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) :
    ((adjList adj).drop (u.val * n + v.val)).head? = some (Γ'.bit (adj u v)) := by
  let rows : List (List Γ') := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => Γ'.bit (adj i j)
  have hsplit : rows = rows.take u.val ++ (List.ofFn fun j : Fin n => Γ'.bit (adj u j)) :: rows.drop (u.val + 1) := by
    have h1 := (List.take_append_drop u.val rows).symm
    have h2 : rows.drop u.val = (List.ofFn fun j : Fin n => Γ'.bit (adj u j)) :: rows.drop (u.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [rows, u.isLt])]
      simp [rows]
    rw [← h2]; exact h1
  have htake_len : (rows.take u.val).flatten.length = u.val * n := by
    rw [List.length_flatten, List.map_take]
    have hmap : rows.map List.length = List.replicate n n := by
      apply List.ext_getElem
      · simp [rows]
      · intro i hi _; simp [rows]
    rw [hmap, List.take_replicate, min_eq_left (le_of_lt u.isLt), List.sum_replicate, smul_eq_mul]
  have hdrop : (adjList adj).drop (u.val * n + v.val) =
      ((List.ofFn fun j : Fin n => Γ'.bit (adj u j)).drop v.val) ++ (rows.drop (u.val + 1)).flatten := by
    change rows.flatten.drop (u.val * n + v.val) = _
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons, List.drop_append, htake_len,
      List.drop_eq_nil_of_le (by rw [htake_len]; omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp [le_of_lt v.isLt])]
  rw [hdrop, List.head?_append_of_ne_nil]
  · rw [List.head?_drop, List.getElem?_eq_getElem (by simp [v.isLt])]; simp
  · simp [v.isLt]

private lemma encList_length_le {L : List ℕ} {M : ℕ} (hM : ∀ x ∈ L, x ≤ M) :
    (encList L).length ≤ L.length * (M + 1) := by
  induction L with
  | nil => simp [encList]
  | cons x xs ih =>
    simp only [encList, List.flatMap_cons, List.length_append, uList, List.length_replicate,
      List.length_cons, List.length_nil]
    have hx : x ≤ M := hM x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
    simp only [encList, uList] at hxs
    nlinarith

private lemma reaches_getAdjRestore (r : Ret) (v : Reg) (s : K → List Γ')
    (L : List Γ') (hL : s .kAdjT = L) (hno : ∀ c ∈ L, c ≠ Γ'.comma) :
    ∃ v', v'.flag = v.flag ∧ v'.bit = v.bit ∧
      Reaches ⟨some (.getAdjRestore r), v, s⟩
        ⟨some (.ret r), v', Function.update (Function.update s .kAdjT []) .kAdj (L.reverse ++ s .kAdj)⟩
        (L.length + 1) := by
  induction L generalizing v s with
  | nil =>
    refine ⟨{ v with sym := .comma }, rfl, rfl, ?_⟩
    apply reaches_step
    rw [step_some, denseProg, stepAux_pop, hL]
    simp only [List.head?_nil, List.tail_nil, bne_self_eq_false, stepAux_branch, cond_false,
      stepAux_goto, List.reverse_nil, List.nil_append, update_self_list s .kAdjT [] hL,
      update_self_list s .kAdj (s .kAdj) rfl]
  | cons c cs ih =>
    have hc : c ≠ Γ'.comma := hno c (List.mem_cons_self ..)
    have hcbne : (c != Γ'.comma) = true := by simp [hc]
    let s1 := Function.update (Function.update s .kAdjT cs) .kAdj (c :: s .kAdj)
    have hstep : Reaches ⟨some (.getAdjRestore r), v, s⟩
        ⟨some (.getAdjRestore r), { v with sym := c }, s1⟩ 1 := by
      apply reaches_step
      rw [step_some, denseProg, stepAux_pop, hL]
      simp [hcbne, s1]
    obtain ⟨v', hvf, hvb, hr⟩ := ih { v with sym := c } s1 (by simp [s1])
      (fun x hx => hno x (List.mem_cons_of_mem _ hx))
    refine ⟨v', hvf, hvb, ?_⟩
    have hupd : Function.update (Function.update s1 .kAdjT []) .kAdj (cs.reverse ++ s1 .kAdj) =
        Function.update (Function.update s .kAdjT []) .kAdj ((c :: cs).reverse ++ s .kAdj) := by
      funext j; by_cases hj1 : j = .kAdj
      · subst hj1; simp [s1]
      · by_cases hj2 : j = .kAdjT
        · subst hj2; simp [s1, hj1]
        · simp [s1, hj1, hj2]
    rw [hupd] at hr
    exact reaches_mono (reaches_trans hstep hr) (by simp; omega)

private lemma reaches_getAdj {row col : K}
    (hrow : row ≠ .kN ∧ row ≠ .kAdj ∧ row ≠ .kAdjT ∧ row ≠ .kT1 ∧ row ≠ .kT2)
    (hcol : col ≠ .kN ∧ col ≠ .kAdj ∧ col ≠ .kAdjT ∧ col ≠ .kT1 ∧ col ≠ .kT2)
    (hrc : row ≠ col) (r : Ret) (v0 : Reg) (s : K → List Γ')
    {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n)
    (hN : s .kN = uList n) (hAdj : s .kAdj = adjList adj) (hAdjT : s .kAdjT = [])
    (hR : s row = uList u.val) (hC : s col = uList v.val)
    (hT1 : s .kT1 = []) (hT2 : s .kT2 = []) :
    ∃ v', v'.flag = v0.flag ∧ v'.bit = adj u v ∧
      Reaches ⟨some (.getAdjRow row col r), v0, s⟩ ⟨some (.ret r), v', s⟩
        (6 * (n + 1) ^ 2 + 10) := by
  have hshiftN : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ') (L : List Γ'),
      st .kN = uList k → st .kT2 = uList a → st .kAdj = L → k ≤ L.length →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getAdjShiftN row col r), vr, st⟩
          ⟨some (.getAdjRestN row col r), vr',
            Function.update (Function.update (Function.update (Function.update st .kN [])
              .kT2 (uList (k + a))) .kAdj (L.drop k)) .kAdjT ((L.take k).reverse ++ st .kAdjT)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a vr st L hNk hT2a hAL _
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hNk]
      simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
        stepAux_branch, cond_false, stepAux_goto, Nat.zero_add, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append]
      congr 2; funext j; by_cases hj1 : j = .kAdjT
      · subst hj1; simp
      · by_cases hj2 : j = .kAdj
        · subst hj2; simp [hAL, hj1]
        · by_cases hj3 : j = .kT2
          · subst hj3; simp [hT2a, uList, hj1, hj2]
          · by_cases hj4 : j = .kN
            · subst hj4; simp [hj1, hj2, hj3]
            · simp [hj1, hj2, hj3, hj4]
    | succ k ih =>
      intro a vr st L hNk hT2a hAL hkle
      cases L with
      | nil => simp at hkle
      | cons c cs =>
        let st1 := Function.update (Function.update (Function.update (Function.update st .kN (uList k))
          .kT2 (uList (a + 1))) .kAdj cs) .kAdjT (c :: st .kAdjT)
        have hstep : Reaches ⟨some (.getAdjShiftN row col r), vr, st⟩
            ⟨some (.getAdjShiftN row col r), { vr with bit := true, sym := c }, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hNk]
          simp [uList, List.replicate_succ, hT2a, hAL, st1]
        obtain ⟨vr', hvf, hr⟩ := ih (a + 1) { vr with bit := true, sym := c } st1 cs
          (by simp [st1]) (by simp [st1]) (by simp [st1]) (by simp at hkle; omega)
        refine ⟨vr', hvf, ?_⟩
        have hseq :
            Function.update (Function.update (Function.update (Function.update st1 .kN [])
              .kT2 (uList (k + (a + 1)))) .kAdj (cs.drop k)) .kAdjT ((cs.take k).reverse ++ st1 .kAdjT) =
            Function.update (Function.update (Function.update (Function.update st .kN [])
              .kT2 (uList (k + 1 + a))) .kAdj ((c :: cs).drop (k + 1)))
              .kAdjT (((c :: cs).take (k + 1)).reverse ++ st .kAdjT) := by
          funext j; by_cases hj1 : j = .kAdjT
          · subst hj1; simp [st1, List.take_succ_cons, List.reverse_cons, List.append_assoc]
          · by_cases hj2 : j = .kAdj
            · subst hj2; simp [hj1]
            · by_cases hj3 : j = .kT2
              · subst hj3; simp [hj1, hj2, Nat.add_assoc, Nat.add_comm 1 a]
              · by_cases hj4 : j = .kN
                · subst hj4; simp [hj1, hj2, hj3]
                · simp [st1, hj1, hj2, hj3, hj4]
        rw [hseq] at hr
        exact reaches_mono (reaches_trans hstep hr) (by omega)
  have hrestN : ∀ (k : ℕ) (vr : Reg) (st : K → List Γ'), st .kT2 = uList k →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getAdjRestN row col r), vr, st⟩
          ⟨some (.getAdjRow row col r), vr',
            Function.update (Function.update st .kT2 []) .kN (uList k ++ st .kN)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro vr st hT2k; refine ⟨{ vr with bit := false }, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT2k]
      simp [uList, update_self_list st .kT2 [] hT2k]
    | succ k ih =>
      intro vr st hT2k
      let st1 := Function.update (Function.update st .kT2 (uList k)) .kN (.blank :: st .kN)
      have hstep : Reaches ⟨some (.getAdjRestN row col r), vr, st⟩
          ⟨some (.getAdjRestN row col r), { vr with bit := true }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT2k]
        simp [uList, List.replicate_succ, st1]
      obtain ⟨vr', hvf, hr⟩ := ih { vr with bit := true } st1 (by simp [st1])
      refine ⟨vr', hvf, ?_⟩
      have hseq : Function.update (Function.update st1 .kT2 []) .kN (uList k ++ st1 .kN) =
          Function.update (Function.update st .kT2 []) .kN (uList (k + 1) ++ st .kN) := by
        funext j; by_cases hj1 : j = .kN
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = .kT2
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact reaches_mono (reaches_trans hstep hr) (by omega)
  have hrowLoop : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ') (L : List Γ'),
      st row = uList k → st .kT1 = uList a → st .kN = uList n → st .kT2 = [] →
      st .kAdj = L → k * n ≤ L.length →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getAdjRow row col r), vr, st⟩
          ⟨some (.getAdjRestRow row col r), vr',
            Function.update (Function.update (Function.update (Function.update st row [])
              .kT1 (uList (k + a))) .kAdj (L.drop (k * n)))
              .kAdjT ((L.take (k * n)).reverse ++ st .kAdjT)⟩
          (k * (2 * n + 3) + 1) := by
    intro k
    induction k with
    | zero =>
      intro a vr st L hRk hT1a _ _ hAL _
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      simpa using reaches_step (by
        rw [step_some, denseProg, stepAux_pop, hRk]
        simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
          stepAux_branch, cond_false, stepAux_goto, update_self_list st row [] hRk]
        congr 2; funext j; by_cases hj1 : j = .kAdjT
        · subst hj1; simp
        · by_cases hj2 : j = .kAdj
          · subst hj2; simp [hAL, hj1]
          · by_cases hj3 : j = .kT1
            · subst hj3; simp [hT1a, uList, hj1, hj2]
            · by_cases hj4 : j = row
              · subst hj4; simp [hj1, hj2, hj3, hRk, uList]
              · simp [hj1, hj2, hj3])
    | succ k ih =>
      intro a vr st L hRk hT1a hNk hT2k hAL hle
      let st1 := Function.update (Function.update st row (uList k)) .kT1 (uList (a + 1))
      have hst : Reaches ⟨some (.getAdjRow row col r), vr, st⟩
          ⟨some (.getAdjShiftN row col r), { vr with bit := true }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hRk]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne hrow.2.2.2.1.symm, st1]
        rw [hT1a]; rfl
      have hnle : n ≤ L.length := by
        have : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos k)
        omega
      obtain ⟨v1, hvf1, hsh⟩ := hshiftN n 0 { vr with bit := true } st1 L
        (by simp [st1, Function.update_of_ne hrow.1.symm, hNk])
        (by simp [st1, Function.update_of_ne hrow.2.2.2.2.symm, hT2k, uList])
        (by simp [st1, Function.update_of_ne hrow.2.1.symm, hAL]) hnle
      let st2 := Function.update (Function.update (Function.update (Function.update st1 .kN [])
        .kT2 (uList (n + 0))) .kAdj (L.drop n)) .kAdjT ((L.take n).reverse ++ st1 .kAdjT)
      obtain ⟨v2, hvf2, hrn⟩ := hrestN n v1 st2 (by simp [st2])
      let st3 := Function.update (Function.update st2 .kT2 []) .kN (uList n ++ st2 .kN)
      obtain ⟨v3, hvf3, hrec⟩ := ih (a + 1) v2 st3 (L.drop n)
        (by simp [st3, st2, st1, Function.update_of_ne hrow.1, Function.update_of_ne hrow.2.2.2.2,
          Function.update_of_ne hrow.2.2.1, Function.update_of_ne hrow.2.1, Function.update_of_ne hrow.2.2.2.1])
        (by simp [st3, st2, st1])
        (by simp [st3, st2])
        (by simp [st3])
        (by simp [st3, st2])
        (by simp only [List.length_drop]; have : (k + 1) * n = k * n + n := by ring
            omega)
      refine ⟨v3, hvf3.trans (hvf2.trans hvf1), ?_⟩
      have hdrop_eq : (L.drop n).drop (k * n) = L.drop ((k + 1) * n) := by
        rw [List.drop_drop]; congr 1; ring
      have htake_eq : ((L.drop n).take (k * n)).reverse ++ ((L.take n).reverse ++ st .kAdjT) =
          (L.take ((k + 1) * n)).reverse ++ st .kAdjT := by
        rw [← List.append_assoc, ← List.reverse_append]
        have : L.take n ++ (L.drop n).take (k * n) = L.take ((k + 1) * n) := by
          rw [← List.take_add]; congr 1; ring
        rw [this]
      have hseq :
          Function.update (Function.update (Function.update (Function.update st3 row [])
            .kT1 (uList (k + (a + 1)))) .kAdj ((L.drop n).drop (k * n)))
            .kAdjT (((L.drop n).take (k * n)).reverse ++ st3 .kAdjT) =
          Function.update (Function.update (Function.update (Function.update st row [])
            .kT1 (uList (k + 1 + a))) .kAdj (L.drop ((k + 1) * n)))
            .kAdjT ((L.take ((k + 1) * n)).reverse ++ st .kAdjT) := by
        have hst3_at : st3 .kAdjT = (L.take n).reverse ++ st .kAdjT := by
          simp [st3, st2, st1, Function.update_of_ne hrow.2.2.1.symm]
        funext j; by_cases hj1 : j = .kAdjT
        · subst hj1; simp [hst3_at, htake_eq]
        · by_cases hj2 : j = .kAdj
          · subst hj2; simp [hj1, hdrop_eq]
          · by_cases hj3 : j = .kT1
            · subst hj3; simp [hj1, hj2, Nat.add_assoc, Nat.add_comm 1 a]
            · by_cases hj4 : j = row
              · subst hj4; simp [hj1, hj2, hj3]
              · by_cases hj5 : j = .kN
                · subst hj5; simp [st3, st2, hj1, hj2, hj3, hj4, hNk]
                · by_cases hj6 : j = .kT2
                  · subst hj6; simp [st3, hj1, hj2, hj3, hj4, hj5, hT2k]
                  · simp [st3, st2, st1, hj1, hj2, hj3, hj4, hj5, hj6]
      rw [hseq] at hrec
      have hbound : 1 + (n + 1) + (n + 1) + (k * (2 * n + 3) + 1) ≤ (k + 1) * (2 * n + 3) + 1 := by
        nlinarith
      exact reaches_mono (reaches_trans (reaches_trans (reaches_trans hst hsh) hrn) hrec) hbound
  have hrestRow : ∀ (k : ℕ) (vr : Reg) (st : K → List Γ'), st .kT1 = uList k →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getAdjRestRow row col r), vr, st⟩
          ⟨some (.getAdjCol col r), vr',
            Function.update (Function.update st .kT1 []) row (uList k ++ st row)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro vr st hT1k; refine ⟨{ vr with bit := false }, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT1k]
      simp [uList, update_self_list st .kT1 [] hT1k]
    | succ k ih =>
      intro vr st hT1k
      let st1 := Function.update (Function.update st .kT1 (uList k)) row (.blank :: st row)
      have hstep : Reaches ⟨some (.getAdjRestRow row col r), vr, st⟩
          ⟨some (.getAdjRestRow row col r), { vr with bit := true }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT1k]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne hrow.2.2.2.1, st1]
      obtain ⟨vr', hvf, hr⟩ := ih { vr with bit := true } st1 (by simp [st1, Function.update_of_ne hrow.2.2.2.1.symm])
      refine ⟨vr', hvf, ?_⟩
      have hseq : Function.update (Function.update st1 .kT1 []) row (uList k ++ st1 row) =
          Function.update (Function.update st .kT1 []) row (uList (k + 1) ++ st row) := by
        funext j; by_cases hj1 : j = row
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = .kT1
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact reaches_mono (reaches_trans hstep hr) (by omega)
  have hcolLoop : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ') (L : List Γ'),
      st col = uList k → st .kT1 = uList a → st .kAdj = L → k ≤ L.length →
      ∃ vr', vr'.flag = vr.flag ∧ vr'.bit = ((L.drop k).head? == some (.bit true)) ∧
        Reaches ⟨some (.getAdjCol col r), vr, st⟩
          ⟨some (.getAdjRestCol col r), vr',
            Function.update (Function.update (Function.update (Function.update st col [])
              .kT1 (uList (k + a))) .kAdj (L.drop k))
              .kAdjT ((L.take k).reverse ++ st .kAdjT)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a vr st L hCk hT1a hAL _
      refine ⟨{ vr with bit := (L.head? == some (.bit true)) }, rfl, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hCk]
      simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
        stepAux_branch, cond_false, stepAux_peek, hAL,
        stepAux_goto, Nat.zero_add, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append,
        update_self_list st col [] hCk]
      congr 2; funext j; by_cases hj1 : j = .kAdjT
      · subst hj1; simp
      · by_cases hj2 : j = .kAdj
        · subst hj2; simp [hAL, hj1]
        · by_cases hj3 : j = .kT1
          · subst hj3; simp [hT1a, uList, hj1, hj2]
          · by_cases hj4 : j = col
            · subst hj4; simp [hj1, hj2, hj3, hCk, uList]
            · simp [hj1, hj2, hj3]
    | succ k ih =>
      intro a vr st L hCk hT1a hAL hle
      cases L with
      | nil => simp at hle
      | cons c cs =>
        let st1 := Function.update (Function.update (Function.update (Function.update st col (uList k))
          .kT1 (uList (a + 1))) .kAdj cs) .kAdjT (c :: st .kAdjT)
        have hstep : Reaches ⟨some (.getAdjCol col r), vr, st⟩
            ⟨some (.getAdjCol col r), { vr with bit := true, sym := c }, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hCk]
          simp [uList, List.replicate_succ, hT1a, hAL,
            Function.update_of_ne hcol.2.2.2.1.symm, Function.update_of_ne hcol.2.1.symm,
            Function.update_of_ne hcol.2.2.1.symm, st1]
        obtain ⟨vr', hvf, hvb, hr⟩ := ih (a + 1) { vr with bit := true, sym := c } st1 cs
          (by simp [st1, Function.update_of_ne hcol.2.2.1, Function.update_of_ne hcol.2.1,
            Function.update_of_ne hcol.2.2.2.1])
          (by simp [st1]) (by simp [st1]) (by simp at hle; omega)
        refine ⟨vr', hvf, hvb, ?_⟩
        have hseq :
            Function.update (Function.update (Function.update (Function.update st1 col [])
              .kT1 (uList (k + (a + 1)))) .kAdj (cs.drop k)) .kAdjT ((cs.take k).reverse ++ st1 .kAdjT) =
            Function.update (Function.update (Function.update (Function.update st col [])
              .kT1 (uList (k + 1 + a))) .kAdj ((c :: cs).drop (k + 1)))
              .kAdjT (((c :: cs).take (k + 1)).reverse ++ st .kAdjT) := by
          funext j; by_cases hj1 : j = .kAdjT
          · subst hj1; simp [st1, List.take_succ_cons, List.reverse_cons, List.append_assoc]
          · by_cases hj2 : j = .kAdj
            · subst hj2; simp [hj1]
            · by_cases hj3 : j = .kT1
              · subst hj3; simp [hj1, hj2, Nat.add_assoc, Nat.add_comm 1 a]
              · by_cases hj4 : j = col
                · subst hj4; simp [hj1, hj2, hj3]
                · simp [st1, hj1, hj2, hj3, hj4]
        rw [hseq] at hr
        exact reaches_mono (reaches_trans hstep hr) (by omega)
  have hrestCol : ∀ (k : ℕ) (vr : Reg) (st : K → List Γ'), st .kT1 = uList k →
      ∃ vr', vr'.flag = vr.flag ∧ vr'.bit = vr.bit ∧
        Reaches ⟨some (.getAdjRestCol col r), vr, st⟩
          ⟨some (.getAdjRestore r), vr',
            Function.update (Function.update st .kT1 []) col (uList k ++ st col)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro vr st hT1k; refine ⟨{ vr with sym := .comma }, rfl, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT1k]
      simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, List.nil_append,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stepAux_branch, stepAux_goto,
        update_self_list st .kT1 [] hT1k, update_self_list st col (st col) rfl]
      rfl
    | succ k ih =>
      intro vr st hT1k
      let st1 := Function.update (Function.update st .kT1 (uList k)) col (.blank :: st col)
      have hstep : Reaches ⟨some (.getAdjRestCol col r), vr, st⟩
          ⟨some (.getAdjRestCol col r), { vr with sym := .blank }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT1k]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          ↓reduceIte, beq_self_eq_true, stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne hcol.2.2.2.1, st1]
      obtain ⟨vr', hvf, hvb, hr⟩ := ih { vr with sym := .blank } st1
        (by simp [st1, Function.update_of_ne hcol.2.2.2.1.symm])
      refine ⟨vr', hvf, hvb, ?_⟩
      have hseq : Function.update (Function.update st1 .kT1 []) col (uList k ++ st1 col) =
          Function.update (Function.update st .kT1 []) col (uList (k + 1) ++ st col) := by
        funext j; by_cases hj1 : j = col
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = .kT1
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact reaches_mono (reaches_trans hstep hr) (by omega)
  -- Compose all 5 stages
  have hlen : (adjList adj).length = n * n := adjList_length adj
  have hle1 : u.val * n ≤ (adjList adj).length := by rw [hlen]; exact Nat.mul_le_mul_right n (le_of_lt u.isLt)
  obtain ⟨v1, hvf1, h1⟩ := hrowLoop u.val 0 v0 s (adjList adj) hR (by simpa [uList] using hT1) hN hT2 hAdj hle1
  let s1 := Function.update (Function.update (Function.update (Function.update s row [])
    .kT1 (uList (u.val + 0))) .kAdj ((adjList adj).drop (u.val * n)))
    .kAdjT (((adjList adj).take (u.val * n)).reverse ++ s .kAdjT)
  obtain ⟨v2, hvf2, h2⟩ := hrestRow u.val v1 s1 (by simp [s1])
  let s2 := Function.update (Function.update s1 .kT1 []) row (uList u.val ++ s1 row)
  have hle2 : v.val ≤ ((adjList adj).drop (u.val * n)).length := by
    simp only [List.length_drop, hlen]
    have : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
    have : u.val * n + n ≤ n * n := by linarith
    omega
  obtain ⟨v3, hvf3, hvb3, h3⟩ := hcolLoop v.val 0 v2 s2 ((adjList adj).drop (u.val * n))
    (by simp [s2, s1, Function.update_of_ne hrc.symm, Function.update_of_ne hcol.2.2.2.1,
      Function.update_of_ne hcol.2.2.1, Function.update_of_ne hcol.2.1, hC])
    (by simp [s2, Function.update_of_ne hrow.2.2.2.1.symm, uList])
    (by simp [s2, s1, Function.update_of_ne hrow.2.1.symm]) hle2
  let s3 := Function.update (Function.update (Function.update (Function.update s2 col [])
    .kT1 (uList (v.val + 0))) .kAdj (((adjList adj).drop (u.val * n)).drop v.val))
    .kAdjT ((((adjList adj).drop (u.val * n)).take v.val).reverse ++ s2 .kAdjT)
  obtain ⟨v4, hvf4, hvb4, h4⟩ := hrestCol v.val v3 s3 (by simp [s3])
  let s4 := Function.update (Function.update s3 .kT1 []) col (uList v.val ++ s3 col)
  have hs4_at : s4 .kAdjT = ((adjList adj).take (u.val * n + v.val)).reverse := by
    have h1' : s2 .kAdjT = ((adjList adj).take (u.val * n)).reverse := by
      simp [s2, s1, Function.update_of_ne hrow.2.2.1.symm, hAdjT]
    have h2' : s4 .kAdjT = (((adjList adj).drop (u.val * n)).take v.val).reverse ++ s2 .kAdjT := by
      simp [s4, s3, Function.update_of_ne hcol.2.2.1.symm]
    rw [h2', h1', ← List.reverse_append, ← List.take_add]
  have hno_comma : ∀ c ∈ ((adjList adj).take (u.val * n + v.val)).reverse, c ≠ Γ'.comma := by
    intro c hc
    rw [List.mem_reverse] at hc
    obtain ⟨b, rfl⟩ := adjList_mem_bit adj (List.mem_of_mem_take hc)
    simp
  obtain ⟨v5, hvf5, hvb5, h5⟩ := reaches_getAdjRestore r v4 s4
    ((adjList adj).take (u.val * n + v.val)).reverse hs4_at hno_comma
  have hs5_eq : Function.update (Function.update s4 .kAdjT []) .kAdj
      (((adjList adj).take (u.val * n + v.val)).reverse.reverse ++ s4 .kAdj) = s := by
    have hs4_adj : s4 .kAdj = (adjList adj).drop (u.val * n + v.val) := by
      simp [s4, s3, Function.update_of_ne hcol.2.1.symm, List.drop_drop]
    funext j; by_cases hj1 : j = .kAdj
    · subst hj1; simp [hs4_adj, List.take_append_drop, hAdj]
    · by_cases hj2 : j = .kAdjT
      · subst hj2; simp [hj1, hAdjT]
      · by_cases hj3 : j = col
        · subst hj3; simp [s4, s3, Function.update_of_ne hcol.2.2.2.1, hj1, hj2, hC]
        · by_cases hj4 : j = .kT1
          · subst hj4; simp [s4, hj1, hj2, hj3, hT1]
          · by_cases hj5 : j = row
            · subst hj5; simp [s4, s3, s2, s1, hj1, hj2, hj3, hj4, hR]
            · simp [s4, s3, s2, s1, hj1, hj2, hj3, hj4, hj5]
  rw [hs5_eq] at h5
  have hbit : v5.bit = adj u v := by
    rw [hvb5, hvb4, hvb3, List.drop_drop, adjList_drop_head]
    cases adj u v <;> rfl
  have htake_len : ((adjList adj).take (u.val * n + v.val)).reverse.length ≤ n * n := by
    simp only [List.length_reverse, List.length_take, hlen]; exact min_le_right _ _
  have hbound : (u.val * (2 * n + 3) + 1) + (u.val + 1) + (v.val + 1) + (v.val + 1) +
      (((adjList adj).take (u.val * n + v.val)).reverse.length + 1) ≤ 6 * (n + 1) ^ 2 + 10 := by
    have hu : u.val ≤ n := le_of_lt u.isLt
    have hv : v.val ≤ n := le_of_lt v.isLt
    nlinarith
  exact ⟨v5, hvf5.trans (hvf4.trans (hvf3.trans (hvf2.trans hvf1))), hbit,
    reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans h1 h2) h3) h4) h5) hbound⟩

private lemma reaches_getList {arr idx dst : K}
    (h1 : arr ≠ idx) (h2 : arr ≠ dst) (h3 : arr ≠ .kArrT) (h4 : arr ≠ .kT1)
    (h5 : idx ≠ dst) (h6 : idx ≠ .kArrT) (h7 : idx ≠ .kT1)
    (h8 : dst ≠ .kArrT) (h9 : dst ≠ .kT1) (r : Ret)
    (v0 : Reg) (s : K → List Γ') (L : List ℕ) (i : ℕ) (hi : i < L.length)
    (harr : s arr = encList L) (hidx : s idx = uList i)
    (hdst : s dst = []) (hat : s .kArrT = []) (ht1 : s .kT1 = []) :
    ∃ v', Reaches ⟨some (.getListIdx arr idx dst r), v0, s⟩
      ⟨some (.ret r), v', Function.update s dst (uList L[i])⟩
      (2 * (encList L).length + 2 * i + 6) := by
  have hrestore : ∀ (R : List Γ') (v : Reg) (st : K → List Γ'), st .kArrT = R →
      ∃ v', Reaches ⟨some (.getListRestore arr r), v, st⟩
        ⟨some (.ret r), v', Function.update (Function.update st .kArrT []) arr (R.reverse ++ st arr)⟩
        (R.length + 1) := by
    intro R
    induction R with
    | nil =>
      intro v st hR; refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hR]
      simp [update_self_list st .kArrT [] hR]
    | cons c cs ih =>
      intro v st hR
      let st1 := Function.update (Function.update st .kArrT cs) arr (c :: st arr)
      have hst : Reaches ⟨some (.getListRestore arr r), v, st⟩
          ⟨some (.getListRestore arr r), { v with bit := true, sym := c }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hR]
        simp only [List.head?_cons, List.tail_cons, stepAux_branch, cond_true, stepAux_push,
          stepAux_goto, Function.update_of_ne h3, st1]
      obtain ⟨v', hr⟩ := ih { v with bit := true, sym := c } st1 (by simp [st1, Function.update_of_ne h3.symm])
      have hseq : Function.update (Function.update st1 .kArrT []) arr (cs.reverse ++ st1 arr) =
          Function.update (Function.update st .kArrT []) arr ((c :: cs).reverse ++ st arr) := by
        funext j; by_cases hj1 : j = arr
        · subst hj1; simp [st1, List.reverse_cons, List.append_assoc]
        · by_cases hj2 : j = .kArrT
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by simp; omega)⟩
  have hread : ∀ (x : ℕ) (rest : List Γ') (v : Reg) (st : K → List Γ'),
      st arr = uList x ++ .comma :: rest →
      ∃ v', Reaches ⟨some (.getListRead arr dst r), v, st⟩
        ⟨some (.getListRestore arr r), v',
          Function.update (Function.update (Function.update st arr rest)
            .kArrT (.comma :: (uList x ++ st .kArrT))) dst (uList x ++ st dst)⟩
        (x + 1) := by
    intro x
    induction x with
    | zero =>
      intro rest v st hA
      refine ⟨{ v with sym := .comma }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hA]
      simp only [uList, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
        Option.getD_some, beq_self_eq_true, stepAux_push, stepAux_branch, cond_true, stepAux_goto,
        Function.update_of_ne h3.symm]
      congr 2; funext j; by_cases hj : j = dst
      · subst hj; simp [Function.update_of_ne h8, Function.update_of_ne h2.symm]
      · simp [Function.update_of_ne hj]
    | succ x ih =>
      intro rest v st hA
      let st1 := Function.update (Function.update (Function.update st arr (uList x ++ .comma :: rest))
        .kArrT (.blank :: st .kArrT)) dst (.blank :: st dst)
      have hst : Reaches ⟨some (.getListRead arr dst r), v, st⟩
          ⟨some (.getListRead arr dst r), { v with sym := .blank }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hA]
        simp only [uList, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
          Option.getD_some, stepAux_push, stepAux_branch, stepAux_goto,
          Function.update_of_ne h3.symm, Function.update_of_ne h8, Function.update_of_ne h2.symm, st1]
        rfl
      obtain ⟨v', hr⟩ := ih rest { v with sym := .blank } st1
        (by simp [st1, Function.update_of_ne h2, Function.update_of_ne h3])
      have hseq :
          Function.update (Function.update (Function.update st1 arr rest)
            .kArrT (.comma :: (uList x ++ st1 .kArrT))) dst (uList x ++ st1 dst) =
          Function.update (Function.update (Function.update st arr rest)
            .kArrT (.comma :: (uList (x + 1) ++ st .kArrT))) dst (uList (x + 1) ++ st dst) := by
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = .kArrT
          · subst hj2; simp [st1, hj1, uList_cons_append]
          · by_cases hj3 : j = arr
            · subst hj3; simp [hj1, hj2]
            · simp [st1, hj1, hj2, hj3]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  have hrestIdx : ∀ (m : ℕ) (v : Reg) (st : K → List Γ'), st .kT1 = uList m →
      ∃ v', Reaches ⟨some (.getListRestIdx arr idx dst r), v, st⟩
        ⟨some (.getListRead arr dst r), v',
          Function.update (Function.update st .kT1 []) idx (uList m ++ st idx)⟩
        (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v st h; refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
      simp [uList, update_self_list st .kT1 [] h]
    | succ m ih =>
      intro v st h
      let st1 := Function.update (Function.update st .kT1 (uList m)) idx (.blank :: st idx)
      have hst : Reaches ⟨some (.getListRestIdx arr idx dst r), v, st⟩
          ⟨some (.getListRestIdx arr idx dst r), { v with bit := true }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          stepAux_branch, cond_true, stepAux_push, stepAux_goto, Function.update_of_ne h7, st1]
      obtain ⟨v', hr⟩ := ih { v with bit := true } st1 (by simp [st1, Function.update_of_ne h7.symm])
      have hseq : Function.update (Function.update st1 .kT1 []) idx (uList m ++ st1 idx) =
          Function.update (Function.update st .kT1 []) idx (uList (m + 1) ++ st idx) := by
        funext j; by_cases hj1 : j = idx
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = .kT1
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  have hskip : ∀ (x : ℕ) (rest : List Γ') (v : Reg) (st : K → List Γ'),
      st arr = uList x ++ .comma :: rest →
      ∃ v', Reaches ⟨some (.getListSkip arr idx dst r), v, st⟩
        ⟨some (.getListIdx arr idx dst r), v',
          Function.update (Function.update st arr rest)
            .kArrT (.comma :: (uList x ++ st .kArrT))⟩
        (x + 1) := by
    intro x
    induction x with
    | zero =>
      intro rest v st hA; refine ⟨{ v with sym := .comma }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hA]
      simp only [uList, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
        Option.getD_some, beq_self_eq_true, stepAux_push, stepAux_branch, cond_true, stepAux_goto,
        Function.update_of_ne h3.symm]
    | succ x ih =>
      intro rest v st hA
      let st1 := Function.update (Function.update st arr (uList x ++ .comma :: rest)) .kArrT (.blank :: st .kArrT)
      have hst : Reaches ⟨some (.getListSkip arr idx dst r), v, st⟩
          ⟨some (.getListSkip arr idx dst r), { v with sym := .blank }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hA]
        simp only [uList, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
          Option.getD_some, stepAux_push, stepAux_branch, stepAux_goto,
          Function.update_of_ne h3.symm, st1]
        rfl
      obtain ⟨v', hr⟩ := ih rest { v with sym := .blank } st1 (by simp [st1, Function.update_of_ne h3])
      have hseq : Function.update (Function.update st1 arr rest) .kArrT (.comma :: (uList x ++ st1 .kArrT)) =
          Function.update (Function.update st arr rest) .kArrT (.comma :: (uList (x + 1) ++ st .kArrT)) := by
        funext j; by_cases hj1 : j = .kArrT
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = arr
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  have hloop : ∀ (k a : ℕ) (M : List ℕ) (v : Reg) (st : K → List Γ'),
      k ≤ M.length → st idx = uList k → st .kT1 = uList a → st arr = encList M →
      ∃ v', Reaches ⟨some (.getListIdx arr idx dst r), v, st⟩
        ⟨some (.getListRestIdx arr idx dst r), v',
          Function.update (Function.update (Function.update (Function.update st idx [])
            .kT1 (uList (k + a))) arr (encList (M.drop k)))
            .kArrT ((encList (M.take k)).reverse ++ st .kArrT)⟩
        ((encList (M.take k)).length + k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a M v st _ hI hT1 hA
      refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hI]
      simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
        stepAux_branch, cond_false, stepAux_goto, Nat.zero_add, List.drop_zero, List.take_zero,
        encList, List.flatMap_nil, List.reverse_nil, List.nil_append, update_self_list st idx [] hI]
      congr 2; funext j; by_cases hj1 : j = .kArrT
      · subst hj1; simp
      · by_cases hj2 : j = arr
        · subst hj2; simp [hA, encList, uList, hj1]
        · by_cases hj3 : j = .kT1
          · subst hj3; simp [hT1, uList, hj1, hj2]
          · by_cases hj4 : j = idx
            · subst hj4; simp [hj1, hj2, hj3, hI, uList]
            · simp [hj1, hj2, hj3]
    | succ k ih =>
      intro a M v st hle hI hT1 hA
      cases M with
      | nil => simp at hle
      | cons x xs =>
        let st1 := Function.update (Function.update st idx (uList k)) .kT1 (uList (a + 1))
        have hst : Reaches ⟨some (.getListIdx arr idx dst r), v, st⟩
            ⟨some (.getListSkip arr idx dst r), { v with bit := true }, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hI]
          simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
            stepAux_branch, cond_true, stepAux_push, stepAux_goto,
            Function.update_of_ne h7.symm, st1]
          rw [hT1]; rfl
        have hA1 : st1 arr = uList x ++ .comma :: encList xs := by
          simp [st1, Function.update_of_ne h4, Function.update_of_ne h1, hA, encList]
        obtain ⟨v1, hsk⟩ := hskip x (encList xs) { v with bit := true } st1 hA1
        let st2 := Function.update (Function.update st1 arr (encList xs)) .kArrT (.comma :: (uList x ++ st1 .kArrT))
        obtain ⟨v2, hrec⟩ := ih (a + 1) xs v1 st2 (by simp at hle; omega)
          (by simp [st2, st1, Function.update_of_ne h6, Function.update_of_ne h1.symm, Function.update_of_ne h7])
          (by simp [st2, st1, Function.update_of_ne h4.symm])
          (by simp [st2, Function.update_of_ne h3])
        have htake_rev : (encList (xs.take k)).reverse ++ (.comma :: (uList x ++ st .kArrT)) =
            (encList ((x :: xs).take (k + 1))).reverse ++ st .kArrT := by
          simp only [List.take_succ_cons, encList, List.flatMap_cons, List.reverse_append,
            List.reverse_cons, List.nil_append, uList_reverse, List.append_assoc,
            List.cons_append]
        have hseq :
            Function.update (Function.update (Function.update (Function.update st2 idx [])
              .kT1 (uList (k + (a + 1)))) arr (encList (xs.drop k)))
              .kArrT ((encList (xs.take k)).reverse ++ st2 .kArrT) =
            Function.update (Function.update (Function.update (Function.update st idx [])
              .kT1 (uList (k + 1 + a))) arr (encList ((x :: xs).drop (k + 1))))
              .kArrT ((encList ((x :: xs).take (k + 1))).reverse ++ st .kArrT) := by
          have hst2_at : st2 .kArrT = .comma :: (uList x ++ st .kArrT) := by
            simp [st2, st1, Function.update_of_ne h6.symm]
          funext j; by_cases hj1 : j = .kArrT
          · subst hj1; simp [hst2_at, htake_rev]
          · by_cases hj2 : j = arr
            · subst hj2; simp [hj1]
            · by_cases hj3 : j = .kT1
              · subst hj3; simp [hj1, hj2, Nat.add_assoc, Nat.add_comm 1 a]
              · by_cases hj4 : j = idx
                · subst hj4; simp [hj1, hj2, hj3]
                · simp [st2, st1, hj1, hj2, hj3, hj4]
        rw [hseq] at hrec
        have hlen_eq : (encList ((x :: xs).take (k + 1))).length = x + 1 + (encList (xs.take k)).length := by
          simp [encList, uList]; omega
        exact ⟨v2, reaches_mono (reaches_trans (reaches_trans hst hsk) hrec) (by omega)⟩
  -- Compose all 4 stages
  obtain ⟨v1, hL1⟩ := hloop i 0 L v0 s (le_of_lt hi) hidx (by simpa [uList] using ht1) harr
  let s1 := Function.update (Function.update (Function.update (Function.update s idx [])
    .kT1 (uList (i + 0))) arr (encList (L.drop i)))
    .kArrT ((encList (L.take i)).reverse ++ s .kArrT)
  obtain ⟨v2, hL2⟩ := hrestIdx i v1 s1 (by simp [s1, Function.update_of_ne h4.symm])
  let s2 := Function.update (Function.update s1 .kT1 []) idx (uList i ++ s1 idx)
  have hdrop_cons : L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hs2_arr : s2 arr = uList L[i] ++ .comma :: encList (L.drop (i + 1)) := by
    have : s2 arr = encList (L.drop i) := by
      simp [s2, s1, h1, h4, h3]
    rw [this, hdrop_cons]
    change (uList L[i] ++ [.comma]) ++ encList (L.drop (i + 1)) = _
    simp [List.append_assoc]
  obtain ⟨v3, hL3⟩ := hread L[i] (encList (L.drop (i + 1))) v2 s2 hs2_arr
  let s3 := Function.update (Function.update (Function.update s2 arr (encList (L.drop (i + 1))))
    .kArrT (.comma :: (uList L[i] ++ s2 .kArrT))) dst (uList L[i] ++ s2 dst)
  have hs3_at : s3 .kArrT = (encList (L.take (i + 1))).reverse := by
    have hs2_at : s2 .kArrT = (encList (L.take i)).reverse := by
      simp [s2, s1, Function.update_of_ne h6.symm, hat]
    have htake_succ : L.take (i + 1) = L.take i ++ [L[i]] := List.take_succ_eq_append_getElem hi
    have h3 : s3 .kArrT = .comma :: (uList L[i] ++ s2 .kArrT) := by
      simp only [s3, Function.update_of_ne h8.symm, Function.update_self]
    rw [h3, hs2_at, htake_succ, encList_append_singleton]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      uList_reverse, List.cons_append]
  obtain ⟨v4, hL4⟩ := hrestore (encList (L.take (i + 1))).reverse v3 s3 hs3_at
  have hs4_eq :
      Function.update (Function.update s3 .kArrT []) arr
        ((encList (L.take (i + 1))).reverse.reverse ++ s3 arr) =
      Function.update s dst (uList L[i]) := by
    have hs3_arr : s3 arr = encList (L.drop (i + 1)) := by
      simp [s3, Function.update_of_ne h2, Function.update_of_ne h3]
    have happ : encList (L.take (i + 1)) ++ encList (L.drop (i + 1)) = encList L := by
      simp only [encList, ← List.flatMap_append, List.take_append_drop]
    have hs2_dst : s2 dst = [] := by
      simp [s2, s1, Function.update_of_ne h5.symm, Function.update_of_ne h9,
        Function.update_of_ne h8, Function.update_of_ne h2.symm, hdst]
    funext j; by_cases hj1 : j = arr
    · subst hj1; simp [hs3_arr, happ, Function.update_of_ne h2, harr]
    · by_cases hj2 : j = .kArrT
      · subst hj2; simp [hj1, Function.update_of_ne h8.symm, hat]
      · by_cases hj3 : j = dst
        · subst hj3; simp [s3, hs2_dst, hj1, hj2]
        · by_cases hj4 : j = idx
          · subst hj4; simp [s3, s2, s1, Function.update_of_ne h7, hj1, hj2, hj3, hidx]
          · by_cases hj5 : j = .kT1
            · subst hj5; simp [s3, s2, hj1, hj2, hj3, hj4, ht1]
            · simp [s3, s2, s1, hj1, hj2, hj3, hj4, hj5]
  rw [hs4_eq] at hL4
  have htake_le : (encList (L.take (i + 1))).length ≤ (encList L).length := by
    have : encList L = encList (L.take (i + 1)) ++ encList (L.drop (i + 1)) := by
      simp only [encList, ← List.flatMap_append, List.take_append_drop]
    rw [this, List.length_append]; omega
  have htake_eq2 : (encList (L.take (i + 1))).length = (encList (L.take i)).length + L[i] + 1 := by
    rw [List.take_succ_eq_append_getElem hi, encList_append_singleton]
    simp [uList]; omega
  have hbound : ((encList (L.take i)).length + i + 1) + (i + 1) + (L[i] + 1) +
      ((encList (L.take (i + 1))).reverse.length + 1) ≤ 2 * (encList L).length + 2 * i + 6 := by
    simp only [List.length_reverse]
    omega
  exact ⟨v4, reaches_mono (reaches_trans (reaches_trans (reaches_trans hL1 hL2) hL3) hL4) hbound⟩

/-! #### Odometer Increment Specification & `reaches_incOdom` -/

private def odomNext (base : ℕ) : List ℕ → List ℕ × Bool
  | [] => ([], true)
  | d :: ds =>
    if d + 1 < base then ((d + 1) :: ds, false)
    else
      let res := odomNext base ds
      (0 :: res.1, res.2)

private def tupleList (base len idx : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin len => tupleOfNat base len idx j)

private lemma tupleList_zero {base len : ℕ} (_hb : 0 < base) :
    tupleList base len 0 = List.replicate len 0 := by
  apply List.ext_getElem
  · simp [tupleList]
  · intro i hi _
    simp [tupleList, tupleOfNat]

private lemma odomNext_tupleList {base len : ℕ} (hb : 0 < base) (idx : ℕ) (hidx : idx < base ^ len) :
    odomNext base (tupleList base len idx) =
      if idx + 1 < base ^ len then (tupleList base len (idx + 1), false)
      else (List.replicate len 0, true) := by
  induction len generalizing idx with
  | zero =>
    simp [tupleList, odomNext]
  | succ len ih =>
    have hcons : ∀ k, tupleList base (len + 1) k = (k % base) :: tupleList base len (k / base) := by
      intro k
      simp only [tupleList, List.ofFn_succ, tupleOfNat, Fin.val_zero, pow_zero, Nat.div_one,
        Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hcons idx]
    unfold odomNext
    have hmod_lt : idx % base < base := Nat.mod_lt _ hb
    have hdiv_lt : idx / base < base ^ len := by
      rw [Nat.div_lt_iff_lt_mul hb]
      simpa [pow_succ, mul_comm] using hidx
    by_cases hlt : idx % base + 1 < base
    · rw [if_pos hlt]
      have hidx1 : idx + 1 < base ^ (len + 1) := by
        have h1 := Nat.div_add_mod idx base
        have h2 : base * (idx / base) + base ≤ base * base ^ len := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left base hdiv_lt
        rw [pow_succ']
        omega
      rw [if_pos hidx1, hcons (idx + 1)]
      have hdiv_eq : (idx + 1) / base = idx / base := by
        have h1 := Nat.div_add_mod idx base
        have : idx + 1 = base * (idx / base) + (idx % base + 1) := by omega
        rw [this, Nat.mul_add_div hb, Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hmod_eq : (idx + 1) % base = idx % base + 1 := by
        have h1 := Nat.div_add_mod idx base
        have : idx + 1 = base * (idx / base) + (idx % base + 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv_eq, hmod_eq]
    · rw [if_neg hlt]
      have hmod_eq : idx % base + 1 = base := by omega
      have hdiv_succ : (idx + 1) / base = idx / base + 1 := by
        have h1 := Nat.div_add_mod idx base
        have : idx + 1 = base * (idx / base + 1) := by nlinarith
        rw [this, Nat.mul_div_cancel_left _ hb]
      have hmod_zero : (idx + 1) % base = 0 := by
        have h1 := Nat.div_add_mod idx base
        have : idx + 1 = base * (idx / base + 1) := by nlinarith
        rw [this, Nat.mul_mod_right]
      rw [ih (idx / base) hdiv_lt]
      by_cases hq : idx / base + 1 < base ^ len
      · have hidx1 : idx + 1 < base ^ (len + 1) := by
          have h1 := Nat.div_add_mod idx base
          have : idx + 1 = base * (idx / base + 1) := by nlinarith
          rw [this, pow_succ']
          exact Nat.mul_lt_mul_of_pos_left hq hb
        rw [if_pos hq, if_pos hidx1, hcons (idx + 1), hmod_zero, hdiv_succ]
      · have hidx1 : ¬ idx + 1 < base ^ (len + 1) := by
          have h1 := Nat.div_add_mod idx base
          have : idx + 1 = base * (idx / base + 1) := by nlinarith
          rw [this, pow_succ']
          have : base ^ len ≤ idx / base + 1 := by omega
          have := Nat.mul_le_mul_left base this
          omega
        rw [if_neg hq, if_neg hidx1]
        simp [List.replicate_succ]

private lemma reaches_incOdom {arr base : K}
    (h1 : arr ≠ base) (h2 : arr ≠ .kArrT) (h3 : arr ≠ .kT1) (h4 : arr ≠ .kT2)
    (h5 : base ≠ .kArrT) (h6 : base ≠ .kT1) (h7 : base ≠ .kT2) (r : Ret)
    (v0 : Reg) (s : K → List Γ') (L : List ℕ) (B : ℕ)
    (harr : s arr = encList L) (hbase : s base = uList B)
    (hat : s .kArrT = []) (ht1 : s .kT1 = []) (ht2 : s .kT2 = []) :
    ∃ v', v'.flag = (odomNext B L).2 ∧
      Reaches ⟨some (.incOdomLoop arr base r), v0, s⟩
        ⟨some (.ret r), v', Function.update s arr (encList (odomNext B L).1)⟩
        (3 * (encList L).length + 4 * L.length * (B + 2) + 2 * B + 10) := by
  have hrev : ∀ (R : List Γ') (v : Reg) (st : K → List Γ'), st .kArrT = R →
      ∃ v', v'.flag = v.flag ∧
        Reaches ⟨some (.incOdomRev arr r), v, st⟩
          ⟨some (.ret r), v', Function.update (Function.update st .kArrT []) arr (R.reverse ++ st arr)⟩
          (R.length + 1) := by
    intro R
    induction R with
    | nil =>
      intro v st hR; refine ⟨{ v with bit := false }, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hR]
      simp [update_self_list st .kArrT [] hR]
    | cons c cs ih =>
      intro v st hR
      let st1 := Function.update (Function.update st .kArrT cs) arr (c :: st arr)
      have hst : Reaches ⟨some (.incOdomRev arr r), v, st⟩
          ⟨some (.incOdomRev arr r), { v with bit := true, sym := c }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hR]
        simp only [List.head?_cons, List.tail_cons, stepAux_branch, cond_true, stepAux_push,
          stepAux_goto, Function.update_of_ne h2, st1]
      obtain ⟨v', hvf, hr⟩ := ih { v with bit := true, sym := c } st1 (by simp [st1, Function.update_of_ne h2.symm])
      refine ⟨v', hvf, ?_⟩
      have hseq : Function.update (Function.update st1 .kArrT []) arr (cs.reverse ++ st1 arr) =
          Function.update (Function.update st .kArrT []) arr ((c :: cs).reverse ++ st arr) := by
        funext j; by_cases hj1 : j = arr
        · subst hj1; simp [st1, List.reverse_cons, List.append_assoc]
        · by_cases hj2 : j = .kArrT
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact reaches_mono (reaches_trans hst hr) (by simp; omega)
  have hmov : ∀ (m : ℕ) (v : Reg) (st : K → List Γ'), st .kT2 = uList m →
      ∃ v', v'.flag = v.flag ∧
        Reaches ⟨some (.incOdomMov arr r), v, st⟩
          ⟨some (.incOdomRev arr r), v',
            Function.update (Function.update st .kT2 []) .kArrT (.comma :: (uList m ++ st .kArrT))⟩
          (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v st h; refine ⟨{ v with bit := false }, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
      simp [uList, update_self_list st .kT2 [] h]
    | succ m ih =>
      intro v st h
      let st1 := Function.update (Function.update st .kT2 (uList m)) .kArrT (.blank :: st .kArrT)
      have hst : Reaches ⟨some (.incOdomMov arr r), v, st⟩
          ⟨some (.incOdomMov arr r), { v with bit := true }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp [uList, List.replicate_succ, st1]
      obtain ⟨v', hvf, hr⟩ := ih { v with bit := true } st1 (by simp [st1])
      refine ⟨v', hvf, ?_⟩
      have hseq : Function.update (Function.update st1 .kT2 []) .kArrT (.comma :: (uList m ++ st1 .kArrT)) =
          Function.update (Function.update st .kT2 []) .kArrT (.comma :: (uList (m + 1) ++ st .kArrT)) := by
        funext j; by_cases hj1 : j = .kArrT
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = .kT2
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact reaches_mono (reaches_trans hst hr) (by omega)
  have hclr : ∀ (m : ℕ) (v : Reg) (st : K → List Γ'), st .kT2 = uList m →
      ∃ v', Reaches ⟨some (.incOdomClr arr base r), v, st⟩
        ⟨some (.incOdomLoop arr base r), v',
          Function.update (Function.update st .kT2 []) .kArrT (.comma :: st .kArrT)⟩
        (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v st h; refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
      simp [uList, update_self_list st .kT2 [] h]
    | succ m ih =>
      intro v st h
      have hst : Reaches ⟨some (.incOdomClr arr base r), v, st⟩
          ⟨some (.incOdomClr arr base r), { v with bit := true }, Function.update st .kT2 (uList m)⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp [uList, List.replicate_succ]
      obtain ⟨v', hr⟩ := ih { v with bit := true } (Function.update st .kT2 (uList m)) (by simp)
      have hseq : Function.update (Function.update (Function.update st .kT2 (uList m)) .kT2 [])
            .kArrT (.comma :: (Function.update st .kT2 (uList m)) .kArrT) =
          Function.update (Function.update st .kT2 []) .kArrT (.comma :: st .kArrT) := by
        funext j; by_cases hj1 : j = .kArrT
        · subst hj1; simp
        · by_cases hj2 : j = .kT2
          · subst hj2; simp [hj1]
          · simp [hj1, hj2]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  have hread : ∀ (d : ℕ) (rest : List Γ') (v : Reg) (st : K → List Γ'),
      st arr = uList d ++ .comma :: rest →
      ∃ v', Reaches ⟨some (.incOdomRead arr base r), v, st⟩
        ⟨some (.incOdomCmp1 arr base r), v',
          Function.update (Function.update st arr rest) .kT2 (uList (d + 1) ++ st .kT2)⟩
        (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro rest v st hA; refine ⟨{ v with sym := .comma }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hA]
      simp only [uList, List.replicate_zero, List.nil_append, List.head?_cons,
        List.tail_cons, Option.getD_some, beq_self_eq_true, stepAux_branch, cond_true, stepAux_push,
        stepAux_goto, Function.update_of_ne h4.symm]
      rfl
    | succ d ih =>
      intro rest v st hA
      let st1 := Function.update (Function.update st arr (uList d ++ .comma :: rest)) .kT2 (.blank :: st .kT2)
      have hst : Reaches ⟨some (.incOdomRead arr base r), v, st⟩
          ⟨some (.incOdomRead arr base r), { v with sym := .blank }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hA]
        simp only [uList, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
          Option.getD_some, stepAux_branch, stepAux_push, stepAux_goto, Function.update_of_ne h4.symm, st1]
        rfl
      obtain ⟨v', hr⟩ := ih rest { v with sym := .blank } st1 (by simp [st1, Function.update_of_ne h4])
      have hseq : Function.update (Function.update st1 arr rest) .kT2 (uList (d + 1) ++ st1 .kT2) =
          Function.update (Function.update st arr rest) .kT2 (uList (d + 2) ++ st .kT2) := by
        funext j; by_cases hj1 : j = .kT2
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = arr
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  have hcmp2 : ∀ (m : ℕ) (v : Reg) (st : K → List Γ'), st .kT1 = uList m →
      ∃ v', v'.flag = (if v.cmp == .lt then false else v.flag) ∧
        Reaches ⟨some (.incOdomCmp2 arr base r), v, st⟩
          ⟨some (if v.cmp == .lt then .incOdomMov arr r else .incOdomClr arr base r), v',
            Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList m ++ st .kT2))
              base (uList m ++ st base)⟩
          (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro v st h
      cases hc : (v.cmp == .lt)
      · refine ⟨{ v with bit := false }, by simp, ?_⟩
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, List.nil_append,
          Option.isSome_none, stepAux_branch, cond_false, hc, Bool.false_eq_true, ↓reduceIte, stepAux_goto,
          update_self_list st .kT1 [] h, update_self_list st .kT2 (st .kT2) rfl,
          update_self_list st base (st base) rfl]
      · refine ⟨{ v with bit := false, flag := false }, by simp, ?_⟩
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, List.nil_append,
          Option.isSome_none, stepAux_branch, cond_false, hc, ↓reduceIte, cond_true, stepAux_load, stepAux_goto,
          update_self_list st .kT1 [] h, update_self_list st .kT2 (st .kT2) rfl,
          update_self_list st base (st base) rfl]
    | succ m ih =>
      intro v st h
      let st1 := Function.update (Function.update (Function.update st .kT1 (uList m)) .kT2 (.blank :: st .kT2))
        base (.blank :: st base)
      have hst : Reaches ⟨some (.incOdomCmp2 arr base r), v, st⟩
          ⟨some (.incOdomCmp2 arr base r), { v with bit := true }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, h]
        simp [uList, List.replicate_succ, Function.update_of_ne h6, Function.update_of_ne h7, st1]
      obtain ⟨v', hvf, hr⟩ := ih { v with bit := true } st1
        (by simp [st1, Function.update_of_ne h6.symm])
      refine ⟨v', hvf, ?_⟩
      have hseq :
          Function.update (Function.update (Function.update st1 .kT1 []) .kT2 (uList m ++ st1 .kT2))
            base (uList m ++ st1 base) =
          Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList (m + 1) ++ st .kT2))
            base (uList (m + 1) ++ st base) := by
        funext j; by_cases hj1 : j = base
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = .kT2
          · subst hj2; simp [st1, hj1, uList_cons_append]
          · by_cases hj3 : j = .kT1
            · subst hj3; simp [hj1, hj2]
            · simp [st1, hj1, hj2, hj3]
      rw [hseq] at hr
      exact reaches_mono (reaches_trans hst hr) (by omega)
  have hcmp1 : ∀ (k₁ k₂ acc : ℕ) (v : Reg) (st : K → List Γ'),
      st .kT2 = uList k₁ → st base = uList k₂ → st .kT1 = uList acc →
      ∃ v', (k₁ < k₂ → v'.flag = false) ∧
        Reaches ⟨some (.incOdomCmp1 arr base r), v, st⟩
          ⟨some (if k₁ < k₂ then .incOdomMov arr r else .incOdomClr arr base r), v',
            Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList (acc + k₁)))
              base (uList (acc + k₂))⟩
          (2 * min k₁ k₂ + acc + 2) := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ acc v st ht2' hb' ht1'
      cases k₂ with
      | zero =>
        have hst : Reaches ⟨some (.incOdomCmp1 arr base r), v, st⟩
            ⟨some (.incOdomCmp2 arr base r), { v with bit := false, cmp := .eq }, st⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, ht2']
          simp [uList, update_self_list st .kT2 [] ht2', hb']
        obtain ⟨v', _, hr⟩ := hcmp2 acc { v with bit := false, cmp := .eq } st ht1'
        have hseq : Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList acc ++ st .kT2))
            base (uList acc ++ st base) =
            Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList (acc + 0)))
              base (uList (acc + 0)) := by simp [ht2', hb', uList]
        rw [hseq] at hr
        exact ⟨v', fun h => absurd h (by omega), reaches_mono (reaches_trans hst (by simpa using hr)) (by omega)⟩
      | succ k₂ =>
        have hst : Reaches ⟨some (.incOdomCmp1 arr base r), v, st⟩
            ⟨some (.incOdomCmp2 arr base r), { v with bit := false, cmp := .lt }, st⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, ht2']
          simp [uList, List.replicate_succ, update_self_list st .kT2 [] ht2', hb']
        obtain ⟨v', hvf, hr⟩ := hcmp2 acc { v with bit := false, cmp := .lt } st ht1'
        have hseq : Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList acc ++ st .kT2))
            base (uList acc ++ st base) =
            Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList (acc + 0)))
              base (uList (acc + (k₂ + 1))) := by simp [ht2', hb', uList]
        rw [hseq] at hr
        exact ⟨v', fun _ => by simpa using hvf, reaches_mono (reaches_trans hst (by simpa using hr)) (by omega)⟩
    | succ k₁ ih =>
      intro k₂ acc v st ht2' hb' ht1'
      cases k₂ with
      | zero =>
        have hst : Reaches ⟨some (.incOdomCmp1 arr base r), v, st⟩
            ⟨some (.incOdomCmp2 arr base r), { v with bit := false, cmp := .gt }, st⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, ht2']
          simp only [uList, List.replicate_succ, List.replicate_zero, List.head?_cons, List.tail_cons,
            Option.isSome_some, stepAux_branch, cond_true, stepAux_pop, Function.update_of_ne h7,
            hb', List.head?_nil, List.tail_nil, Option.isSome_none, cond_false, stepAux_push,
            stepAux_load, stepAux_goto]
          congr 2; funext k; by_cases hk1 : k = .kT2
          · subst hk1; simp [ht2', uList, List.replicate_succ, Function.update_of_ne h7.symm]
          · by_cases hk2 : k = base
            · subst hk2; simp [Function.update_of_ne hk1, hb', uList]
            · simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
        obtain ⟨v', _, hr⟩ := hcmp2 acc { v with bit := false, cmp := .gt } st ht1'
        have hseq : Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList acc ++ st .kT2))
            base (uList acc ++ st base) =
            Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList (acc + (k₁ + 1))))
              base (uList (acc + 0)) := by simp [ht2', hb', uList]
        rw [hseq] at hr
        exact ⟨v', fun h => absurd h (by omega), reaches_mono (reaches_trans hst (by simpa using hr)) (by omega)⟩
      | succ k₂ =>
        let st1 := Function.update (Function.update (Function.update st .kT2 (uList k₁)) base (uList k₂))
          .kT1 (uList (acc + 1))
        have hst : Reaches ⟨some (.incOdomCmp1 arr base r), v, st⟩
            ⟨some (.incOdomCmp1 arr base r), { v with bit := true }, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, ht2']
          simp [uList, List.replicate_succ, Function.update_of_ne h7, hb', Function.update_of_ne h6.symm, ht1', st1]
        obtain ⟨v', hvf, hr⟩ := ih k₂ (acc + 1) { v with bit := true } st1
          (by simp [st1, Function.update_of_ne h7.symm])
          (by simp [st1, Function.update_of_ne h6])
          (by simp [st1])
        have hseq :
            Function.update (Function.update (Function.update st1 .kT1 []) .kT2 (uList (acc + 1 + k₁)))
              base (uList (acc + 1 + k₂)) =
            Function.update (Function.update (Function.update st .kT1 []) .kT2 (uList (acc + (k₁ + 1))))
              base (uList (acc + (k₂ + 1))) := by
          funext k; by_cases hk1 : k = base
          · subst hk1; simp [Nat.add_assoc, Nat.add_comm 1 k₂]
          · by_cases hk2 : k = .kT2
            · subst hk2; simp [Function.update_of_ne hk1, Nat.add_assoc, Nat.add_comm 1 k₁]
            · by_cases hk3 : k = .kT1
              · subst hk3; simp [Function.update_of_ne hk1]
              · simp [st1, Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3]
        rw [hseq] at hr
        have hlt_eq : (k₁ < k₂) ↔ (k₁ + 1 < k₂ + 1) := by omega
        simp only [hlt_eq] at hr
        exact ⟨v', fun h => hvf (by omega), reaches_mono (reaches_trans hst hr) (by omega)⟩
  have henc0 : ∀ m : ℕ, encList (List.replicate m 0) = List.replicate m .comma := by
    intro m; induction m with
    | zero => simp [encList]
    | succ m ihm =>
      simp only [encList, List.replicate_succ, List.flatMap_cons, uList, List.replicate_zero,
        List.nil_append, List.singleton_append]
      exact congrArg (Γ'.comma :: ·) ihm
  -- Main induction on L with k accumulated zeros on kArrT
  have hmain : ∀ (M : List ℕ) (k : ℕ) (v : Reg) (st : K → List Γ'),
      st arr = encList M → st base = uList B →
      st .kArrT = List.replicate k .comma → st .kT1 = [] → st .kT2 = [] →
      ∃ v', v'.flag = (odomNext B M).2 ∧
        Reaches ⟨some (.incOdomLoop arr base r), v, st⟩
          ⟨some (.ret r), v',
            Function.update (Function.update st .kArrT []) arr
              (encList (List.replicate k 0 ++ (odomNext B M).1))⟩
          (3 * (encList M).length + 4 * M.length * (B + 2) + k + 2 * B + 10) := by
    intro M
    induction M with
    | nil =>
      intro k v st hA _ hAT _ _
      have hst : Reaches ⟨some (.incOdomLoop arr base r), v, st⟩
          ⟨some (.incOdomRev arr r), { v with bit := false, flag := true }, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_peek, hA]
        simp [encList]
      obtain ⟨v', hvf, hr⟩ := hrev (List.replicate k .comma) { v with bit := false, flag := true } st hAT
      have hrep0 : (List.replicate k .comma).reverse ++ st arr = encList (List.replicate k 0 ++ []) := by
        rw [List.append_nil, List.reverse_replicate, hA, henc0]
        simp [encList]
      rw [hrep0] at hr
      refine ⟨v', by simpa [odomNext] using hvf, reaches_mono (reaches_trans hst hr) (by simp; omega)⟩
    | cons d ds ih =>
      intro k v st hA hB' hAT hT1' hT2'
      have hA_cons : st arr = uList d ++ .comma :: encList ds := by
        simpa [encList] using hA
      have hne_nil : (st arr).head?.isSome = true := by
        rw [hA_cons]; cases d <;> simp [uList, List.replicate_succ]
      have hst : Reaches ⟨some (.incOdomLoop arr base r), v, st⟩
          ⟨some (.incOdomRead arr base r), { v with bit := true }, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_peek]
        simp [hne_nil]
      obtain ⟨v1, hrd⟩ := hread d (encList ds) { v with bit := true } st hA_cons
      let st1 := Function.update (Function.update st arr (encList ds)) .kT2 (uList (d + 1) ++ st .kT2)
      obtain ⟨v2, hvf2, hcm⟩ := hcmp1 (d + 1) B 0 v1 st1
        (by simp [st1, hT2'])
        (by simp [st1, Function.update_of_ne h7, Function.update_of_ne h1.symm, hB'])
        (by simp [st1, Function.update_of_ne h3.symm, hT1', uList])
      have hst1_eq : Function.update (Function.update (Function.update st1 .kT1 []) .kT2 (uList (0 + (d + 1))))
          base (uList (0 + B)) = st1 := by
        funext j; by_cases hj1 : j = base
        · subst hj1; simp [st1, Function.update_of_ne h7, Function.update_of_ne h1.symm, hB']
        · by_cases hj2 : j = .kT2
          · subst hj2; simp [st1, hj1, hT2']
          · by_cases hj3 : j = .kT1
            · subst hj3; simp [st1, hj1, hj2, Function.update_of_ne h3.symm, hT1']
            · simp [hj1, hj2, hj3]
      rw [hst1_eq] at hcm
      by_cases hlt : d + 1 < B
      · rw [if_pos hlt] at hcm
        obtain ⟨v3, hvf3, hmv⟩ := hmov (d + 1) v2 st1 (by simp [st1, hT2'])
        let st2 := Function.update (Function.update st1 .kT2 []) .kArrT (.comma :: (uList (d + 1) ++ st1 .kArrT))
        have hst2_at : st2 .kArrT = .comma :: (uList (d + 1) ++ List.replicate k .comma) := by
          simp [st2, st1, Function.update_of_ne h2.symm, hAT]
        obtain ⟨v4, hvf4, hrv⟩ := hrev (.comma :: (uList (d + 1) ++ List.replicate k .comma)) v3 st2 hst2_at
        have hrev_eq : (.comma :: (uList (d + 1) ++ List.replicate k .comma)).reverse ++ st2 arr =
            encList (List.replicate k 0 ++ (d + 1) :: ds) := by
          have hst2_arr : st2 arr = encList ds := by
            simp [st2, st1, Function.update_of_ne h2, Function.update_of_ne h4]
          rw [hst2_arr]
          simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate, uList_reverse,
            List.append_assoc, List.cons_append, List.nil_append]
          rw [← henc0]
          simp [encList]
        have hseq : Function.update (Function.update st2 .kArrT []) arr
              ((.comma :: (uList (d + 1) ++ List.replicate k .comma)).reverse ++ st2 arr) =
            Function.update (Function.update st .kArrT []) arr
              (encList (List.replicate k 0 ++ (odomNext B (d :: ds)).1)) := by
          simp only [odomNext, if_pos hlt, hrev_eq]
          funext j; by_cases hj1 : j = arr
          · subst hj1; simp
          · by_cases hj2 : j = .kArrT
            · subst hj2; simp [hj1]
            · by_cases hj3 : j = .kT2
              · subst hj3; simp [st2, hj1, hj2, hT2']
              · simp [st2, st1, hj1, hj2, hj3]
        rw [hseq] at hrv
        have hflag : v4.flag = (odomNext B (d :: ds)).2 := by
          simp only [odomNext, if_pos hlt]
          exact hvf4.trans (hvf3.trans (hvf2 hlt))
        have hlen_c : (encList (d :: ds)).length = d + 1 + (encList ds).length := by
          simp [encList, uList]; omega
        have hlen_rv : (.comma :: (uList (d + 1) ++ List.replicate k .comma)).length = d + 1 + k + 1 := by
          simp [uList]
        have hmin_le : min (d + 1) B ≤ B := min_le_right _ _
        have hbound : 1 + (d + 1) + (2 * min (d + 1) B + 0 + 2) + (d + 1 + 1) +
            ((.comma :: (uList (d + 1) ++ List.replicate k .comma)).length + 1) ≤
            3 * (encList (d :: ds)).length + 4 * (d :: ds).length * (B + 2) + k + 2 * B + 10 := by
          rw [hlen_rv]; simp only [List.length_cons]
          nlinarith
        exact ⟨v4, hflag, reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst hrd) hcm) hmv) hrv) hbound⟩
      · rw [if_neg hlt] at hcm
        obtain ⟨v3, hcl⟩ := hclr (d + 1) v2 st1 (by simp [st1, hT2'])
        let st2 := Function.update (Function.update st1 .kT2 []) .kArrT (.comma :: st1 .kArrT)
        obtain ⟨v4, hvf4, hrec⟩ := ih (k + 1) v3 st2
          (by simp [st2, st1, Function.update_of_ne h2, Function.update_of_ne h4])
          (by simp [st2, st1, Function.update_of_ne h5, Function.update_of_ne h7, Function.update_of_ne h1.symm, hB'])
          (by simp [st2, st1, Function.update_of_ne h2.symm, hAT, List.replicate_succ])
          (by simp [st2, st1, Function.update_of_ne h3.symm, hT1'])
          (by simp [st2])
        have hlist_eq : List.replicate (k + 1) 0 ++ (odomNext B ds).1 =
            List.replicate k 0 ++ (odomNext B (d :: ds)).1 := by
          simp only [odomNext, if_neg hlt, List.replicate_succ', List.append_assoc, List.singleton_append]
        have hseq :
            Function.update (Function.update st2 .kArrT []) arr (encList (List.replicate (k + 1) 0 ++ (odomNext B ds).1)) =
            Function.update (Function.update st .kArrT []) arr (encList (List.replicate k 0 ++ (odomNext B (d :: ds)).1)) := by
          rw [hlist_eq]
          funext j; by_cases hj1 : j = arr
          · subst hj1; simp
          · by_cases hj2 : j = .kArrT
            · subst hj2; simp [hj1]
            · by_cases hj3 : j = .kT2
              · subst hj3; simp [st2, hj1, hj2, hT2']
              · simp [st2, st1, hj1, hj2, hj3]
        rw [hseq] at hrec
        have hflag : v4.flag = (odomNext B (d :: ds)).2 := by
          simp only [odomNext, if_neg hlt]; exact hvf4
        have hlen_c : (encList (d :: ds)).length = d + 1 + (encList ds).length := by
          simp [encList, uList]; omega
        have hmin_le : min (d + 1) B ≤ B := min_le_right _ _
        have hbound : 1 + (d + 1) + (2 * min (d + 1) B + 0 + 2) + (d + 1 + 1) +
            (3 * (encList ds).length + 4 * ds.length * (B + 2) + (k + 1) + 2 * B + 10) ≤
            3 * (encList (d :: ds)).length + 4 * (d :: ds).length * (B + 2) + k + 2 * B + 10 := by
          simp only [List.length_cons]; nlinarith
        exact ⟨v4, hflag, reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst hrd) hcm) hcl) hrec) hbound⟩
  obtain ⟨v', hvf, hr⟩ := hmain L 0 v0 s harr hbase (by simpa using hat) ht1 ht2
  have hseq : Function.update (Function.update s .kArrT []) arr (encList (List.replicate 0 0 ++ (odomNext B L).1)) =
      Function.update s arr (encList (odomNext B L).1) := by
    funext j; by_cases hj1 : j = arr
    · subst hj1; simp
    · by_cases hj2 : j = .kArrT
      · subst hj2; simp [hj1, hat]
      · simp [hj1, hj2]
  rw [hseq] at hr
  exact ⟨v', hvf, reaches_mono hr (by omega)⟩

/-! ### Section 4: Binary Encoding Helpers, `p1ReadNat`, and Phase 4 (Output Encoding) -/

private def evalBits : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => evalBits bs (2 * acc + if b then 1 else 0)

private lemma evalBits_append (bs cs : List Bool) (acc : ℕ) :
    evalBits (bs ++ cs) acc = evalBits cs (evalBits bs acc) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih (2 * acc + if b then 1 else 0)

private lemma evalBits_posNum (p : PosNum) :
    evalBits (encodePosNum p).reverse 0 = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, List.reverse_cons, evalBits_append, ih, evalBits,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    change 2 * (p : ℕ) = (p : ℕ) + (p : ℕ); omega
  | bit1 p ih =>
    simp only [encodePosNum, List.reverse_cons, evalBits_append, ih, evalBits, ↓reduceIte]
    change 2 * (p : ℕ) + 1 = (p : ℕ) + (p : ℕ) + 1; omega

private lemma evalBits_encodeNat (n : ℕ) :
    evalBits (encodeNat n).reverse 0 = n := by
  unfold encodeNat
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by have := congrArg (fun x : Num => (x : ℕ)) h; simpa using this
    subst hn; rfl
  | pos p =>
    have hn : (p : ℕ) = n := by have := congrArg (fun x : Num => (x : ℕ)) h; simpa using this.symm
    rw [encodeNum, evalBits_posNum, hn]

private lemma posNum_toNat_inj : ∀ a b : PosNum, (a : ℕ) = (b : ℕ) → a = b
  | .one, .one, _ => rfl
  | .one, .bit0 q, h => by
    have : (PosNum.bit0 q : ℕ) = (q : ℕ) + (q : ℕ) := rfl
    have : 0 < (q : ℕ) := PosNum.cast_pos q; change 1 = _ at h; omega
  | .one, .bit1 q, h => by
    have : (PosNum.bit1 q : ℕ) = (q : ℕ) + (q : ℕ) + 1 := rfl
    have : 0 < (q : ℕ) := PosNum.cast_pos q; change 1 = _ at h; omega
  | .bit0 p, .one, h => by
    have : (PosNum.bit0 p : ℕ) = (p : ℕ) + (p : ℕ) := rfl
    have : 0 < (p : ℕ) := PosNum.cast_pos p; change _ = 1 at h; omega
  | .bit1 p, .one, h => by
    have : (PosNum.bit1 p : ℕ) = (p : ℕ) + (p : ℕ) + 1 := rfl
    have : 0 < (p : ℕ) := PosNum.cast_pos p; change _ = 1 at h; omega
  | .bit0 p, .bit0 q, h => by
    have hp : (PosNum.bit0 p : ℕ) = (p : ℕ) + (p : ℕ) := rfl
    have hq : (PosNum.bit0 q : ℕ) = (q : ℕ) + (q : ℕ) := rfl
    exact congrArg PosNum.bit0 (posNum_toNat_inj p q (by omega))
  | .bit0 p, .bit1 q, h => by
    have hp : (PosNum.bit0 p : ℕ) = (p : ℕ) + (p : ℕ) := rfl
    have hq : (PosNum.bit1 q : ℕ) = (q : ℕ) + (q : ℕ) + 1 := rfl; omega
  | .bit1 p, .bit0 q, h => by
    have hp : (PosNum.bit1 p : ℕ) = (p : ℕ) + (p : ℕ) + 1 := rfl
    have hq : (PosNum.bit0 q : ℕ) = (q : ℕ) + (q : ℕ) := rfl; omega
  | .bit1 p, .bit1 q, h => by
    have hp : (PosNum.bit1 p : ℕ) = (p : ℕ) + (p : ℕ) + 1 := rfl
    have hq : (PosNum.bit1 q : ℕ) = (q : ℕ) + (q : ℕ) + 1 := rfl
    exact congrArg PosNum.bit1 (posNum_toNat_inj p q (by omega))

private lemma num_toNat_inj : ∀ a b : Num, (a : ℕ) = (b : ℕ) → a = b
  | .zero, .zero, _ => rfl
  | .zero, .pos q, h => by have : 0 < (q : ℕ) := PosNum.cast_pos q; change 0 = (q : ℕ) at h; omega
  | .pos p, .zero, h => by have : 0 < (p : ℕ) := PosNum.cast_pos p; change (p : ℕ) = 0 at h; omega
  | .pos p, .pos q, h => congrArg Num.pos (posNum_toNat_inj p q h)

private lemma natCast_posNum (q : PosNum) : ((q : ℕ) : Num) = Num.pos q :=
  num_toNat_inj _ _ (by simp)

private lemma encodeNat_pos_eq (m : ℕ) (hm : 0 < m) :
    encodeNat m = decide (m % 2 = 1) :: encodeNat (m / 2) := by
  unfold encodeNat
  cases h : (m : Num) with
  | zero =>
    have hm0 : m = 0 := by have := congrArg (fun x : Num => (x : ℕ)) h; simpa using this
    omega
  | pos p =>
    have hmp : (p : ℕ) = m := by have := congrArg (fun x : Num => (x : ℕ)) h; simpa using this.symm
    cases p with
    | one =>
      have hm1 : m = 1 := by simpa using hmp.symm
      subst hm1; rfl
    | bit0 q =>
      have hq_nat : (PosNum.bit0 q : ℕ) = (q : ℕ) + (q : ℕ) := rfl
      have hm2 : m = 2 * (q : ℕ) := by omega
      have hdiv : ((m / 2 : ℕ) : Num) = Num.pos q := by
        have hq : m / 2 = (q : ℕ) := by omega
        rw [hq]; exact natCast_posNum q
      rw [hdiv]; simp [encodeNum, encodePosNum, hm2]
    | bit1 q =>
      have hq_nat : (PosNum.bit1 q : ℕ) = (q : ℕ) + (q : ℕ) + 1 := rfl
      have hm2 : m = 2 * (q : ℕ) + 1 := by omega
      have hdiv : ((m / 2 : ℕ) : Num) = Num.pos q := by
        have hq : m / 2 = (q : ℕ) := by omega
        rw [hq]; exact natCast_posNum q
      rw [hdiv]; simp [encodeNum, encodePosNum, hm2]

private lemma encodeNat_length_le (n : ℕ) : (encodeNat n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [encodeNat, encodeNum]
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      rw [encodeNat_pos_eq n hpos, List.length_cons]
      have hlt : n / 2 < n := Nat.div_lt_self hpos (by decide)
      have hle := ih (n / 2) hlt
      omega

private lemma encodeNatural_length_le (n : ℕ) : (encodeNatural n).length ≤ n + 1 := by
  unfold encodeNatural
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  have h := encodeNat_length_le n
  omega

private lemma reaches_p1ReadNat {dst : K}
    (h1 : dst ≠ .kIn) (h2 : dst ≠ .kBin) (h3 : dst ≠ .kT1) (r : Ret)
    (m : ℕ) (rest : List Γ') (v0 : Reg) (s : K → List Γ')
    (hIn : s .kIn = encodeNatural m ++ rest) (hBin : s .kBin = [])
    (hDst : s dst = []) (hT1 : s .kT1 = []) :
    ∃ v', Reaches ⟨some (.p1ReadNat dst r), v0, s⟩
      ⟨some (.ret r), v', Function.update (Function.update s .kIn rest) dst (uList m)⟩
      (8 * (m + 1) ^ 2 + 8) := by
  have hread : ∀ (bs : List Bool) (v : Reg) (st : K → List Γ'),
      st .kIn = bs.map Γ'.bit ++ .comma :: rest →
      ∃ v', Reaches ⟨some (.p1ReadNat dst r), v, st⟩
        ⟨some (.p1DecNat dst r), v',
          Function.update (Function.update st .kIn rest) .kBin
            ((bs.map Γ'.bit).reverse ++ st .kBin)⟩
        (bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
      intro v st hI; refine ⟨{ v with sym := .comma }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hI]
      simp [update_self_list (Function.update st .kIn rest) .kBin (st .kBin) (by simp)]
    | cons b bs ih =>
      intro v st hI
      let st1 := Function.update (Function.update st .kIn (bs.map Γ'.bit ++ .comma :: rest))
        .kBin (.bit b :: st .kBin)
      have hst : Reaches ⟨some (.p1ReadNat dst r), v, st⟩
          ⟨some (.p1ReadNat dst r), { v with sym := .bit b }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hI]
        have hne : (Γ'.bit b == Γ'.comma) = false := by cases b <;> rfl
        simp only [List.map_cons, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
          stepAux_branch, hne, cond_false, stepAux_push, stepAux_goto, st1]
        rfl
      obtain ⟨v', hr⟩ := ih { v with sym := .bit b } st1 (by simp [st1])
      have hseq : Function.update (Function.update st1 .kIn rest) .kBin ((bs.map Γ'.bit).reverse ++ st1 .kBin) =
          Function.update (Function.update st .kIn rest) .kBin (((b :: bs).map Γ'.bit).reverse ++ st .kBin) := by
        funext j; by_cases hj1 : j = .kBin
        · subst hj1; simp [st1, List.reverse_cons, List.append_assoc]
        · by_cases hj2 : j = .kIn
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by simp; omega)⟩
  have hdbl1 : ∀ (k a : ℕ) (v : Reg) (st : K → List Γ'),
      st dst = uList k → st .kT1 = uList a →
      ∃ v', v'.bit = v.bit ∧
        Reaches ⟨some (.p1Dbl1 dst r), v, st⟩
          ⟨some (.p1Dbl2 dst r), v',
            Function.update (Function.update st dst []) .kT1 (uList (2 * k + a))⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a v st hD hT; refine ⟨{ v with sym := .comma }, rfl, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hD]
      simp only [uList, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, stepAux_branch, stepAux_goto, Nat.mul_zero, Nat.zero_add]
      rw [update_self_list st dst [] hD, update_self_list st .kT1 (List.replicate a .blank) (by simpa [uList] using hT)]
      rfl
    | succ k ih =>
      intro a v st hD hT
      let st1 := Function.update (Function.update st dst (uList k)) .kT1 (uList (a + 2))
      have hst : Reaches ⟨some (.p1Dbl1 dst r), v, st⟩
          ⟨some (.p1Dbl1 dst r), { v with sym := .blank }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hD]
        simp [uList, List.replicate_succ, Function.update_of_ne h3.symm, hT, st1]
      obtain ⟨v', hvb, hr⟩ := ih (a + 2) { v with sym := .blank } st1
        (by simp [st1, Function.update_of_ne h3]) (by simp [st1])
      refine ⟨v', hvb, ?_⟩
      have hseq : Function.update (Function.update st1 dst []) .kT1 (uList (2 * k + (a + 2))) =
          Function.update (Function.update st dst []) .kT1 (uList (2 * (k + 1) + a)) := by
        have hadd : 2 * k + (a + 2) = 2 * (k + 1) + a := by omega
        rw [hadd]; funext j; by_cases hj1 : j = .kT1
        · subst hj1; simp
        · by_cases hj2 : j = dst
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact reaches_mono (reaches_trans hst hr) (by omega)
  have hdbl2 : ∀ (k : ℕ) (v : Reg) (st : K → List Γ'), st .kT1 = uList k →
      ∃ v', Reaches ⟨some (.p1Dbl2 dst r), v, st⟩
        ⟨some (.p1DecNat dst r), v',
          Function.update (Function.update st .kT1 []) dst
            (uList (k + if v.bit then 1 else 0) ++ st dst)⟩
        (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro v st hT
      cases hb : v.bit
      · refine ⟨{ v with sym := .comma }, ?_⟩
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, uList, List.replicate_zero,
          List.head?_nil, List.tail_nil, Option.isSome_none, stepAux_branch, cond_false,
          stepAux_goto, List.nil_append]
        rw [update_self_list st .kT1 [] hT, update_self_list st dst (st dst) rfl]; rfl
      · refine ⟨{ v with sym := .comma }, ?_⟩
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT]
        simp only [hb, ↓reduceIte, Nat.zero_add, uList, List.replicate_zero, List.replicate_one,
          List.head?_nil, List.tail_nil, Option.isSome_none, Bool.false_eq_true, stepAux_branch,
          cond_true, stepAux_push, stepAux_goto, List.singleton_append]
        rw [update_self_list st .kT1 [] hT]; rfl
    | succ k ih =>
      intro v st hT
      let st1 := Function.update (Function.update st .kT1 (uList k)) dst (.blank :: st dst)
      have hst : Reaches ⟨some (.p1Dbl2 dst r), v, st⟩
          ⟨some (.p1Dbl2 dst r), { v with sym := .blank }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT]
        simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
          ↓reduceIte, beq_self_eq_true, stepAux_branch, cond_true, stepAux_push, stepAux_goto,
          Function.update_of_ne h3, st1]
      obtain ⟨v', hr⟩ := ih { v with sym := .blank } st1 (by simp [st1, Function.update_of_ne h3.symm])
      have hseq : Function.update (Function.update st1 .kT1 []) dst (uList (k + if v.bit then 1 else 0) ++ st1 dst) =
          Function.update (Function.update st .kT1 []) dst (uList (k + 1 + if v.bit then 1 else 0) ++ st dst) := by
        have hadd : k + 1 + (if v.bit then 1 else 0) = (k + if v.bit then 1 else 0) + 1 := by omega
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [st1, uList_cons_append, hadd]
        · by_cases hj2 : j = .kT1
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  have hdec : ∀ (bs : List Bool) (acc : ℕ) (v : Reg) (st : K → List Γ'),
      st .kBin = bs.map Γ'.bit → st dst = uList acc → st .kT1 = [] →
      ∃ v', Reaches ⟨some (.p1DecNat dst r), v, st⟩
        ⟨some (.ret r), v',
          Function.update (Function.update st .kBin []) dst (uList (evalBits bs acc))⟩
        (bs.length * (3 * (evalBits bs acc + 1) + 4) + 1) := by
    intro bs
    induction bs with
    | nil =>
      intro acc v st hB hD _
      refine ⟨{ v with sym := .comma }, ?_⟩
      simpa using reaches_step (by
        rw [step_some, denseProg, stepAux_pop, hB]
        simp [evalBits, update_self_list st .kBin [] hB, update_self_list st dst (uList acc) hD])
    | cons b bs ih =>
      intro acc v st hB hD hT
      let st1 := Function.update st .kBin (bs.map Γ'.bit)
      have hst : Reaches ⟨some (.p1DecNat dst r), v, st⟩
          ⟨some (.p1Dbl1 dst r), { v with sym := .bit b, bit := b }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hB]
        have hne : (Γ'.bit b == Γ'.comma) = false := by cases b <;> rfl
        have hbt : (Γ'.bit b == Γ'.bit true) = b := by cases b <;> rfl
        simp only [List.map_cons, List.head?_cons, List.tail_cons, hbt, stepAux_branch, hne,
          cond_false, stepAux_goto, st1]
      obtain ⟨v1, hvb1, hd1⟩ := hdbl1 acc 0 { v with sym := .bit b, bit := b } st1
        (by simp [st1, Function.update_of_ne h2, hD]) (by simp [st1, hT, uList])
      let st2 := Function.update (Function.update st1 dst []) .kT1 (uList (2 * acc + 0))
      obtain ⟨v2, hd2⟩ := hdbl2 (2 * acc) v1 st2 (by simp [st2])
      let st3 := Function.update (Function.update st2 .kT1 []) dst
        (uList (2 * acc + if v1.bit then 1 else 0) ++ st2 dst)
      have hacc1 : 2 * acc + (if v1.bit then 1 else 0) = 2 * acc + (if b then 1 else 0) := by
        rw [hvb1]
      obtain ⟨v3, hrec⟩ := ih (2 * acc + if b then 1 else 0) v2 st3
        (by simp [st3, st2, st1, Function.update_of_ne h2.symm])
        (by simp [st3, st2, Function.update_of_ne h3, hacc1])
        (by simp [st3, Function.update_of_ne h3.symm])
      have hseq : Function.update (Function.update st3 .kBin []) dst (uList (evalBits bs (2 * acc + if b then 1 else 0))) =
          Function.update (Function.update st .kBin []) dst (uList (evalBits (b :: bs) acc)) := by
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [evalBits]
        · by_cases hj2 : j = .kBin
          · subst hj2; simp [hj1]
          · by_cases hj3 : j = .kT1
            · subst hj3; simp [st3, hj1, hj2, hT]
            · simp [st3, st2, st1, hj1, hj2, hj3]
      rw [hseq] at hrec
      have hmon : acc ≤ evalBits bs (2 * acc + if b then 1 else 0) := by
        have hgen : ∀ (cs : List Bool) (a : ℕ), a ≤ evalBits cs a := by
          intro cs; induction cs with
          | nil => intro a; exact le_rfl
          | cons c cs ihc => intro a; exact le_trans (by omega) (ihc _)
        exact le_trans (by omega) (hgen bs _)
      have hbound : 1 + (acc + 1) + (2 * acc + 1) +
          (bs.length * (3 * (evalBits bs (2 * acc + if b then 1 else 0) + 1) + 4) + 1) ≤
          (b :: bs).length * (3 * (evalBits (b :: bs) acc + 1) + 4) + 1 := by
        simp only [List.length_cons, evalBits]
        nlinarith
      exact ⟨v3, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst hd1) hd2) hrec) hbound⟩
  -- Compose hread + hdec
  have hIn' : s .kIn = (encodeNat m).map Γ'.bit ++ .comma :: rest := by
    simpa [encodeNatural, List.append_assoc] using hIn
  obtain ⟨v1, hr1⟩ := hread (encodeNat m) v0 s hIn'
  let s1 := Function.update (Function.update s .kIn rest) .kBin (((encodeNat m).map Γ'.bit).reverse ++ s .kBin)
  have hs1_bin : s1 .kBin = (encodeNat m).reverse.map Γ'.bit := by
    simp [s1, hBin, List.map_reverse]
  obtain ⟨v2, hr2⟩ := hdec (encodeNat m).reverse 0 v1 s1 hs1_bin
    (by simp [s1, Function.update_of_ne h2, Function.update_of_ne h1, hDst, uList])
    (by simp [s1, hT1])
  have hseq : Function.update (Function.update s1 .kBin []) dst (uList (evalBits (encodeNat m).reverse 0)) =
      Function.update (Function.update s .kIn rest) dst (uList m) := by
    rw [evalBits_encodeNat]
    funext j; by_cases hj1 : j = dst
    · subst hj1; simp
    · by_cases hj2 : j = .kIn
      · subst hj2; simp [s1, hj1]
      · by_cases hj3 : j = .kBin
        · subst hj3; simp [hj1, hj2, hBin]
        · simp [s1, hj1, hj2, hj3]
  rw [hseq] at hr2
  have hlen : (encodeNat m).length ≤ m := encodeNat_length_le m
  have hbound : ((encodeNat m).length + 1) +
      ((encodeNat m).reverse.length * (3 * (evalBits (encodeNat m).reverse 0 + 1) + 4) + 1) ≤
      8 * (m + 1) ^ 2 + 8 := by
    rw [List.length_reverse, evalBits_encodeNat]
    nlinarith
  exact ⟨v2, reaches_mono (reaches_trans hr1 hr2) hbound⟩

/-! #### Phase 4: Output Encoding & Clean Halt -/

private lemma reaches_p4Halve (x : ℕ) (v : Reg) (s : K → List Γ')
    (hT1 : s .kT1 = uList x) (hT2 : s .kT2 = []) :
    ∃ v', Reaches ⟨some .p4Halve, v, s⟩
      ⟨some .p4EncLoop, v',
        Function.update (Function.update s .kT1 (uList (x / 2))) .kOutRev
          (Γ'.bit (decide (x % 2 = 1)) :: s .kOutRev)⟩
      (2 * x + 4) := by
  have hloop : ∀ (k a : ℕ) (v : Reg) (st : K → List Γ'),
      st .kT1 = uList k → st .kT2 = uList a →
      ∃ v', Reaches ⟨some .p4Halve, v, st⟩
        ⟨some .p4EncLoop, v',
          Function.update (Function.update (Function.update st .kT2 []) .kT1 (uList (k / 2 + a)))
            .kOutRev (Γ'.bit (decide (k % 2 = 1)) :: st .kOutRev)⟩
        (k + a + 3) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a v st hT1' hT2'
      match k with
      | 0 =>
        let st1 := Function.update st .kOutRev (.bit false :: st .kOutRev)
        have hst : Reaches ⟨some .p4Halve, v, st⟩
            ⟨some (.revMove .kT2 .kT1 .p4HalveRev), { v with bit := false }, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT1']
          simp [uList, update_self_list st .kT1 [] hT1', st1]
        obtain ⟨v1, hmv⟩ := reaches_revMove (by decide : K.kT2 ≠ K.kT1) .p4HalveRev { v with bit := false } st1
        let st2 := Function.update (Function.update st1 .kT2 []) .kT1 ((st1 .kT2).reverse ++ st1 .kT1)
        have hseq : st2 = Function.update (Function.update (Function.update st .kT2 []) .kT1 (uList (0 / 2 + a)))
            .kOutRev (Γ'.bit (decide (0 % 2 = 1)) :: st .kOutRev) := by
          have hs1_t2 : st1 .kT2 = uList a := by simp [st1, hT2']
          have hs1_t1 : st1 .kT1 = [] := by simp [st1, hT1', uList]
          funext j; by_cases hj1 : j = .kOutRev
          · subst hj1; simp [st2, st1]
          · by_cases hj2 : j = .kT1
            · subst hj2; simp [st2, hs1_t2, hs1_t1, uList_reverse]
            · by_cases hj3 : j = .kT2
              · subst hj3; simp [st2, hj2]
              · simp [st2, st1, hj1, hj2, hj3]
        have hret : Reaches ⟨some (.ret .p4HalveRev), v1, st2⟩
            ⟨some .p4EncLoop, v1, Function.update (Function.update (Function.update st .kT2 []) .kT1 (uList (0 / 2 + a)))
              .kOutRev (Γ'.bit (decide (0 % 2 = 1)) :: st .kOutRev)⟩ 1 := by
          rw [← hseq]; apply reaches_step; rfl
        have hlen : (st1 .kT2).length = a := by simp [st1, hT2', uList]
        exact ⟨v1, reaches_mono (reaches_trans (reaches_trans hst hmv) hret) (by omega)⟩
      | 1 =>
        let st1 := Function.update (Function.update st .kT1 []) .kOutRev (.bit true :: st .kOutRev)
        have hst : Reaches ⟨some .p4Halve, v, st⟩
            ⟨some (.revMove .kT2 .kT1 .p4HalveRev), { v with bit := false }, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT1']
          simp [uList, st1]
        obtain ⟨v1, hmv⟩ := reaches_revMove (by decide : K.kT2 ≠ K.kT1) .p4HalveRev { v with bit := false } st1
        let st2 := Function.update (Function.update st1 .kT2 []) .kT1 ((st1 .kT2).reverse ++ st1 .kT1)
        have hseq : st2 = Function.update (Function.update (Function.update st .kT2 []) .kT1 (uList (1 / 2 + a)))
            .kOutRev (Γ'.bit (decide (1 % 2 = 1)) :: st .kOutRev) := by
          have hs1_t2 : st1 .kT2 = uList a := by simp [st1, hT2']
          have hs1_t1 : st1 .kT1 = [] := by simp [st1]
          funext j; by_cases hj1 : j = .kOutRev
          · subst hj1; simp [st2, st1]
          · by_cases hj2 : j = .kT1
            · subst hj2; simp [st2, hs1_t2, hs1_t1, uList_reverse]
            · by_cases hj3 : j = .kT2
              · subst hj3; simp [st2, hj2]
              · simp [st2, st1, hj1, hj2, hj3]
        have hret : Reaches ⟨some (.ret .p4HalveRev), v1, st2⟩
            ⟨some .p4EncLoop, v1, Function.update (Function.update (Function.update st .kT2 []) .kT1 (uList (1 / 2 + a)))
              .kOutRev (Γ'.bit (decide (1 % 2 = 1)) :: st .kOutRev)⟩ 1 := by
          rw [← hseq]; apply reaches_step; rfl
        have hlen : (st1 .kT2).length = a := by simp [st1, hT2', uList]
        exact ⟨v1, reaches_mono (reaches_trans (reaches_trans hst hmv) hret) (by omega)⟩
      | k + 2 =>
        let st1 := Function.update (Function.update st .kT1 (uList k)) .kT2 (uList (a + 1))
        have hst : Reaches ⟨some .p4Halve, v, st⟩
            ⟨some .p4Halve, { v with bit := true }, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, stepAux_pop, hT1']
          simp only [uList, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
            stepAux_branch, cond_true, stepAux_pop, stepAux_push, stepAux_goto,
            Function.update_self, update_same_list,
            Function.update_of_ne (by decide : K.kT2 ≠ K.kT1), st1]
          rw [hT2']; rfl
        obtain ⟨v', hr⟩ := ih k (by omega) (a + 1) { v with bit := true } st1 (by simp [st1]) (by simp [st1])
        have hdiv : (k + 2) / 2 + a = k / 2 + (a + 1) := by omega
        have hmod : (k + 2) % 2 = k % 2 := by omega
        have hseq :
            Function.update (Function.update (Function.update st1 .kT2 []) .kT1 (uList (k / 2 + (a + 1))))
              .kOutRev (Γ'.bit (decide (k % 2 = 1)) :: st1 .kOutRev) =
            Function.update (Function.update (Function.update st .kT2 []) .kT1 (uList ((k + 2) / 2 + a)))
              .kOutRev (Γ'.bit (decide ((k + 2) % 2 = 1)) :: st .kOutRev) := by
          rw [hdiv, hmod]
          funext j; by_cases hj1 : j = .kOutRev
          · subst hj1; simp [st1]
          · by_cases hj2 : j = .kT1
            · subst hj2; simp [hj1]
            · by_cases hj3 : j = .kT2
              · subst hj3; simp [hj1, hj2]
              · simp [st1, hj1, hj2, hj3]
        rw [hseq] at hr
        exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  obtain ⟨v', hr⟩ := hloop x 0 v s hT1 (by simpa [uList] using hT2)
  have hseq :
      Function.update (Function.update (Function.update s .kT2 []) .kT1 (uList (x / 2 + 0)))
        .kOutRev (Γ'.bit (decide (x % 2 = 1)) :: s .kOutRev) =
      Function.update (Function.update s .kT1 (uList (x / 2))) .kOutRev
        (Γ'.bit (decide (x % 2 = 1)) :: s .kOutRev) := by
    funext j; by_cases hj1 : j = .kOutRev
    · subst hj1; simp
    · by_cases hj2 : j = .kT1
      · subst hj2; simp [hj1]
      · by_cases hj3 : j = .kT2
        · subst hj3; simp [hj1, hj2, hT2]
        · simp [hj1, hj2, hj3]
  rw [hseq] at hr
  exact ⟨v', reaches_mono hr (by omega)⟩

private lemma reaches_p4EncLoop (x : ℕ) (v : Reg) (s : K → List Γ')
    (hT1 : s .kT1 = uList x) (hT2 : s .kT2 = []) :
    ∃ v', Reaches ⟨some .p4EncLoop, v, s⟩
      ⟨some .p4Next, v',
        Function.update (Function.update s .kT1 []) .kOutRev ((encodeNatural x).reverse ++ s .kOutRev)⟩
      (10 * x + 2) := by
  induction x using Nat.strongRecOn generalizing v s with
  | ind x ih =>
    by_cases h0 : x = 0
    · subst h0
      refine ⟨{ v with bit := false }, ?_⟩
      apply reaches_mono (reaches_step ?_) (by omega)
      rw [step_some, denseProg, stepAux_peek, hT1]
      simp only [uList, List.replicate_zero, List.head?_nil, Option.isSome_none, stepAux_branch,
        cond_false, stepAux_push, stepAux_goto, encodeNatural, encodeNat, encodeNum]
      congr 2; funext j; by_cases hj1 : j = .kOutRev
      · subst hj1; simp
      · by_cases hj2 : j = .kT1
        · subst hj2; simp [hT1, uList, hj1]
        · simp [hj1, hj2]
    · have hpos : 0 < x := Nat.pos_of_ne_zero h0
      have hst : Reaches ⟨some .p4EncLoop, v, s⟩ ⟨some .p4Halve, { v with bit := true }, s⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_peek, hT1]
        cases x with | zero => omega | succ k => simp [uList, List.replicate_succ]
      obtain ⟨v1, hr1⟩ := reaches_p4Halve x { v with bit := true } s hT1 hT2
      let s1 := Function.update (Function.update s .kT1 (uList (x / 2))) .kOutRev
        (Γ'.bit (decide (x % 2 = 1)) :: s .kOutRev)
      obtain ⟨v2, hr2⟩ := ih (x / 2) (Nat.div_lt_self hpos (by decide)) v1 s1
        (by simp [s1]) (by simp [s1, hT2])
      have henc : (encodeNatural x).reverse =
          (encodeNatural (x / 2)).reverse ++ [Γ'.bit (decide (x % 2 = 1))] := by
        simp only [encodeNatural, encodeNat_pos_eq x hpos, List.map_cons, List.cons_append, List.reverse_cons]
      have hseq :
          Function.update (Function.update s1 .kT1 []) .kOutRev ((encodeNatural (x / 2)).reverse ++ s1 .kOutRev) =
          Function.update (Function.update s .kT1 []) .kOutRev ((encodeNatural x).reverse ++ s .kOutRev) := by
        funext j; by_cases hj1 : j = .kOutRev
        · subst hj1; simp [s1, henc]
        · by_cases hj2 : j = .kT1
          · subst hj2; simp [hj1]
          · simp [s1, hj1, hj2]
      rw [hseq] at hr2
      exact ⟨v2, reaches_mono (reaches_trans (reaches_trans hst hr1) hr2) (by omega)⟩

private lemma reaches_phase4 (n : ℕ) (adj : Fin n → Fin n → Bool) (L : List ℕ)
    (v : Reg) (s : K → List Γ')
    (hs : s = fun k => match k with
      | .kN => uList n
      | .kAdj => adjList adj
      | .kBestPerm => encList L
      | _ => [])
    (hB : ∀ x ∈ L, x ≤ n) :
    Reaches ⟨some .p4Next, v, s⟩ ⟨none, initReg, fun k => if k = .kOut then L.flatMap encodeNatural else []⟩
      (14 * (L.length + 1) * (n + 1) + 4 * n * n + 20) := by
  have hread : ∀ (x : ℕ) (rest : List Γ') (v : Reg) (st : K → List Γ'),
      st .kBestPerm = uList x ++ .comma :: rest →
      ∃ v', Reaches ⟨some .p4Read, v, st⟩
        ⟨some .p4EncLoop, v', Function.update (Function.update st .kBestPerm rest) .kT1 (uList x ++ st .kT1)⟩
        (x + 1) := by
    intro x
    induction x with
    | zero =>
      intro rest v st hP; refine ⟨{ v with sym := .comma }, ?_⟩
      apply reaches_step; rw [step_some, denseProg, stepAux_pop, hP]
      simp [uList]
    | succ x ih =>
      intro rest v st hP
      let st1 := Function.update (Function.update st .kBestPerm (uList x ++ .comma :: rest)) .kT1 (.blank :: st .kT1)
      have hst : Reaches ⟨some .p4Read, v, st⟩
          ⟨some .p4Read, { v with sym := .blank }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hP]
        simp only [uList, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
          Option.getD_some, stepAux_branch, stepAux_push, stepAux_goto, st1]
        rfl
      obtain ⟨v', hr⟩ := ih rest { v with sym := .blank } st1 (by simp [st1])
      have hseq : Function.update (Function.update st1 .kBestPerm rest) .kT1 (uList x ++ st1 .kT1) =
          Function.update (Function.update st .kBestPerm rest) .kT1 (uList (x + 1) ++ st .kT1) := by
        funext j; by_cases hj1 : j = .kT1
        · subst hj1; simp [st1, uList_cons_append]
        · by_cases hj2 : j = .kBestPerm
          · subst hj2; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  have hloop : ∀ (M : List ℕ) (v : Reg) (st : K → List Γ'),
      (∀ x ∈ M, x ≤ n) → st .kBestPerm = encList M → st .kT1 = [] → st .kT2 = [] →
      ∃ v', Reaches ⟨some .p4Next, v, st⟩
        ⟨some (.clear .kN .p4CleanN), v',
          Function.update (Function.update st .kBestPerm []) .kOutRev
            ((M.flatMap encodeNatural).reverse ++ st .kOutRev)⟩
        (M.length * (11 * n + 5) + 1) := by
    intro M
    induction M with
    | nil =>
      intro v st _ hP _ _
      refine ⟨{ v with bit := false }, ?_⟩
      simpa using reaches_step (by
        rw [step_some, denseProg, stepAux_peek, hP]
        simp [encList, update_self_list st .kBestPerm [] (by simpa [encList] using hP)])
    | cons x xs ih =>
      intro v st hM hP hT1 hT2
      have hx : x ≤ n := hM x (List.mem_cons_self ..)
      have hP_cons : st .kBestPerm = uList x ++ .comma :: encList xs := by simpa [encList] using hP
      have hne : (st .kBestPerm).head?.isSome = true := by
        rw [hP_cons]; cases x <;> simp [uList, List.replicate_succ]
      have hst : Reaches ⟨some .p4Next, v, st⟩ ⟨some .p4Read, { v with bit := true }, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_peek]; simp [hne]
      obtain ⟨v1, hrd⟩ := hread x (encList xs) { v with bit := true } st hP_cons
      let st1 := Function.update (Function.update st .kBestPerm (encList xs)) .kT1 (uList x ++ st .kT1)
      obtain ⟨v2, henc⟩ := reaches_p4EncLoop x v1 st1 (by simp [st1, hT1]) (by simp [st1, hT2])
      let st2 := Function.update (Function.update st1 .kT1 []) .kOutRev ((encodeNatural x).reverse ++ st1 .kOutRev)
      obtain ⟨v3, hrec⟩ := ih v2 st2 (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        (by simp [st2, st1]) (by simp [st2]) (by simp [st2, st1, hT2])
      have hseq : Function.update (Function.update st2 .kBestPerm []) .kOutRev
            ((xs.flatMap encodeNatural).reverse ++ st2 .kOutRev) =
          Function.update (Function.update st .kBestPerm []) .kOutRev
            (((x :: xs).flatMap encodeNatural).reverse ++ st .kOutRev) := by
        funext j; by_cases hj1 : j = .kOutRev
        · subst hj1; simp [st2, st1, List.flatMap_cons, List.reverse_append, List.append_assoc]
        · by_cases hj2 : j = .kBestPerm
          · subst hj2; simp [hj1]
          · by_cases hj3 : j = .kT1
            · subst hj3; simp [st2, hj1, hj2, hT1]
            · simp [st2, st1, hj1, hj2, hj3]
      rw [hseq] at hrec
      have hbound : 1 + (x + 1) + (10 * x + 2) + (xs.length * (11 * n + 5) + 1) ≤
          (x :: xs).length * (11 * n + 5) + 1 := by simp only [List.length_cons]; nlinarith
      exact ⟨v3, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst hrd) henc) hrec) hbound⟩
  obtain ⟨v1, h1⟩ := hloop L v s hB (by simp [hs]) (by simp [hs]) (by simp [hs])
  let s1 := Function.update (Function.update s .kBestPerm []) .kOutRev ((L.flatMap encodeNatural).reverse ++ s .kOutRev)
  obtain ⟨v2, h2⟩ := reaches_clear .kN .p4CleanN v1 s1
  let s2 := Function.update s1 .kN []
  have hstep2 : Reaches ⟨some (.ret .p4CleanN), v2, s2⟩ ⟨some (.clear .kAdj .p4CleanAdj), v2, s2⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v3, h3⟩ := reaches_clear .kAdj .p4CleanAdj v2 s2
  let s3 := Function.update s2 .kAdj []
  have hstep3 : Reaches ⟨some (.ret .p4CleanAdj), v3, s3⟩ ⟨some (.revMove .kOutRev .kOut .p4Halt), v3, s3⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v4, h4⟩ := reaches_revMove (by decide : K.kOutRev ≠ K.kOut) .p4Halt v3 s3
  let s4 := Function.update (Function.update s3 .kOutRev []) .kOut ((s3 .kOutRev).reverse ++ s3 .kOut)
  have hs4_eq : s4 = fun k => if k = .kOut then L.flatMap encodeNatural else [] := by
    funext k; cases k <;> simp [s4, s3, s2, s1, hs]
  have hstep4 : Reaches ⟨some (.ret .p4Halt), v4, s4⟩
      ⟨none, initReg, fun k => if k = .kOut then L.flatMap encodeNatural else []⟩ 1 := by
    rw [← hs4_eq]; apply reaches_step; rfl
  have hflat_len : ∀ M : List ℕ, (∀ x ∈ M, x ≤ n) → (M.flatMap encodeNatural).length ≤ M.length * (n + 1) := by
    intro M; induction M with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hM
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx := encodeNatural_length_le x
      have hxle := hM x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      nlinarith
  have hflat_L := hflat_len L hB
  have hs1_n : (s1 .kN).length = n := by simp [s1, hs, uList]
  have hs2_adj : (s2 .kAdj).length = n * n := by simp [s2, s1, hs, adjList_length]
  have hs3_or : (s3 .kOutRev).length = (L.flatMap encodeNatural).length := by simp [s3, s2, s1, hs]
  have hbound : (L.length * (11 * n + 5) + 1) + ((s1 .kN).length + 1) + 1 +
      ((s2 .kAdj).length + 1) + 1 + ((s3 .kOutRev).length + 1) + 1 ≤
      14 * (L.length + 1) * (n + 1) + 4 * n * n + 20 := by
    rw [hs1_n, hs2_adj, hs3_or]; nlinarith
  exact reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans h1 h2) hstep2) h3) hstep3) h4) hstep4) hbound

/-! ### Section 5: Verified `computeCost` Subroutine & Phase 1 (Parsing + Init) -/

private def costRowFrom {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) (x : Fin n) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, y =>
    (if hy : y < n then if adj x ⟨y, hy⟩ = true ∧ π ⟨y, hy⟩ < π x then 1 else 0 else 0) +
    costRowFrom adj π x d (y + 1)

private def costFrom {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x =>
    (if hx : x < n then costRowFrom adj π ⟨x, hx⟩ n 0 else 0) +
    costFrom adj π d (x + 1)

private lemma costRowFrom_eq_sum {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) (x : Fin n) :
    costRowFrom adj π x n 0 =
      ∑ y : Fin n, if adj x y = true ∧ π y < π x then 1 else 0 := by
  have hgen : ∀ d k, k + d = n →
      costRowFrom adj π x d k =
        ∑ y : Fin n, if k ≤ y.val then (if adj x y = true ∧ π y < π x then 1 else 0) else 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk; simp only [costRowFrom]
      symm; apply Finset.sum_eq_zero; intro y _
      have := y.isLt; rw [if_neg (by omega)]
    | succ d ih =>
      intro k hk
      have hkn : k < n := by omega
      simp only [costRowFrom, dif_pos hkn]
      rw [ih (k + 1) (by omega)]
      let y0 : Fin n := ⟨k, hkn⟩
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y0)]
      have h0 : (if k ≤ y0.val then (if adj x y0 = true ∧ π y0 < π x then 1 else 0) else 0) =
          (if adj x ⟨k, hkn⟩ = true ∧ π ⟨k, hkn⟩ < π x then 1 else 0) := by
        simp [y0]
      rw [h0]; congr 1
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y0)]
      have h0' : (if k + 1 ≤ y0.val then (if adj x y0 = true ∧ π y0 < π x then 1 else 0) else 0) = 0 := by
        simp [y0]
      rw [h0', Nat.zero_add]
      apply Finset.sum_congr rfl; intro y hy
      have hne : y.val ≠ k := fun h => (Finset.mem_erase.mp hy).1 (Fin.ext h)
      by_cases hle : k ≤ y.val
      · rw [if_pos (by omega), if_pos hle]
      · rw [if_neg (by omega), if_neg hle]
  rw [hgen n 0 (by omega)]
  apply Finset.sum_congr rfl; intro y _; simp

private lemma costFrom_eq_cost {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) :
    costFrom adj π n 0 = cost adj π := by
  have hgen : ∀ d k, k + d = n →
      costFrom adj π d k =
        ∑ x : Fin n, if k ≤ x.val then ∑ y : Fin n, (if adj x y = true ∧ π y < π x then 1 else 0) else 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk; simp only [costFrom]
      symm; apply Finset.sum_eq_zero; intro x _
      have := x.isLt; rw [if_neg (by omega)]
    | succ d ih =>
      intro k hk
      have hkn : k < n := by omega
      simp only [costFrom, dif_pos hkn, costRowFrom_eq_sum]
      rw [ih (k + 1) (by omega)]
      let x0 : Fin n := ⟨k, hkn⟩
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
      have h0 : (if k ≤ x0.val then ∑ y : Fin n, (if adj x0 y = true ∧ π y < π x0 then 1 else 0) else 0) =
          ∑ y : Fin n, (if adj ⟨k, hkn⟩ y = true ∧ π y < π ⟨k, hkn⟩ then 1 else 0) := by
        simp [x0]
      rw [h0]; congr 1
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
      have h0' : (if k + 1 ≤ x0.val then ∑ y : Fin n, (if adj x0 y = true ∧ π y < π x0 then 1 else 0) else 0) = 0 := by
        simp [x0]
      rw [h0', Nat.zero_add]
      apply Finset.sum_congr rfl; intro x hx
      have hne : x.val ≠ k := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      by_cases hle : k ≤ x.val
      · rw [if_pos (by omega), if_pos hle]
      · rw [if_neg (by omega), if_neg hle]
  rw [hgen n 0 (by omega)]
  unfold cost
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _; simp

private lemma reaches_computeCost (isCand : Bool) {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (v0 : Reg) (s : K → List Γ')
    (harr : s (if isCand then .kPerm else .kBestPerm) = encList (List.ofFn fun v : Fin n => (π v).val))
    (hdst : s (if isCand then .kCurCost else .kBestCost) = [])
    (hN : s .kN = uList n) (hAdj : s .kAdj = adjList adj)
    (hI : s .kI = []) (hJ : s .kJ = []) (hV1 : s .kVal1 = []) (hV2 : s .kVal2 = [])
    (hAT : s .kAdjT = []) (hArT : s .kArrT = []) (hT1 : s .kT1 = []) (hT2 : s .kT2 = []) :
    ∃ v', Reaches ⟨some (.ccLoopX isCand), v0, s⟩
      ⟨some (if isCand then .ret .ecGotCost else .p3Loop), v',
        Function.update s (if isCand then .kCurCost else .kBestCost) (uList (cost adj π))⟩
      (20 * (n + 1) ^ 4 + 30) := by
  let arr : K := if isCand then .kPerm else .kBestPerm
  let dst : K := if isCand then .kCurCost else .kBestCost
  let L : List ℕ := List.ofFn fun v : Fin n => (π v).val
  have hLlen : L.length = n := by simp [L]
  have hLenc : (encList L).length ≤ n * (n + 1) := by
    have h1 := encList_length_le (L := L) (M := n) (fun x hx => by
      simp only [L, List.mem_ofFn] at hx; obtain ⟨v, rfl⟩ := hx; exact le_of_lt (π v).isLt)
    simpa [hLlen] using h1
  have harr_ne : arr ≠ .kI ∧ arr ≠ .kJ ∧ arr ≠ .kVal1 ∧ arr ≠ .kVal2 ∧ arr ≠ .kArrT ∧
      arr ≠ .kT1 ∧ arr ≠ .kT2 ∧ arr ≠ .kN ∧ arr ≠ .kAdj ∧ arr ≠ .kAdjT ∧ arr ≠ dst := by
    cases isCand <;> decide
  have hdst_ne : dst ≠ .kI ∧ dst ≠ .kJ ∧ dst ≠ .kVal1 ∧ dst ≠ .kVal2 ∧ dst ≠ .kArrT ∧
      dst ≠ .kT1 ∧ dst ≠ .kT2 ∧ dst ≠ .kN ∧ dst ≠ .kAdj ∧ dst ≠ .kAdjT := by
    cases isCand <;> decide
  have hY : ∀ (x : Fin n) (d y acc : ℕ) (v : Reg) (st : K → List Γ'),
      y + d = n →
      st arr = encList L → st dst = uList acc → st .kN = uList n → st .kAdj = adjList adj →
      st .kI = uList x.val → st .kJ = uList y → st .kVal1 = [] → st .kVal2 = [] →
      st .kAdjT = [] → st .kArrT = [] → st .kT1 = [] → st .kT2 = [] →
      ∃ v', Reaches ⟨some (.ccLoopY isCand), v, st⟩
        ⟨some (.ccLoopX isCand), v',
          Function.update (Function.update (Function.update st .kJ []) .kI (uList (x.val + 1)))
            dst (uList (acc + costRowFrom adj π x d y))⟩
        (d * (14 * (n + 1) ^ 2 + 28) + 3 * n + 8) := by
    intro x d
    induction d with
    | zero =>
      intro y acc v st hyd _ hdst' hN' _ hI' hJ' _ _ _ _ hT1' _
      have hy : y = n := by omega
      subst y
      have hst1 : Reaches ⟨some (.ccLoopY isCand), v, st⟩ ⟨some (.cmpU1 .kJ .kN (.ccCmpY isCand)), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kJ) (b := .kN) (by decide) (by decide) (by decide) (.ccCmpY isCand) v st n n hJ' hN' hT1'
      have hst2 : Reaches ⟨some (.ret (.ccCmpY isCand)), v1, st⟩ ⟨some (.clear .kJ (.ccClrY isCand)), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
      obtain ⟨v2, hcl⟩ := reaches_clear .kJ (.ccClrY isCand) v1 st
      let st1 := Function.update st .kJ []
      have hseq : Function.update st1 .kI (.blank :: st1 .kI) =
          Function.update (Function.update (Function.update st .kJ []) .kI (uList (x.val + 1)))
            dst (uList (acc + costRowFrom adj π x 0 n)) := by
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [st1, hdst', costRowFrom, hdst_ne.1, hdst_ne.2.1]
        · by_cases hj2 : j = .kI
          · subst hj2; simp [st1, hj1, hI', uList, List.replicate_succ]
          · by_cases hj3 : j = .kJ
            · subst hj3; simp [st1, hj1, hj2]
            · simp [st1, hj1, hj2, hj3]
      have hst3 : Reaches ⟨some (.ret (.ccClrY isCand)), v2, st1⟩
          ⟨some (.ccLoopX isCand), v2,
            Function.update (Function.update (Function.update st .kJ []) .kI (uList (x.val + 1)))
              dst (uList (acc + costRowFrom adj π x 0 n))⟩ 1 := by
        rw [← hseq]; apply reaches_step; rfl
      have hlenJ : (st .kJ).length = n := by simp [hJ', uList]
      exact ⟨v2, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) (reaches_trans hcl hst3)) (by omega)⟩
    | succ d ih =>
      intro y acc v st hyd harr' hdst' hN' hAdj' hI' hJ' hV1' hV2' hAT' hArT' hT1' hT2'
      have hy : y < n := by omega
      let yf : Fin n := ⟨y, hy⟩
      have hst1 : Reaches ⟨some (.ccLoopY isCand), v, st⟩ ⟨some (.cmpU1 .kJ .kN (.ccCmpY isCand)), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (by decide) (by decide) (by decide) (.ccCmpY isCand) v st y n hJ' hN' hT1'
      have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hy]; rfl
      have hst2 : Reaches ⟨some (.ret (.ccCmpY isCand)), v1, st⟩
          ⟨some (.getAdjRow .kI .kJ (.ccGotAdj isCand)), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
      obtain ⟨v2, _, hbit, hadj⟩ := reaches_getAdj (by decide) (by decide) (by decide) (.ccGotAdj isCand)
        v1 st adj x yf hN' hAdj' hAT' hI' hJ' hT1' hT2'
      let delta := if adj x yf = true ∧ π yf < π x then 1 else 0
      have hstepY : ∃ v3, Reaches ⟨some (.ret (.ccGotAdj isCand)), v2, st⟩
          ⟨some (.ccLoopY isCand), v3,
            Function.update (Function.update st dst (uList (acc + delta))) .kJ (uList (y + 1))⟩
          (6 * (n + 1) ^ 2 + 16) := by
        cases hax : adj x yf
        · have hdelta0 : delta = 0 := by simp [delta, hax]
          refine ⟨v2, ?_⟩
          apply reaches_mono (reaches_step ?_) (by omega)
          rw [step_some, denseProg, retStmt, stepAux_branch, hbit, hax]
          simp only [cond_false, stepAux_push, stepAux_goto, hdelta0, Nat.add_zero]
          congr 2; funext j; by_cases hj1 : j = .kJ
          · subst hj1; simp [hJ', uList, List.replicate_succ]
          · by_cases hj2 : j = dst
            · subst hj2; simp [hj1, hdst']
            · simp [hj1, hj2]
        · have hst3 : Reaches ⟨some (.ret (.ccGotAdj isCand)), v2, st⟩
              ⟨some (.getListIdx arr .kI .kVal1 (.ccGotPX isCand)), v2, st⟩ 1 := by
            apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hbit, hax]; rfl
          obtain ⟨v3, hg1⟩ := reaches_getList harr_ne.1 harr_ne.2.2.1 harr_ne.2.2.2.2.1 harr_ne.2.2.2.2.2.1
            (by decide) (by decide) (by decide) (by decide) (by decide) (.ccGotPX isCand)
            v2 st L x.val (by omega) harr' hI' hV1' hArT' hT1'
          let st1 := Function.update st .kVal1 (uList L[x.val])
          have hst4 : Reaches ⟨some (.ret (.ccGotPX isCand)), v3, st1⟩
              ⟨some (.getListIdx arr .kJ .kVal2 (.ccGotPY isCand)), v3, st1⟩ 1 := by
            apply reaches_step; rfl
          obtain ⟨v4, hg2⟩ := reaches_getList harr_ne.2.1 harr_ne.2.2.2.1 harr_ne.2.2.2.2.1 harr_ne.2.2.2.2.2.1
            (by decide) (by decide) (by decide) (by decide) (by decide) (.ccGotPY isCand)
            v3 st1 L y (by omega) (by simp [st1, harr_ne.2.2.1, harr']) (by simp [st1, hJ'])
            (by simp [st1, hV2']) (by simp [st1, hArT']) (by simp [st1, hT1'])
          let st2 := Function.update st1 .kVal2 (uList L[y])
          have hst5 : Reaches ⟨some (.ret (.ccGotPY isCand)), v4, st2⟩
              ⟨some (.cmpU1 .kVal2 .kVal1 (.ccCmpP isCand)), v4, st2⟩ 1 := by
            apply reaches_step; rfl
          obtain ⟨v5, hcmpP, hcmP⟩ := reaches_cmpU (a := .kVal2) (b := .kVal1) (by decide) (by decide) (by decide) (.ccCmpP isCand)
            v4 st2 L[y] L[x.val] (by simp [st2]) (by simp [st2, st1]) (by simp [st2, st1, hT1'])
          have hLx : L[x.val] = (π x).val := by simp [L]
          have hLy : L[y] = (π yf).val := by simp [L, yf]
          have hlt_iff : (v5.cmp == .lt) = decide (π yf < π x) := by
            rw [hcmpP, hLy, hLx]
            by_cases hlt : π yf < π x
            · have hlt' : (π yf).val < (π x).val := hlt
              rw [Nat.compare_eq_lt.mpr hlt']; simp [hlt]
            · have hge : (π x).val ≤ (π yf).val := not_lt.mp hlt
              rcases lt_or_eq_of_le hge with hgt | heq
              · rw [Nat.compare_eq_gt.mpr hgt]; simp [hlt]
              · rw [heq, Nat.compare_eq_eq.mpr rfl]; simp [hlt]
          let st3 := Function.update st2 dst (uList (acc + delta))
          have hst6 : Reaches ⟨some (.ret (.ccCmpP isCand)), v5, st2⟩
              ⟨some (.clear .kVal2 (.ccClrV2 isCand)), v5, st3⟩ 1 := by
            apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hlt_iff]
            by_cases hlt : π yf < π x
            · have hd1 : delta = 1 := by simp [delta, hax, hlt]
              simp only [decide_eq_true_eq.mpr hlt, cond_true, stepAux_push, stepAux_goto, st3, hd1]
              congr 2; funext j; by_cases hj : j = dst
              · subst hj; simp [st2, st1, dst, hdst_ne.2.2.1, hdst_ne.2.2.2.1, hdst', uList, List.replicate_succ]
              · simp [dst, hj]
            · have hd0 : delta = 0 := by simp [delta, hax, hlt]
              simp only [decide_eq_false hlt, cond_false, stepAux_goto, st3, hd0, Nat.add_zero]
              congr 2; funext j; by_cases hj : j = dst
              · subst hj; simp [st2, st1, dst, hdst_ne.2.2.1, hdst_ne.2.2.2.1, hdst']
              · simp [dst, hj]
          obtain ⟨v6, hcl2⟩ := reaches_clear .kVal2 (.ccClrV2 isCand) v5 st3
          let st4 := Function.update st3 .kVal2 []
          have hst7 : Reaches ⟨some (.ret (.ccClrV2 isCand)), v6, st4⟩
              ⟨some (.clear .kVal1 (.ccClrV1 isCand)), v6, st4⟩ 1 := by apply reaches_step; rfl
          obtain ⟨v7, hcl1⟩ := reaches_clear .kVal1 (.ccClrV1 isCand) v6 st4
          let st5 := Function.update st4 .kVal1 []
          have hst8 : Reaches ⟨some (.ret (.ccClrV1 isCand)), v7, st5⟩
              ⟨some (.ccLoopY isCand), v7, Function.update st5 .kJ (.blank :: st5 .kJ)⟩ 1 := by
            apply reaches_step; rfl
          have hseq5 : Function.update st5 .kJ (.blank :: st5 .kJ) =
              Function.update (Function.update st dst (uList (acc + delta))) .kJ (uList (y + 1)) := by
            funext j; by_cases hj1 : j = .kJ
            · subst hj1; simp [st5, st4, st3, st2, st1, hdst_ne.2.1.symm, hJ', uList, List.replicate_succ]
            · by_cases hj2 : j = dst
              · subst hj2; simp [st5, st4, st3, hdst_ne.2.2.1, hdst_ne.2.2.2.1, hj1]
              · by_cases hj3 : j = .kVal1
                · subst hj3; simp [st5, hj1, hj2, hV1']
                · by_cases hj4 : j = .kVal2
                  · subst hj4; simp [st5, st4, hj1, hj2, hj3, hV2']
                  · simp [st5, st4, st3, st2, st1, hj1, hj2, hj3, hj4]
          rw [hseq5] at hst8
          have hlenV2 : (st3 .kVal2).length ≤ n := by
            have : (st3 .kVal2).length = (π yf).val := by simp [st3, st2, hdst_ne.2.2.2.1.symm, uList, hLy]
            rw [this]; exact le_of_lt (π yf).isLt
          have hlenV1 : (st4 .kVal1).length ≤ n := by
            have : (st4 .kVal1).length = (π x).val := by simp [st4, st3, st2, st1, hdst_ne.2.2.1.symm, uList, hLx]
            rw [this]; exact le_of_lt (π x).isLt
          have hminP : min L[y] L[x.val] ≤ n := by rw [hLy]; exact le_trans (min_le_left _ _) (le_of_lt (π yf).isLt)
          have hbound_y : 1 + (2 * (encList L).length + 2 * x.val + 6) + 1 +
              (2 * (encList L).length + 2 * y + 6) + 1 + (2 * min L[y] L[x.val] + 2) + 1 +
              ((st3 .kVal2).length + 1) + 1 + ((st4 .kVal1).length + 1) + 1 ≤
              6 * (n + 1) ^ 2 + 16 := by
            have hxlt := x.isLt; nlinarith
          exact ⟨v7, reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans
            (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst3 hg1) hst4) hg2) hst5) hcmP) hst6) hcl2) hst7) (reaches_trans hcl1 hst8)) hbound_y⟩
      obtain ⟨v3, hsy⟩ := hstepY
      let st_next := Function.update (Function.update st dst (uList (acc + delta))) .kJ (uList (y + 1))
      obtain ⟨v4, hrec⟩ := ih (y + 1) (acc + delta) v3 st_next (by omega)
        (by simp [st_next, harr_ne.2.1, harr_ne.2.2.2.2.2.2.2.2.2.2, harr'])
        (by simp [st_next, hdst_ne.2.1])
        (by simp [st_next, hdst_ne.2.2.2.2.2.2.2.1.symm, hN'])
        (by simp [st_next, hdst_ne.2.2.2.2.2.2.2.2.1.symm, hAdj'])
        (by simp [st_next, hdst_ne.1.symm, hI'])
        (by simp [st_next])
        (by simp [st_next, hdst_ne.2.2.1.symm, hV1'])
        (by simp [st_next, hdst_ne.2.2.2.1.symm, hV2'])
        (by simp [st_next, hdst_ne.2.2.2.2.2.2.2.2.2.symm, hAT'])
        (by simp [st_next, hdst_ne.2.2.2.2.1.symm, hArT'])
        (by simp [st_next, hdst_ne.2.2.2.2.2.1.symm, hT1'])
        (by simp [st_next, hdst_ne.2.2.2.2.2.2.1.symm, hT2'])
      have hcost_step : acc + delta + costRowFrom adj π x d (y + 1) = acc + costRowFrom adj π x (d + 1) y := by
        simp only [costRowFrom, dif_pos hy, delta, yf]; omega
      have hseq_end :
          Function.update (Function.update (Function.update st_next .kJ []) .kI (uList (x.val + 1)))
            dst (uList (acc + delta + costRowFrom adj π x d (y + 1))) =
          Function.update (Function.update (Function.update st .kJ []) .kI (uList (x.val + 1)))
            dst (uList (acc + costRowFrom adj π x (d + 1) y)) := by
        rw [hcost_step]
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp
        · by_cases hj2 : j = .kI
          · subst hj2; simp [hj1]
          · by_cases hj3 : j = .kJ
            · subst hj3; simp [hj1, hj2]
            · simp [st_next, hj1, hj2, hj3]
      rw [hseq_end] at hrec
      have hminY : min y n ≤ n := min_le_right _ _
      have hbound : 1 + (2 * min y n + 2) + 1 + (6 * (n + 1) ^ 2 + 10) + (6 * (n + 1) ^ 2 + 16) +
          (d * (14 * (n + 1) ^ 2 + 28) + 3 * n + 8) ≤
          (d + 1) * (14 * (n + 1) ^ 2 + 28) + 3 * n + 8 := by nlinarith
      exact ⟨v4, reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hadj) hsy) hrec) hbound⟩
  -- Outer loop over x = 0..n-1
  have hX : ∀ (d x acc : ℕ) (v : Reg) (st : K → List Γ'),
      x + d = n →
      st arr = encList L → st dst = uList acc → st .kN = uList n → st .kAdj = adjList adj →
      st .kI = uList x → st .kJ = [] → st .kVal1 = [] → st .kVal2 = [] →
      st .kAdjT = [] → st .kArrT = [] → st .kT1 = [] → st .kT2 = [] →
      ∃ v', Reaches ⟨some (.ccLoopX isCand), v, st⟩
        ⟨some (if isCand then .ret .ecGotCost else .p3Loop), v',
          Function.update (Function.update st .kI []) dst (uList (acc + costFrom adj π d x))⟩
        (d * (18 * (n + 1) ^ 3 + 30) + 3 * n + 10) := by
    intro d
    induction d with
    | zero =>
      intro x acc v st hxd _ hdst' hN' _ hI' _ _ _ _ _ hT1' _
      have hx : x = n := by omega
      subst x
      have hst1 : Reaches ⟨some (.ccLoopX isCand), v, st⟩ ⟨some (.cmpU1 .kI .kN (.ccCmpX isCand)), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kI) (b := .kN) (by decide) (by decide) (by decide) (.ccCmpX isCand) v st n n hI' hN' hT1'
      have hst2 : Reaches ⟨some (.ret (.ccCmpX isCand)), v1, st⟩ ⟨some (.clear .kI (.ccClrX isCand)), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
      obtain ⟨v2, hcl⟩ := reaches_clear .kI (.ccClrX isCand) v1 st
      let st1 := Function.update st .kI []
      have hseq : st1 = Function.update (Function.update st .kI []) dst (uList (acc + costFrom adj π 0 n)) := by
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp [st1, hdst', costFrom, hdst_ne.1]
        · by_cases hj2 : j = .kI
          · subst hj2; simp [st1, hj1]
          · simp [st1, hj1, hj2]
      have hst3 : Reaches ⟨some (.ret (.ccClrX isCand)), v2, st1⟩
          ⟨some (if isCand then .ret .ecGotCost else .p3Loop), v2,
            Function.update (Function.update st .kI []) dst (uList (acc + costFrom adj π 0 n))⟩ 1 := by
        rw [← hseq]; apply reaches_step; rfl
      have hlenI : (st .kI).length = n := by simp [hI', uList]
      exact ⟨v2, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) (reaches_trans hcl hst3)) (by omega)⟩
    | succ d ih =>
      intro x acc v st hxd harr' hdst' hN' hAdj' hI' hJ' hV1' hV2' hAT' hArT' hT1' hT2'
      have hx : x < n := by omega
      let xf : Fin n := ⟨x, hx⟩
      have hst1 : Reaches ⟨some (.ccLoopX isCand), v, st⟩ ⟨some (.cmpU1 .kI .kN (.ccCmpX isCand)), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (by decide) (by decide) (by decide) (.ccCmpX isCand) v st x n hI' hN' hT1'
      have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hx]; rfl
      have hst2 : Reaches ⟨some (.ret (.ccCmpX isCand)), v1, st⟩ ⟨some (.ccLoopY isCand), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
      obtain ⟨v2, hyL⟩ := hY xf n 0 acc v1 st (by omega) harr' hdst' hN' hAdj' hI'
        (by simpa [uList] using hJ') hV1' hV2' hAT' hArT' hT1' hT2'
      let st1 := Function.update (Function.update (Function.update st .kJ []) .kI (uList (x + 1)))
        dst (uList (acc + costRowFrom adj π xf n 0))
      obtain ⟨v3, hrec⟩ := ih (x + 1) (acc + costRowFrom adj π xf n 0) v2 st1 (by omega)
        (by simp [st1, harr_ne.2.2.2.2.2.2.2.2.2.2, harr_ne.1, harr_ne.2.1, harr'])
        (by simp [st1])
        (by simp [st1, hdst_ne.2.2.2.2.2.2.2.1.symm, hN'])
        (by simp [st1, hdst_ne.2.2.2.2.2.2.2.2.1.symm, hAdj'])
        (by simp [st1, hdst_ne.1.symm])
        (by simp [st1, hdst_ne.2.1.symm])
        (by simp [st1, hdst_ne.2.2.1.symm, hV1'])
        (by simp [st1, hdst_ne.2.2.2.1.symm, hV2'])
        (by simp [st1, hdst_ne.2.2.2.2.2.2.2.2.2.symm, hAT'])
        (by simp [st1, hdst_ne.2.2.2.2.1.symm, hArT'])
        (by simp [st1, hdst_ne.2.2.2.2.2.1.symm, hT1'])
        (by simp [st1, hdst_ne.2.2.2.2.2.2.1.symm, hT2'])
      have hcost_step : acc + costRowFrom adj π xf n 0 + costFrom adj π d (x + 1) =
          acc + costFrom adj π (d + 1) x := by
        simp only [costFrom, dif_pos hx, xf]; omega
      have hseq_end :
          Function.update (Function.update st1 .kI []) dst (uList (acc + costRowFrom adj π xf n 0 + costFrom adj π d (x + 1))) =
          Function.update (Function.update st .kI []) dst (uList (acc + costFrom adj π (d + 1) x)) := by
        rw [hcost_step]
        funext j; by_cases hj1 : j = dst
        · subst hj1; simp
        · by_cases hj2 : j = .kI
          · subst hj2; simp [hj1]
          · by_cases hj3 : j = .kJ
            · subst hj3; simp [st1, hj1, hj2, hJ']
            · simp [st1, hj1, hj2, hj3]
      rw [hseq_end] at hrec
      have hminX : min x n ≤ n := min_le_right _ _
      exact ⟨v3, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) (reaches_trans hyL hrec)) (by nlinarith)⟩
  obtain ⟨v', hr⟩ := hX n 0 0 v0 s (by omega) harr (by simpa [uList] using hdst) hN hAdj
    (by simpa [uList] using hI) hJ hV1 hV2 hAT hArT hT1 hT2
  have hseq : Function.update (Function.update s .kI []) dst (uList (0 + costFrom adj π n 0)) =
      Function.update s dst (uList (cost adj π)) := by
    rw [Nat.zero_add, costFrom_eq_cost]
    funext j; by_cases hj1 : j = dst
    · subst hj1; simp
    · by_cases hj2 : j = .kI
      · subst hj2; simp [hj1, hI]
      · simp [hj1, hj2]
  rw [hseq] at hr
  have hbound : n * (18 * (n + 1) ^ 3 + 30) + 3 * n + 10 ≤ 20 * (n + 1) ^ 4 + 30 := by nlinarith
  exact ⟨v', reaches_mono hr hbound⟩

/-! #### Phase 1: Input Parsing, Parameter Computation (`B`, `s`), and Initialization -/

private def initStacks (w : List Γ') : K → List Γ' :=
  fun k => if k = .kIn then w else []

private def p3State (δ : Tolerance) (input : Input)
    (SList gList bestPList : List ℕ) (bestC : ℕ) : K → List Γ' :=
  let B := paramB δ.val.num.natAbs δ.val.den
  let s := paramS B
  fun k => match k with
    | .kN => uList input.1
    | .kAdj => adjList input.2
    | .kB => uList B
    | .kSlen => uList s
    | .kS => encList SList
    | .kG => encList gList
    | .kBestPerm => encList bestPList
    | .kBestCost => uList bestC
    | _ => []

private lemma reaches_phase1_zero (δ : Tolerance) (input : Input) (h0 : input.1 = 0) :
    ∃ v', Reaches ⟨some denseTM.main, initReg, initStacks (encodeInput δ input)⟩
      ⟨some .p4Next, v', fun k => match k with
        | .kN => uList input.1
        | .kAdj => adjList input.2
        | .kBestPerm => encList []
        | _ => []⟩
      (24 * (δ.val.num.natAbs + δ.val.den + 1) ^ 2 + 100) := by
  let num := δ.val.num.natAbs
  let den := δ.val.den
  have hw : encodeInput δ input =
      encodeNatural num ++ (encodeNatural den ++ (encodeNatural input.1 ++ adjList input.2)) := by
    simp [encodeInput, adjList, num, den, List.append_assoc]
  obtain ⟨v1, h1⟩ := reaches_p1ReadNat (dst := .kI) (by decide) (by decide) (by decide) .p1GotNum
    num (encodeNatural den ++ (encodeNatural input.1 ++ adjList input.2))
    initReg (initStacks (encodeInput δ input)) (by simp [initStacks, hw]) (by simp [initStacks])
    (by simp [initStacks]) (by simp [initStacks])
  let s1 := Function.update (Function.update (initStacks (encodeInput δ input)) .kIn
    (encodeNatural den ++ (encodeNatural input.1 ++ adjList input.2))) .kI (uList num)
  have hs1_step : Reaches ⟨some (.ret .p1GotNum), v1, s1⟩ ⟨some (.p1ReadNat .kJ .p1GotDen), v1, s1⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v2, h2⟩ := reaches_p1ReadNat (dst := .kJ) (by decide) (by decide) (by decide) .p1GotDen
    den (encodeNatural input.1 ++ adjList input.2) v1 s1
    (by simp [s1]) (by simp [s1, initStacks]) (by simp [s1, initStacks]) (by simp [s1, initStacks])
  let s2 := Function.update (Function.update s1 .kIn (encodeNatural input.1 ++ adjList input.2)) .kJ (uList den)
  have hs2_step : Reaches ⟨some (.ret .p1GotDen), v2, s2⟩ ⟨some (.p1ReadNat .kN .p1GotN), v2, s2⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v3, h3⟩ := reaches_p1ReadNat (dst := .kN) (by decide) (by decide) (by decide) .p1GotN
    input.1 (adjList input.2) v2 s2
    (by simp [s2]) (by simp [s2, s1, initStacks]) (by simp [s2, s1, initStacks]) (by simp [s2, s1, initStacks])
  let s3 := Function.update (Function.update s2 .kIn (adjList input.2)) .kN (uList input.1)
  have hs3_step : Reaches ⟨some (.ret .p1GotN), v3, s3⟩ ⟨some (.revMove .kIn .kAdjT .p1RevAdj1), v3, s3⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v4, h4⟩ := reaches_revMove (by decide : K.kIn ≠ K.kAdjT) .p1RevAdj1 v3 s3
  let s4 := Function.update (Function.update s3 .kIn []) .kAdjT ((s3 .kIn).reverse ++ s3 .kAdjT)
  have hs4_step : Reaches ⟨some (.ret .p1RevAdj1), v4, s4⟩ ⟨some (.revMove .kAdjT .kAdj .p1RevAdj2), v4, s4⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v5, h5⟩ := reaches_revMove (by decide : K.kAdjT ≠ K.kAdj) .p1RevAdj2 v4 s4
  let s5 := Function.update (Function.update s4 .kAdjT []) .kAdj ((s4 .kAdjT).reverse ++ s4 .kAdj)
  have hs5_n : s5 .kN = [] := by simp [s5, s4, s3, h0, uList]
  have hs5_step : Reaches ⟨some (.ret .p1RevAdj2), v5, s5⟩
      ⟨some (.clear .kI .p1ZeroClrI), { v5 with bit := false }, s5⟩ 1 := by
    apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_peek, hs5_n]; rfl
  obtain ⟨v6, h6⟩ := reaches_clear .kI .p1ZeroClrI { v5 with bit := false } s5
  let s6 := Function.update s5 .kI []
  have hs6_step : Reaches ⟨some (.ret .p1ZeroClrI), v6, s6⟩ ⟨some (.clear .kJ .p1ZeroClrJ), v6, s6⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v7, h7⟩ := reaches_clear .kJ .p1ZeroClrJ v6 s6
  let s7 := Function.update s6 .kJ []
  have hs7_eq : s7 = fun k => match k with
      | .kN => uList input.1
      | .kAdj => adjList input.2
      | .kBestPerm => encList []
      | _ => [] := by
    funext k; cases k <;> simp [s7, s6, s5, s4, s3, s2, s1, initStacks, encList]
  have hs7_step : Reaches ⟨some (.ret .p1ZeroClrJ), v7, s7⟩
      ⟨some .p4Next, v7, fun k => match k with
        | .kN => uList input.1
        | .kAdj => adjList input.2
        | .kBestPerm => encList []
        | _ => []⟩ 1 := by
    rw [← hs7_eq]; apply reaches_step; rfl
  have hl3 : (s3 .kIn).length = 0 := by simp [s3, adjList_length, h0]
  have hl4 : (s4 .kAdjT).length = 0 := by simp [s4, s3, s2, s1, initStacks, adjList_length, h0]
  have hl5 : (s5 .kI).length = num := by simp [s5, s4, s3, s2, s1, uList]
  have hl6 : (s6 .kJ).length = den := by simp [s6, s5, s4, s3, s2, uList]
  exact ⟨v7, reaches_mono
    (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
      (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
        (reaches_trans h1 hs1_step) h2) hs2_step) h3) hs3_step) h4) hs4_step) h5) hs5_step) h6) hs6_step) h7) hs7_step)
    (by
      rw [hl3, hl4, hl5, hl6, h0]
      dsimp only [num, den]
      have hsq1 : (δ.val.num.natAbs + 1) ^ 2 ≤ (δ.val.num.natAbs + δ.val.den + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hsq2 : (δ.val.den + 1) ^ 2 ≤ (δ.val.num.natAbs + δ.val.den + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hlin : δ.val.num.natAbs + δ.val.den + 1 ≤ (δ.val.num.natAbs + δ.val.den + 1) ^ 2 :=
        Nat.le_self_pow (by decide) _
      omega)⟩

private def p1MidState (δ : Tolerance) (input : Input) : K → List Γ' :=
  let B := paramB δ.val.num.natAbs δ.val.den
  let s := paramS B
  fun k => match k with
    | .kN => uList input.1
    | .kAdj => adjList input.2
    | .kB => uList B
    | .kSlen => uList s
    | _ => []

private def p1S10State (δ : Tolerance) (input : Input) : K → List Γ' :=
  let B := paramB δ.val.num.natAbs δ.val.den
  fun k => match k with
    | .kN => uList input.1 | .kAdj => adjList input.2 | .kB => uList B | _ => []

private def p1S5State (δ : Tolerance) (input : Input) : K → List Γ' :=
  fun k => match k with
    | .kI => uList δ.val.num.natAbs | .kJ => uList δ.val.den
    | .kN => uList input.1 | .kAdj => adjList input.2 | _ => []

private lemma p1A1_bound (num den B n : ℕ) (hBp : 1 ≤ B) :
    (8 * (num + 1) ^ 2 + 8) + 1 + (8 * (den + 1) ^ 2 + 8) + 1 + (8 * (n + 1) ^ 2 + 8) + 1 +
    (n * n + 1) + 1 + (n * n + 1) ≤
    7 * (num + den + B ^ 4 + n + 1) ^ 4 + 40 := by
  set M := num + den + B ^ 4 + n + 1
  have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hBp
  have hM2 : 2 ≤ M := by omega
  have hsq1 : (num + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq2 : (den + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq3 : (n + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hnn : n * n ≤ (n + 1) ^ 2 := by
    calc n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (n + 1) ^ 2 := (sq _).symm
  have hM24 : 4 * M ^ 2 ≤ M ^ 4 := by
    calc 4 * M ^ 2 = 2 ^ 2 * M ^ 2 := by ring
      _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM2 2)
      _ = M ^ 4 := by ring
  omega

private lemma p1A2_bound (num den B n : ℕ) (hBp : 1 ≤ B) :
    1 + (2 * den + 2) + 1 + (2 * den + 2) + 1 +
    ((2 * den / num + 1) * (4 * num + 5) + 2 * den + 2) + 1 +
    (num + 1) + 1 + (den + 1) ≤
    5 * (num + den + B ^ 4 + n + 1) ^ 4 + 30 := by
  set M := num + den + B ^ 4 + n + 1
  have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hBp
  have hM2 : 2 ≤ M := by omega
  have hdiv : 2 * den / num ≤ 2 * den := Nat.div_le_self _ _
  have h1' : (2 * den / num + 1) * (4 * num + 5) ≤ (2 * den + 1) * (4 * num + 5) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmul : (2 * den + 1) * (4 * num + 5) ≤ 10 * M ^ 2 := by
    have ha : 2 * den + 1 ≤ 2 * M := by omega
    have hb : 4 * num + 5 ≤ 5 * M := by omega
    calc (2 * den + 1) * (4 * num + 5) ≤ (2 * M) * (5 * M) := Nat.mul_le_mul ha hb
      _ = 10 * M ^ 2 := by ring
  have hM24 : 4 * M ^ 2 ≤ M ^ 4 := by
    calc 4 * M ^ 2 = 2 ^ 2 * M ^ 2 := by ring
      _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM2 2)
      _ = M ^ 4 := by ring
  have hM12 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
  omega

private lemma p1B1_bound (num den B n : ℕ) (hBp : 1 ≤ B) :
    1 + (2 * B + 2) + 1 + (B * (2 * B + 3) + B + 2) + 1 + (B + 1) + 1 +
    (2 * (B * B) + 2) + 1 + (B * B * (2 * (B * B) + 3) + B * B + 2) + 1 +
    (B * B + 1) + 1 + (B * B + 1) + 1 ≤
    5 * (num + den + B ^ 4 + n + 1) ^ 4 + 30 := by
  set M := num + den + B ^ 4 + n + 1
  have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hBp
  have hM2 : 2 ≤ M := by omega
  have hB2 : B * B ≤ B ^ 4 := by
    have : B * B = B ^ 2 := by ring
    rw [this]; exact Nat.pow_le_pow_right hBp (by decide)
  have hB1 : B ≤ B ^ 4 := Nat.le_self_pow (by decide) B
  have hmul1 : B * (2 * B + 3) ≤ 5 * M ^ 2 := by
    have ha : B ≤ M := by omega
    have hb : 2 * B + 3 ≤ 5 * M := by omega
    calc B * (2 * B + 3) ≤ M * (5 * M) := Nat.mul_le_mul ha hb
      _ = 5 * M ^ 2 := by ring
  have hmul2 : B * B * (2 * (B * B) + 3) ≤ 5 * M ^ 2 := by
    have ha : B * B ≤ M := by omega
    have hb : 2 * (B * B) + 3 ≤ 5 * M := by omega
    calc B * B * (2 * (B * B) + 3) ≤ M * (5 * M) := Nat.mul_le_mul ha hb
      _ = 5 * M ^ 2 := by ring
  have hM24 : 4 * M ^ 2 ≤ M ^ 4 := by
    calc 4 * M ^ 2 = 2 ^ 2 * M ^ 2 := by ring
      _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM2 2)
      _ = M ^ 4 := by ring
  have hM12 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
  omega

private lemma p1B2_bound (num den B n : ℕ) (hBp : 1 ≤ B) :
    (2 * B ^ 4 + 2) + 1 + (2 * B ^ 4 + 2) + 1 + (2 * B ^ 4 + 2) + 1 +
    (2 * B ^ 4 + 2) + 1 + (B ^ 4 + 1) + 1 ≤
    3 * (num + den + B ^ 4 + n + 1) ^ 4 + 20 := by
  set M := num + den + B ^ 4 + n + 1
  have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hBp
  have hM2 : 2 ≤ M := by omega
  have hM14 : 4 * M ≤ M ^ 4 := by
    calc 4 * M = 4 * M := rfl
      _ ≤ M ^ 3 * M := Nat.mul_le_mul_right M (by
        calc 4 ≤ 2 ^ 3 := by decide
          _ ≤ M ^ 3 := Nat.pow_le_pow_left hM2 3)
      _ = M ^ 4 := by ring
  omega

private lemma reaches_phase1_paramsA1 (δ : Tolerance) (input : Input) :
    let B := paramB δ.val.num.natAbs δ.val.den
    ∃ v', Reaches ⟨some denseTM.main, initReg, initStacks (encodeInput δ input)⟩
      ⟨some (.ret .p1RevAdj2), v', p1S5State δ input⟩
      (7 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1) ^ 4 + 40) := by
  intro B
  let num := δ.val.num.natAbs
  let den := δ.val.den
  have hw : encodeInput δ input =
      encodeNatural num ++ (encodeNatural den ++ (encodeNatural input.1 ++ adjList input.2)) := by
    simp [encodeInput, adjList, num, den, List.append_assoc]
  obtain ⟨v1, h1⟩ := reaches_p1ReadNat (dst := .kI) (by decide) (by decide) (by decide) .p1GotNum
    num (encodeNatural den ++ (encodeNatural input.1 ++ adjList input.2))
    initReg (initStacks (encodeInput δ input)) (by simp [initStacks, hw]) (by simp [initStacks])
    (by simp [initStacks]) (by simp [initStacks])
  let s1 := Function.update (Function.update (initStacks (encodeInput δ input)) .kIn
    (encodeNatural den ++ (encodeNatural input.1 ++ adjList input.2))) .kI (uList num)
  have hs1_st : Reaches ⟨some (.ret .p1GotNum), v1, s1⟩ ⟨some (.p1ReadNat .kJ .p1GotDen), v1, s1⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v2, h2⟩ := reaches_p1ReadNat (dst := .kJ) (by decide) (by decide) (by decide) .p1GotDen
    den (encodeNatural input.1 ++ adjList input.2) v1 s1
    (by simp [s1]) (by simp [s1, initStacks]) (by simp [s1, initStacks]) (by simp [s1, initStacks])
  let s2 := Function.update (Function.update s1 .kIn (encodeNatural input.1 ++ adjList input.2)) .kJ (uList den)
  have hs2_st : Reaches ⟨some (.ret .p1GotDen), v2, s2⟩ ⟨some (.p1ReadNat .kN .p1GotN), v2, s2⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v3, h3⟩ := reaches_p1ReadNat (dst := .kN) (by decide) (by decide) (by decide) .p1GotN
    input.1 (adjList input.2) v2 s2
    (by simp [s2]) (by simp [s2, s1, initStacks]) (by simp [s2, s1, initStacks]) (by simp [s2, s1, initStacks])
  let s3 := Function.update (Function.update s2 .kIn (adjList input.2)) .kN (uList input.1)
  have hs3_st : Reaches ⟨some (.ret .p1GotN), v3, s3⟩ ⟨some (.revMove .kIn .kAdjT .p1RevAdj1), v3, s3⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v4, h4⟩ := reaches_revMove (by decide : K.kIn ≠ K.kAdjT) .p1RevAdj1 v3 s3
  let s4 := Function.update (Function.update s3 .kIn []) .kAdjT ((s3 .kIn).reverse ++ s3 .kAdjT)
  have hs4_st : Reaches ⟨some (.ret .p1RevAdj1), v4, s4⟩ ⟨some (.revMove .kAdjT .kAdj .p1RevAdj2), v4, s4⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v5, h5⟩ := reaches_revMove (by decide : K.kAdjT ≠ K.kAdj) .p1RevAdj2 v4 s4
  let s5 := Function.update (Function.update s4 .kAdjT []) .kAdj ((s4 .kAdjT).reverse ++ s4 .kAdj)
  have hs5_eq : s5 = p1S5State δ input := by
    funext k; cases k <;> simp [s5, p1S5State, s4, s3, s2, s1, initStacks, num, den]
  have h5' : Reaches ⟨some (.revMove .kAdjT .kAdj .p1RevAdj2), v4, s4⟩
      ⟨some (.ret .p1RevAdj2), v5, p1S5State δ input⟩ ((s4 .kAdjT).length + 1) := by
    rw [← hs5_eq]; exact h5
  have hl3 : (s3 .kIn).length = input.1 * input.1 := by simp [s3, adjList_length]
  have hl4 : (s4 .kAdjT).length = input.1 * input.1 := by simp [s4, s3, s2, s1, initStacks, adjList_length]
  have ht1 := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
    (reaches_trans (reaches_trans (reaches_trans h1 hs1_st) h2) hs2_st) h3) hs3_st) h4) hs4_st) h5'
  exact ⟨v5, reaches_mono ht1 (by
    rw [hl3, hl4]
    exact p1A1_bound num den B input.1 (paramB_pos num den))⟩

private lemma reaches_phase1_paramsA2 (δ : Tolerance) (input : Input) (hn : 0 < input.1) (v5 : Reg) :
    let B := paramB δ.val.num.natAbs δ.val.den
    ∃ v', Reaches ⟨some (.ret .p1RevAdj2), v5, p1S5State δ input⟩
      ⟨some (.ret .p1ClrJ), v', p1S10State δ input⟩
      (5 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1) ^ 4 + 30) := by
  intro B
  let num := δ.val.num.natAbs
  let den := δ.val.den
  have hnum_pos : 0 < num := Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr δ.2))
  let s5c := p1S5State δ input
  have hs5_n_ne : (s5c .kN).head?.isSome = true := by
    simp only [s5c, p1S5State, uList]; cases h : input.1 with | zero => omega | succ k => simp [List.replicate_succ]
  have hs5_st : Reaches ⟨some (.ret .p1RevAdj2), v5, s5c⟩
      ⟨some (.copyU1 .kJ .kVal1 .p1DblDen1), { v5 with bit := true }, s5c⟩ 1 := by
    apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_peek]; simp [hs5_n_ne]
  obtain ⟨v6, h6⟩ := reaches_copyU (src := .kJ) (dst := .kVal1) (by decide) (by decide) (by decide)
    .p1DblDen1 { v5 with bit := true } s5c den rfl rfl
  let s6 := Function.update s5c .kVal1 (uList den ++ s5c .kVal1)
  have hs6_st : Reaches ⟨some (.ret .p1DblDen1), v6, s6⟩ ⟨some (.copyU1 .kJ .kVal1 .p1DblDen2), v6, s6⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v7, h7⟩ := reaches_copyU (src := .kJ) (dst := .kVal1) (by decide) (by decide) (by decide)
    .p1DblDen2 v6 s6 den (by simp [s6, s5c, p1S5State, den]) (by simp [s6, s5c, p1S5State])
  let s7 := Function.update s6 .kVal1 (uList den ++ s6 .kVal1)
  have hs7_v1 : s7 .kVal1 = uList (2 * den) := by
    simp only [s7, s6, s5c, p1S5State, Function.update_self, List.append_nil, uList, ← List.replicate_add]
    congr 1; omega
  have hs7_st : Reaches ⟨some (.ret .p1DblDen2), v7, s7⟩ ⟨some (.divUCmp1 .kVal1 .kI .kB .p1GotDiv), v7, s7⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v8, h8⟩ := reaches_divU (a := .kVal1) (b := .kI) (q := .kB) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) .p1GotDiv v7 s7 (2 * den) num hnum_pos
    hs7_v1 (by simp [s7, s6, s5c, p1S5State, num]) (by simp [s7, s6, s5c, p1S5State]) (by simp [s7, s6, s5c, p1S5State])
  let s8 := Function.update (Function.update s7 .kVal1 []) .kB (uList (2 * den / num) ++ s7 .kB)
  let s8' := Function.update s8 .kB (uList B)
  have hs8_st : Reaches ⟨some (.ret .p1GotDiv), v8, s8⟩ ⟨some (.clear .kI .p1ClrI), v8, s8'⟩ 1 := by
    apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_push, stepAux_goto]
    congr 2; funext j; by_cases hj : j = .kB
    · subst hj; simp [s8', s8, s7, s6, s5c, p1S5State, B, paramB, num, den, uList, List.replicate_succ]
    · simp [s8', hj]
  obtain ⟨v9, h9⟩ := reaches_clear .kI .p1ClrI v8 s8'
  let s9 := Function.update s8' .kI []
  have hs9_st : Reaches ⟨some (.ret .p1ClrI), v9, s9⟩ ⟨some (.clear .kJ .p1ClrJ), v9, s9⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v10, h10⟩ := reaches_clear .kJ .p1ClrJ v9 s9
  let s10 := Function.update s9 .kJ []
  have hs10_eq : s10 = p1S10State δ input := by
    funext k; cases k <;> simp [s10, p1S10State, s9, s8', s8, s7, s6, s5c, p1S5State, B]
  have h10' : Reaches ⟨some (.clear .kJ .p1ClrJ), v9, s9⟩ ⟨some (.ret .p1ClrJ), v10, p1S10State δ input⟩ ((s9 .kJ).length + 1) := by
    rw [← hs10_eq]; exact h10
  have hl8' : (s8' .kI).length = num := by simp [s8', s8, s7, s6, s5c, p1S5State, uList, num]
  have hl9 : (s9 .kJ).length = den := by simp [s9, s8', s8, s7, s6, s5c, p1S5State, uList, den]
  have ht2 := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
    (reaches_trans (reaches_trans (reaches_trans (reaches_trans hs5_st h6) hs6_st) h7) hs7_st) h8) hs8_st) h9) hs9_st) h10'
  exact ⟨v10, reaches_mono ht2 (by
    rw [hl8', hl9]
    exact p1A2_bound num den B input.1 (paramB_pos num den))⟩

private lemma reaches_phase1_paramsA (δ : Tolerance) (input : Input) (hn : 0 < input.1) :
    let B := paramB δ.val.num.natAbs δ.val.den
    ∃ v', Reaches ⟨some denseTM.main, initReg, initStacks (encodeInput δ input)⟩
      ⟨some (.ret .p1ClrJ), v', p1S10State δ input⟩
      (12 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1) ^ 4 + 70) := by
  intro B
  obtain ⟨v5, h1⟩ := reaches_phase1_paramsA1 δ input
  obtain ⟨v10, h2⟩ := reaches_phase1_paramsA2 δ input hn v5
  exact ⟨v10, reaches_mono (reaches_trans h1 h2) (by dsimp only [B]; omega)⟩

private def p1S17State (δ : Tolerance) (input : Input) : K → List Γ' :=
  let B := paramB δ.val.num.natAbs δ.val.den
  fun k => match k with
    | .kN => uList input.1 | .kAdj => adjList input.2 | .kB => uList B | .kVal2 => uList (B ^ 4) | _ => []

private lemma reaches_phase1_paramsB1 (δ : Tolerance) (input : Input) (v10 : Reg) :
    let B := paramB δ.val.num.natAbs δ.val.den
    ∃ v', Reaches ⟨some (.ret .p1ClrJ), v10, p1S10State δ input⟩
      ⟨some (.copyU1 .kVal2 .kSlen .p1AddS1), v', p1S17State δ input⟩
      (5 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1) ^ 4 + 30) := by
  intro B
  let num := δ.val.num.natAbs
  let den := δ.val.den
  let s10c := p1S10State δ input
  have hs10_st : Reaches ⟨some (.ret .p1ClrJ), v10, s10c⟩ ⟨some (.copyU1 .kB .kI .p1MulB), v10, s10c⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v11, h11⟩ := reaches_copyU (src := .kB) (dst := .kI) (by decide) (by decide) (by decide) .p1MulB v10 s10c B rfl rfl
  let s11 := Function.update s10c .kI (uList B ++ s10c .kI)
  have hs11_st : Reaches ⟨some (.ret .p1MulB), v11, s11⟩ ⟨some (.mulULoop .kB .kI .kVal1 .p1GotB2), v11, s11⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v12, h12⟩ := reaches_mulU (a := .kB) (b := .kI) (dst := .kVal1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) .p1GotB2 v11 s11 B B
    (by simp [s11, s10c, p1S10State, B]) (by simp [s11, s10c, p1S10State]) (by simp [s11, s10c, p1S10State]) (by simp [s11, s10c, p1S10State])
  let s12 := Function.update s11 .kVal1 (uList (B * B) ++ s11 .kVal1)
  have hs12_st : Reaches ⟨some (.ret .p1GotB2), v12, s12⟩ ⟨some (.clear .kI .p1ClrIB2), v12, s12⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v13, h13⟩ := reaches_clear .kI .p1ClrIB2 v12 s12
  let s13 := Function.update s12 .kI []
  let s13c : K → List Γ' := fun k => match k with
    | .kN => uList input.1 | .kAdj => adjList input.2 | .kB => uList B | .kVal1 => uList (B * B) | _ => []
  have hs13_eq : s13 = s13c := by
    funext k; cases k <;> simp [s13, s13c, s12, s11, s10c, p1S10State, B]
  have h13' : Reaches ⟨some (.clear .kI .p1ClrIB2), v12, s12⟩ ⟨some (.ret .p1ClrIB2), v13, s13c⟩ ((s12 .kI).length + 1) := by
    rw [← hs13_eq]; exact h13
  have hs13_st : Reaches ⟨some (.ret .p1ClrIB2), v13, s13c⟩ ⟨some (.copyU1 .kVal1 .kI .p1MulB2), v13, s13c⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v14, h14⟩ := reaches_copyU (src := .kVal1) (dst := .kI) (by decide) (by decide) (by decide) .p1MulB2 v13 s13c (B * B) rfl rfl
  let s14 := Function.update s13c .kI (uList (B * B) ++ s13c .kI)
  have hs14_st : Reaches ⟨some (.ret .p1MulB2), v14, s14⟩ ⟨some (.mulULoop .kVal1 .kI .kVal2 .p1GotB4), v14, s14⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v15, h15⟩ := reaches_mulU (a := .kVal1) (b := .kI) (dst := .kVal2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) .p1GotB4 v14 s14 (B * B) (B * B)
    (by simp [s14, s13c]) (by simp [s14, s13c]) (by simp [s14, s13c]) (by simp [s14, s13c])
  let s15 := Function.update s14 .kVal2 (uList (B * B * (B * B)) ++ s14 .kVal2)
  have hs15_st : Reaches ⟨some (.ret .p1GotB4), v15, s15⟩ ⟨some (.clear .kI .p1ClrIB4), v15, s15⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v16, h16⟩ := reaches_clear .kI .p1ClrIB4 v15 s15
  let s16 := Function.update s15 .kI []
  have hs16_st : Reaches ⟨some (.ret .p1ClrIB4), v16, s16⟩ ⟨some (.clear .kVal1 .p1ClrVal1), v16, s16⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v17, h17⟩ := reaches_clear .kVal1 .p1ClrVal1 v16 s16
  let s17 := Function.update s16 .kVal1 []
  have hs17_eq : s17 = p1S17State δ input := by
    have hB4 : B * B * (B * B) = B ^ 4 := by ring
    funext k; cases k <;> simp [s17, p1S17State, s16, s15, s14, s13c, hB4, B]
  have h17' : Reaches ⟨some (.clear .kVal1 .p1ClrVal1), v16, s16⟩ ⟨some (.ret .p1ClrVal1), v17, p1S17State δ input⟩ ((s16 .kVal1).length + 1) := by
    rw [← hs17_eq]; exact h17
  have hs17_st : Reaches ⟨some (.ret .p1ClrVal1), v17, p1S17State δ input⟩ ⟨some (.copyU1 .kVal2 .kSlen .p1AddS1), v17, p1S17State δ input⟩ 1 := by
    apply reaches_step; rfl
  have hl12 : (s12 .kI).length = B := by simp [s12, s11, s10c, p1S10State, uList]
  have hl15 : (s15 .kI).length = B * B := by simp [s15, s14, s13c, uList]
  have hl16 : (s16 .kVal1).length = B * B := by simp [s16, s15, s14, s13c, uList]
  have htB := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
    (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
    (reaches_trans (reaches_trans (reaches_trans
      hs10_st h11) hs11_st) h12) hs12_st) h13') hs13_st) h14) hs14_st) h15) hs15_st) h16) hs16_st) h17') hs17_st
  exact ⟨v17, reaches_mono htB (by
    rw [hl12, hl15, hl16]
    exact p1B1_bound num den B input.1 (paramB_pos num den))⟩

private lemma reaches_phase1_paramsB2 (δ : Tolerance) (input : Input) (v17 : Reg) :
    let B := paramB δ.val.num.natAbs δ.val.den
    ∃ v', Reaches ⟨some (.copyU1 .kVal2 .kSlen .p1AddS1), v17, p1S17State δ input⟩
      ⟨some .p1InitSG, v', p1MidState δ input⟩
      (3 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1) ^ 4 + 20) := by
  intro B
  let s := paramS B
  let num := δ.val.num.natAbs
  let den := δ.val.den
  let s17c := p1S17State δ input
  obtain ⟨v18, h18⟩ := reaches_copyU (src := .kVal2) (dst := .kSlen) (by decide) (by decide) (by decide) .p1AddS1 v17 s17c (B ^ 4) rfl rfl
  let s18 := Function.update s17c .kSlen (uList (B ^ 4) ++ s17c .kSlen)
  have hs18_st : Reaches ⟨some (.ret .p1AddS1), v18, s18⟩ ⟨some (.copyU1 .kVal2 .kSlen .p1AddS2), v18, s18⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v19, h19⟩ := reaches_copyU (src := .kVal2) (dst := .kSlen) (by decide) (by decide) (by decide) .p1AddS2 v18 s18 (B ^ 4)
    (by simp [s18, s17c, p1S17State, B]) (by simp [s18, s17c, p1S17State])
  let s19 := Function.update s18 .kSlen (uList (B ^ 4) ++ s18 .kSlen)
  have hs19_st : Reaches ⟨some (.ret .p1AddS2), v19, s19⟩ ⟨some (.copyU1 .kVal2 .kSlen .p1AddS3), v19, s19⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v20, h20⟩ := reaches_copyU (src := .kVal2) (dst := .kSlen) (by decide) (by decide) (by decide) .p1AddS3 v19 s19 (B ^ 4)
    (by simp [s19, s18, s17c, p1S17State, B]) (by simp [s19, s18, s17c, p1S17State])
  let s20 := Function.update s19 .kSlen (uList (B ^ 4) ++ s19 .kSlen)
  have hs20_st : Reaches ⟨some (.ret .p1AddS3), v20, s20⟩ ⟨some (.copyU1 .kVal2 .kSlen .p1AddS4), v20, s20⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v21, h21⟩ := reaches_copyU (src := .kVal2) (dst := .kSlen) (by decide) (by decide) (by decide) .p1AddS4 v20 s20 (B ^ 4)
    (by simp [s20, s19, s18, s17c, p1S17State, B]) (by simp [s20, s19, s18, s17c, p1S17State])
  let s21 := Function.update s20 .kSlen (uList (B ^ 4) ++ s20 .kSlen)
  have hs21_st : Reaches ⟨some (.ret .p1AddS4), v21, s21⟩ ⟨some (.clear .kVal2 .p1ClrVal2), v21, s21⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v22, h22⟩ := reaches_clear .kVal2 .p1ClrVal2 v21 s21
  let s22 := Function.update s21 .kVal2 []
  have hs22_eq : s22 = p1MidState δ input := by
    have hs21_sl : s21 .kSlen = uList s := by
      simp only [s21, s20, s19, s18, s17c, p1S17State, Function.update_self, List.append_nil, uList, ← List.replicate_add]
      congr 1; dsimp [s, paramS]; ring
    funext k; cases k
    case kSlen => simp only [s22, p1MidState, Function.update_of_ne (by decide : K.kSlen ≠ K.kVal2), hs21_sl, B, s]
    all_goals simp [s22, p1MidState, s21, s20, s19, s18, s17c, p1S17State, B]
  have hs22_st : Reaches ⟨some (.ret .p1ClrVal2), v22, s22⟩ ⟨some .p1InitSG, v22, p1MidState δ input⟩ 1 := by
    rw [← hs22_eq]; apply reaches_step; rfl
  have hl21 : (s21 .kVal2).length = B ^ 4 := by simp [s21, s20, s19, s18, s17c, p1S17State, uList, B]
  have htC := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
    (reaches_trans (reaches_trans (reaches_trans (reaches_trans
      h18 hs18_st) h19) hs19_st) h20) hs20_st) h21) hs21_st) h22) hs22_st
  exact ⟨v22, reaches_mono htC (by
    rw [hl21]
    exact p1B2_bound num den B input.1 (paramB_pos num den))⟩

private lemma reaches_phase1_paramsB (δ : Tolerance) (input : Input) (v10 : Reg) :
    let B := paramB δ.val.num.natAbs δ.val.den
    ∃ v', Reaches ⟨some (.ret .p1ClrJ), v10, p1S10State δ input⟩
      ⟨some .p1InitSG, v', p1MidState δ input⟩
      (8 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1) ^ 4 + 50) := by
  intro B
  obtain ⟨v17, h1⟩ := reaches_phase1_paramsB1 δ input v10
  obtain ⟨v22, h2⟩ := reaches_phase1_paramsB2 δ input v17
  exact ⟨v22, reaches_mono (reaches_trans h1 h2) (by dsimp only [B]; omega)⟩

private lemma reaches_phase1_params (δ : Tolerance) (input : Input) (hn : 0 < input.1) :
    let B := paramB δ.val.num.natAbs δ.val.den
    ∃ v', Reaches ⟨some denseTM.main, initReg, initStacks (encodeInput δ input)⟩
      ⟨some .p1InitSG, v', p1MidState δ input⟩
      (20 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1) ^ 4 + 120) := by
  intro B
  obtain ⟨v10, hA⟩ := reaches_phase1_paramsA δ input hn
  obtain ⟨v22, hB⟩ := reaches_phase1_paramsB δ input v10
  exact ⟨v22, reaches_mono (reaches_trans hA hB) (by dsimp only [B]; omega)⟩

private lemma reaches_phase1_pos (δ : Tolerance) (input : Input) (hn : 0 < input.1) :
    let B := paramB δ.val.num.natAbs δ.val.den
    let s := paramS B
    ∃ v', Reaches ⟨some denseTM.main, initReg, initStacks (encodeInput δ input)⟩
      ⟨some .p3Loop, v', p3State δ input (List.replicate s 0) (List.replicate s 0)
        (List.ofFn fun v : Fin input.1 => v.val) (cost input.2 1)⟩
      (70 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1) ^ 4 + 200) := by
  intro B s
  obtain ⟨v22, hparams⟩ := reaches_phase1_params δ input hn
  -- Initialize kS and kG to List.replicate s 0
  have hinitSG : ∀ (k a : ℕ) (v : Reg) (st : K → List Γ'),
      st .kSlen = uList k → st .kT1 = uList a → st .kS = List.replicate a .comma → st .kG = List.replicate a .comma →
      ∃ v', Reaches ⟨some .p1InitSG, v, st⟩
        ⟨some .p1InitPermLoop, v',
          Function.update (Function.update (Function.update (Function.update st .kT1 [])
            .kSlen (uList (k + a))) .kS (List.replicate (k + a) .comma)) .kG (List.replicate (k + a) .comma)⟩
        (2 * k + a + 3) := by
    intro k
    induction k with
    | zero =>
      intro a v st hSL hT1 hS hG
      have hst : Reaches ⟨some .p1InitSG, v, st⟩ ⟨some (.revMove .kT1 .kSlen .p1InitSGRest), { v with bit := false }, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hSL]
        simp [uList, update_self_list st .kSlen [] hSL]
      obtain ⟨v1', hmv⟩ := reaches_revMove (by decide : K.kT1 ≠ K.kSlen) .p1InitSGRest { v with bit := false } st
      let st1 := Function.update (Function.update st .kT1 []) .kSlen ((st .kT1).reverse ++ st .kSlen)
      have hseq : st1 = Function.update (Function.update (Function.update (Function.update st .kT1 [])
            .kSlen (uList (0 + a))) .kS (List.replicate (0 + a) .comma)) .kG (List.replicate (0 + a) .comma) := by
        funext j; by_cases hj1 : j = .kG
        · subst hj1; simp [st1, hG]
        · by_cases hj2 : j = .kS
          · subst hj2; simp [st1, hS]
          · by_cases hj3 : j = .kSlen
            · subst hj3; simp [st1, hT1, hSL, uList]
            · by_cases hj4 : j = .kT1
              · subst hj4; simp [st1]
              · simp [st1, hj1, hj2, hj3, hj4]
      have hret : Reaches ⟨some (.ret .p1InitSGRest), v1', st1⟩
          ⟨some .p1InitPermLoop, v1',
            Function.update (Function.update (Function.update (Function.update st .kT1 [])
              .kSlen (uList (0 + a))) .kS (List.replicate (0 + a) .comma)) .kG (List.replicate (0 + a) .comma)⟩ 1 := by
        rw [← hseq]; apply reaches_step; rfl
      have hlenT : (st .kT1).length = a := by simp [hT1, uList]
      exact ⟨v1', reaches_mono (reaches_trans (reaches_trans hst hmv) hret) (by omega)⟩
    | succ k ih =>
      intro a v st hSL hT1 hS hG
      let st1 := Function.update (Function.update (Function.update (Function.update st .kSlen (uList k))
        .kT1 (uList (a + 1))) .kS (List.replicate (a + 1) .comma)) .kG (List.replicate (a + 1) .comma)
      have hst : Reaches ⟨some .p1InitSG, v, st⟩ ⟨some .p1InitSG, { v with bit := true }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, stepAux_pop, hSL]
        simp [uList, List.replicate_succ, hT1, hS, hG, st1]
      obtain ⟨v', hr⟩ := ih (a + 1) { v with bit := true } st1 (by simp [st1]) (by simp [st1]) (by simp [st1]) (by simp [st1])
      have hseq :
          Function.update (Function.update (Function.update (Function.update st1 .kT1 [])
            .kSlen (uList (k + (a + 1)))) .kS (List.replicate (k + (a + 1)) .comma)) .kG (List.replicate (k + (a + 1)) .comma) =
          Function.update (Function.update (Function.update (Function.update st .kT1 [])
            .kSlen (uList (k + 1 + a))) .kS (List.replicate (k + 1 + a) .comma)) .kG (List.replicate (k + 1 + a) .comma) := by
        have hadd : k + (a + 1) = k + 1 + a := by omega
        rw [hadd]; funext j; by_cases hj1 : j = .kG
        · subst hj1; simp
        · by_cases hj2 : j = .kS
          · subst hj2; simp [hj1]
          · by_cases hj3 : j = .kSlen
            · subst hj3; simp [hj1, hj2]
            · by_cases hj4 : j = .kT1
              · subst hj4; simp [hj1, hj2, hj3]
              · simp [st1, hj1, hj2, hj3, hj4]
      rw [hseq] at hr
      exact ⟨v', reaches_mono (reaches_trans hst hr) (by omega)⟩
  obtain ⟨v23, h23⟩ := hinitSG s 0 v22 (p1MidState δ input) (by simp [p1MidState, B, s])
    (by simp [p1MidState, uList]) (by simp [p1MidState]) (by simp [p1MidState])
  let s23 := Function.update (Function.update (Function.update (Function.update (p1MidState δ input) .kT1 [])
    .kSlen (uList (s + 0))) .kS (List.replicate (s + 0) .comma)) .kG (List.replicate (s + 0) .comma)
  -- Initialize kBestPerm = [0, 1, ..., n-1]
  have hinitPerm : ∀ (d i : ℕ) (v : Reg) (st : K → List Γ'),
      i + d = input.1 → st .kN = uList input.1 → st .kI = uList i →
      st .kBestPerm = encList (List.range i) → st .kArrT = [] → st .kT1 = [] →
      ∃ v', Reaches ⟨some .p1InitPermLoop, v, st⟩
        ⟨some (.ccLoopX false), v',
          Function.update (Function.update st .kI []) .kBestPerm (encList (List.range input.1))⟩
        (d * (4 * (input.1 + 1) ^ 2 + 12) + 3 * input.1 + 6) := by
    intro d
    induction d with
    | zero =>
      intro i v st hid hN' hI' hBP _ hT1'
      have hi : i = input.1 := by omega
      subst hi
      have hst1 : Reaches ⟨some .p1InitPermLoop, v, st⟩ ⟨some (.cmpU1 .kI .kN .p1InitPermCmp), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1', hcmp, hcm⟩ := reaches_cmpU (a := .kI) (b := .kN) (by decide) (by decide) (by decide)
        .p1InitPermCmp v st input.1 input.1 hI' hN' hT1'
      have hst2 : Reaches ⟨some (.ret .p1InitPermCmp), v1', st⟩ ⟨some (.clear .kI .p1InitPermClrI), v1', st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
      obtain ⟨v2', hcl⟩ := reaches_clear .kI .p1InitPermClrI v1' st
      let st1 := Function.update st .kI []
      have hseq : st1 = Function.update (Function.update st .kI []) .kBestPerm (encList (List.range input.1)) := by
        funext j; by_cases hj : j = .kBestPerm
        · subst hj; simp [st1, hBP]
        · simp [st1, hj]
      have hst3 : Reaches ⟨some (.ret .p1InitPermClrI), v2', st1⟩
          ⟨some (.ccLoopX false), v2', Function.update (Function.update st .kI []) .kBestPerm (encList (List.range input.1))⟩ 1 := by
        rw [← hseq]; apply reaches_step; rfl
      have hlenI : (st .kI).length = input.1 := by simp [hI', uList]
      exact ⟨v2', reaches_mono (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) (reaches_trans hcl hst3)) (by omega)⟩
    | succ d ih =>
      intro i v st hid hN' hI' hBP hAT' hT1'
      have hi : i < input.1 := by omega
      have hst1 : Reaches ⟨some .p1InitPermLoop, v, st⟩ ⟨some (.cmpU1 .kI .kN .p1InitPermCmp), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1', hcmp, hcm⟩ := reaches_cmpU (a := .kI) (b := .kN) (by decide) (by decide) (by decide)
        .p1InitPermCmp v st i input.1 hI' hN' hT1'
      have hcmp_ne : (v1'.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hi]; rfl
      have hst2 : Reaches ⟨some (.ret .p1InitPermCmp), v1', st⟩ ⟨some (.appURev1 .kBestPerm .kI .p1InitPermApp), v1', st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
      obtain ⟨v2', happ⟩ := reaches_appendU (arr := .kBestPerm) (src := .kI) (by decide) (by decide) (by decide)
        (by decide) (by decide) .p1InitPermApp v1' st (List.range i) i hBP hI' hAT' hT1'
      let st1 := Function.update st .kBestPerm (encList (List.range i ++ [i]))
      have hst3 : Reaches ⟨some (.ret .p1InitPermApp), v2', st1⟩
          ⟨some .p1InitPermLoop, v2', Function.update st1 .kI (.blank :: st1 .kI)⟩ 1 := by
        apply reaches_step; rfl
      let st2 := Function.update st1 .kI (.blank :: st1 .kI)
      have hrange : List.range i ++ [i] = List.range (i + 1) := List.range_succ.symm
      obtain ⟨v3', hrec⟩ := ih (i + 1) v2' st2 (by omega)
        (by simp [st2, st1, hN']) (by simp [st2, st1, hI', uList, List.replicate_succ])
        (by simp [st2, st1, hrange]) (by simp [st2, st1, hAT']) (by simp [st2, st1, hT1'])
      have hseq : Function.update (Function.update st2 .kI []) .kBestPerm (encList (List.range input.1)) =
          Function.update (Function.update st .kI []) .kBestPerm (encList (List.range input.1)) := by
        funext j; by_cases hj1 : j = .kBestPerm
        · subst hj1; simp
        · by_cases hj2 : j = .kI
          · subst hj2; simp [hj1]
          · simp [st2, st1, hj1, hj2]
      rw [hseq] at hrec
      have hlen_r : (encList (List.range i)).length ≤ input.1 * (input.1 + 1) := by
        have h1' := encList_length_le (L := List.range i) (M := input.1) (fun x hx => by
          rw [List.mem_range] at hx; omega)
        simp only [List.length_range] at h1'; nlinarith
      have hmin_i : min i input.1 ≤ input.1 := min_le_right _ _
      exact ⟨v3', reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) (reaches_trans happ hst3)) hrec) (by nlinarith)⟩
  obtain ⟨v24, h24⟩ := hinitPerm input.1 0 v23 s23 (by omega) (by simp [s23, p1MidState])
    (by simp [s23, p1MidState, uList]) (by simp [s23, p1MidState, encList]) (by simp [s23, p1MidState]) (by simp [s23])
  let s24 := Function.update (Function.update s23 .kI []) .kBestPerm (encList (List.range input.1))
  have hrange_eq : List.range input.1 = List.ofFn (fun v : Fin input.1 => ((1 : Perm (Fin input.1)) v).val) := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  obtain ⟨v25, h25⟩ := reaches_computeCost false input.2 1 v24 s24
    (by simp [s24, hrange_eq]) (by simp [s24, s23, p1MidState]) (by simp [s24, s23, p1MidState])
    (by simp [s24, s23, p1MidState]) (by simp [s24]) (by simp [s24, s23, p1MidState])
    (by simp [s24, s23, p1MidState]) (by simp [s24, s23, p1MidState]) (by simp [s24, s23, p1MidState])
    (by simp [s24, s23, p1MidState]) (by simp [s24, s23]) (by simp [s24, s23, p1MidState])
  have henc0 : encList (List.replicate s 0) = List.replicate s .comma := by
    induction s with
    | zero => simp [encList]
    | succ m ihm =>
      simp only [encList, List.replicate_succ, List.flatMap_cons, uList, List.replicate_zero,
        List.nil_append, List.singleton_append]
      exact congrArg (Γ'.comma :: ·) ihm
  have hs25_eq : Function.update s24 .kBestCost (uList (cost input.2 1)) =
      p3State δ input (List.replicate s 0) (List.replicate s 0)
        (List.ofFn fun v : Fin input.1 => v.val) (cost input.2 1) := by
    funext k; cases k <;> simp [s24, s23, p1MidState, p3State, henc0, hrange_eq, B, s]
  simp only [Bool.false_eq_true, ↓reduceIte] at h25
  rw [hs25_eq] at h25
  exact ⟨v25, reaches_mono (reaches_trans (reaches_trans (reaches_trans hparams h23) h24) h25) (by
    let M := δ.val.num.natAbs + δ.val.den + B ^ 4 + input.1 + 1
    have hM1 : input.1 + 1 ≤ M := by omega
    have hM2 : B ^ 4 ≤ M := by omega
    have hs_eq : s = 4 * B ^ 4 := rfl
    have hpow4 : (input.1 + 1) ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hM1 4
    have hpow3 : input.1 * (4 * (input.1 + 1) ^ 2 + 12) + 3 * input.1 ≤ 20 * (input.1 + 1) ^ 4 := by
      have h24 : (input.1 + 1) ^ 2 ≤ (input.1 + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h14 : input.1 + 1 ≤ (input.1 + 1) ^ 4 := Nat.le_self_pow (by decide) _
      nlinarith
    have hMle4 : M ≤ M ^ 4 := Nat.le_self_pow (by decide) _
    change 20 * M ^ 4 + 120 + (2 * s + 0 + 3) +
        (input.1 * (4 * (input.1 + 1) ^ 2 + 12) + 3 * input.1 + 6) + (20 * (input.1 + 1) ^ 4 + 30) ≤
        70 * M ^ 4 + 200
    rw [hs_eq]; omega)⟩

/-! ### Section 6: Phase 2 (`greedyBuckets`, `bucketsToPerm`, `evalCand`) -/

private def pastScoreFrom {n : ℕ} (adj : Fin n → Fin n → Bool) (b : Fin n → ℕ) (u : Fin n) (β : ℕ) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, w =>
    (if hw : w < n then
      (if b ⟨w, hw⟩ ≤ β ∧ adj u ⟨w, hw⟩ = true then 1 else 0) +
      (if β < b ⟨w, hw⟩ ∧ adj ⟨w, hw⟩ u = true then 1 else 0)
    else 0) + pastScoreFrom adj b u β d (w + 1)

private lemma pastScoreFrom_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (b : Fin n → ℕ) (u : Fin n) (β : ℕ) :
    pastScoreFrom adj b u β u.val 0 = pastScore adj b u β := by
  have hgen : ∀ d k, k + d = u.val →
      pastScoreFrom adj b u β d k =
        ∑ w : Fin n, if k ≤ w.val ∧ w < u then
          (if b w ≤ β ∧ adj u w = true then 1 else 0) +
          (if β < b w ∧ adj w u = true then 1 else 0)
        else 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk; simp only [pastScoreFrom]
      symm; apply Finset.sum_eq_zero; intro w _
      rw [if_neg (by intro ⟨h1, h2⟩; have : w.val < u.val := h2; omega)]
    | succ d ih =>
      intro k hk
      have hkn : k < n := by have := u.isLt; omega
      have hku : (⟨k, hkn⟩ : Fin n) < u := by show k < u.val; omega
      simp only [pastScoreFrom, dif_pos hkn]
      rw [ih (k + 1) (by omega)]
      let w0 : Fin n := ⟨k, hkn⟩
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w0)]
      have h0 : (if k ≤ w0.val ∧ w0 < u then
            (if b w0 ≤ β ∧ adj u w0 = true then 1 else 0) +
            (if β < b w0 ∧ adj w0 u = true then 1 else 0) else 0) =
          (if b ⟨k, hkn⟩ ≤ β ∧ adj u ⟨k, hkn⟩ = true then 1 else 0) +
          (if β < b ⟨k, hkn⟩ ∧ adj ⟨k, hkn⟩ u = true then 1 else 0) := by
        rw [if_pos ⟨le_rfl, hku⟩]
      rw [h0]; congr 1
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w0)]
      have h0' : (if k + 1 ≤ w0.val ∧ w0 < u then
            (if b w0 ≤ β ∧ adj u w0 = true then 1 else 0) +
            (if β < b w0 ∧ adj w0 u = true then 1 else 0) else 0) = 0 := by
        rw [if_neg (by simp [w0])]
      rw [h0', Nat.zero_add]
      apply Finset.sum_congr rfl; intro w hw
      have hne : w.val ≠ k := fun h => (Finset.mem_erase.mp hw).1 (Fin.ext h)
      by_cases h1 : k ≤ w.val ∧ w < u
      · rw [if_pos ⟨by omega, h1.2⟩, if_pos h1]
      · rw [if_neg (by intro ⟨ha, hb⟩; exact h1 ⟨by omega, hb⟩), if_neg h1]
  rw [hgen u.val 0 (by omega)]
  unfold pastScore
  apply Finset.sum_congr rfl; intro w _; simp

private def empFutScoreFrom {n s : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (u : Fin n) (β : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, j =>
    (if hj : j < s then
      if u < S ⟨j, hj⟩ then
        (if g ⟨j, hj⟩ < β ∧ adj u (S ⟨j, hj⟩) = true then 1 else 0) +
        (if β ≤ g ⟨j, hj⟩ ∧ adj (S ⟨j, hj⟩) u = true then 1 else 0)
      else 0
    else 0) + empFutScoreFrom adj S g u β d (j + 1)

private lemma empFutScoreFrom_eq {n s : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (u : Fin n) (β : ℕ) :
    empFutScoreFrom adj S g u β s 0 = empFutScore adj S g u β := by
  have hgen : ∀ d k, k + d = s →
      empFutScoreFrom adj S g u β d k =
        ∑ j : Fin s, if k ≤ j.val then
          if u < S j then
            (if g j < β ∧ adj u (S j) = true then 1 else 0) +
            (if β ≤ g j ∧ adj (S j) u = true then 1 else 0)
          else 0
        else 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk; simp only [empFutScoreFrom]
      symm; apply Finset.sum_eq_zero; intro j _
      have := j.isLt; rw [if_neg (by omega)]
    | succ d ih =>
      intro k hk
      have hks : k < s := by omega
      simp only [empFutScoreFrom, dif_pos hks]
      rw [ih (k + 1) (by omega)]
      let j0 : Fin s := ⟨k, hks⟩
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
      have h0 : (if k ≤ j0.val then
            if u < S j0 then
              (if g j0 < β ∧ adj u (S j0) = true then 1 else 0) +
              (if β ≤ g j0 ∧ adj (S j0) u = true then 1 else 0)
            else 0 else 0) =
          (if u < S ⟨k, hks⟩ then
            (if g ⟨k, hks⟩ < β ∧ adj u (S ⟨k, hks⟩) = true then 1 else 0) +
            (if β ≤ g ⟨k, hks⟩ ∧ adj (S ⟨k, hks⟩) u = true then 1 else 0)
          else 0) := by rw [if_pos le_rfl]
      rw [h0]; congr 1
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
      have h0' : (if k + 1 ≤ j0.val then
            if u < S j0 then
              (if g j0 < β ∧ adj u (S j0) = true then 1 else 0) +
              (if β ≤ g j0 ∧ adj (S j0) u = true then 1 else 0)
            else 0 else 0) = 0 := by
        rw [if_neg (by simp [j0])]
      rw [h0', Nat.zero_add]
      apply Finset.sum_congr rfl; intro j hj
      have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_cases h1 : k ≤ j.val
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]
  rw [hgen s 0 (by omega)]
  unfold empFutScore
  apply Finset.sum_congr rfl; intro j _; simp

private lemma reaches_gbPastLoop {n B s : ℕ} (adj : Fin n → Fin n → Bool)
    (b : Fin n → ℕ) (hb : ∀ w : Fin n, b w < B) (u : Fin n) (β : ℕ)
    (d w acc : ℕ) (hwd : w + d = u.val) (v : Reg) (st : K → List Γ')
    (hN : st .kN = uList n) (hAdj : st .kAdj = adjList adj) (hSL : st .kSlen = uList s)
    (hBk : st .kBuckets = encList (List.ofFn (fun i : Fin u.val => b ⟨i.val, lt_trans i.isLt u.isLt⟩)))
    (hI : st .kI = uList u.val) (hJ : st .kJ = uList w) (hBeta : st .kBeta = uList β)
    (hSc : st .kCurSc = uList acc) (hV1 : st .kVal1 = [])
    (hAT : st .kAdjT = []) (hArT : st .kArrT = []) (hT1 : st .kT1 = []) (hT2 : st .kT2 = []) :
    ∃ v', Reaches ⟨some .gbPastLoop, v, st⟩
      ⟨some .gbFutLoop, v',
        Function.update (Function.update st .kJ []) .kCurSc (uList (acc + s * pastScoreFrom adj b u β d w))⟩
      (d * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) + 3 * n + 10) := by
  let L := List.ofFn (fun i : Fin u.val => b ⟨i.val, lt_trans i.isLt u.isLt⟩)
  have hLlen : L.length = u.val := by simp [L]
  have hLenc : (encList L).length ≤ n * (B + 1) := by
    have h1 := encList_length_le (L := L) (M := B) (fun x hx => by
      simp only [L, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact le_of_lt (hb _))
    have hu : u.val ≤ n := le_of_lt u.isLt
    rw [hLlen] at h1; nlinarith
  induction d generalizing w acc v st with
  | zero =>
    have hw : w = u.val := by omega
    subst w
    have hst1 : Reaches ⟨some .gbPastLoop, v, st⟩ ⟨some (.cmpU1 .kJ .kI .gbPastCmpW), v, st⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kJ) (b := .kI) (by decide) (by decide) (by decide)
      .gbPastCmpW v st u.val u.val hJ hI hT1
    have hst2 : Reaches ⟨some (.ret .gbPastCmpW), v1, st⟩ ⟨some (.clear .kJ .gbPastDone), v1, st⟩ 1 := by
      apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
    obtain ⟨v2, hcl⟩ := reaches_clear .kJ .gbPastDone v1 st
    let st1 := Function.update st .kJ []
    have hseq : st1 = Function.update (Function.update st .kJ []) .kCurSc (uList (acc + s * pastScoreFrom adj b u β 0 u.val)) := by
      funext j; by_cases hj : j = .kCurSc
      · subst hj; simp [st1, hSc, pastScoreFrom]
      · simp [st1, hj]
    have hst3 : Reaches ⟨some (.ret .gbPastDone), v2, st1⟩
        ⟨some .gbFutLoop, v2, Function.update (Function.update st .kJ []) .kCurSc
          (uList (acc + s * pastScoreFrom adj b u β 0 u.val))⟩ 1 := by
      rw [← hseq]; apply reaches_step; rfl
    have hlenJ : (st .kJ).length ≤ n := by rw [hJ, uList, List.length_replicate]; exact le_of_lt u.isLt
    have hminU : min u.val u.val ≤ n := by rw [min_self]; exact le_of_lt u.isLt
    exact ⟨v2, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) (reaches_trans hcl hst3)) (by omega)⟩
  | succ d ih =>
    have hwu : w < u.val := by omega
    have hwn : w < n := lt_trans hwu u.isLt
    let wf : Fin n := ⟨w, hwn⟩
    have hst1 : Reaches ⟨some .gbPastLoop, v, st⟩ ⟨some (.cmpU1 .kJ .kI .gbPastCmpW), v, st⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kJ) (b := .kI) (by decide) (by decide) (by decide)
      .gbPastCmpW v st w u.val hJ hI hT1
    have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hwu]; rfl
    have hst2 : Reaches ⟨some (.ret .gbPastCmpW), v1, st⟩ ⟨some (.getListIdx .kBuckets .kJ .kVal1 .gbPastGotBW), v1, st⟩ 1 := by
      apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
    obtain ⟨v2, hgl⟩ := reaches_getList (arr := .kBuckets) (idx := .kJ) (dst := .kVal1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      .gbPastGotBW v1 st L w (by omega) hBk hJ hV1 hArT hT1
    have hLw : L[w]'(by omega) = b wf := by simp [L, wf]
    let st1 := Function.update st .kVal1 (uList (b wf))
    rw [hLw] at hgl
    have hst3 : Reaches ⟨some (.ret .gbPastGotBW), v2, st1⟩ ⟨some (.cmpU1 .kBeta .kVal1 .gbPastCmpBW), v2, st1⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v3, hcmpB, hcmB⟩ := reaches_cmpU (a := .kBeta) (b := .kVal1) (by decide) (by decide) (by decide)
      .gbPastCmpBW v2 st1 β (b wf) (by simp [st1, hBeta]) (by simp [st1]) (by simp [st1, hT1])
    let hit : Bool := if β < b wf then adj wf u else adj u wf
    have hadj_step : ∃ v4, v4.bit = hit ∧
        Reaches ⟨some (.ret .gbPastCmpBW), v3, st1⟩ ⟨some (.ret .gbPastAdj), v4, st1⟩
          (6 * (n + 1) ^ 2 + 11) := by
      by_cases hlt : β < b wf
      · have hclt : (v3.cmp == .lt) = true := by rw [hcmpB, Nat.compare_eq_lt.mpr hlt]; rfl
        have hst4 : Reaches ⟨some (.ret .gbPastCmpBW), v3, st1⟩ ⟨some (.getAdjRow .kJ .kI .gbPastAdj), v3, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hclt]; rfl
        obtain ⟨v4, _, hbit, hadj⟩ := reaches_getAdj (row := .kJ) (col := .kI) (by decide) (by decide) (by decide)
          .gbPastAdj v3 st1 adj wf u (by simp [st1, hN]) (by simp [st1, hAdj]) (by simp [st1, hAT])
          (by simp [st1, hJ, wf]) (by simp [st1, hI]) (by simp [st1, hT1]) (by simp [st1, hT2])
        exact ⟨v4, by simp [hit, hlt, hbit], reaches_mono (reaches_trans hst4 hadj) (by omega)⟩
      · have hcnlt : (v3.cmp == .lt) = false := by
          rw [hcmpB]
          have hge : b wf ≤ β := not_lt.mp hlt
          rcases lt_or_eq_of_le hge with hgt | heq
          · rw [Nat.compare_eq_gt.mpr hgt]; rfl
          · rw [heq, Nat.compare_eq_eq.mpr rfl]; rfl
        have hst4 : Reaches ⟨some (.ret .gbPastCmpBW), v3, st1⟩ ⟨some (.getAdjRow .kI .kJ .gbPastAdj), v3, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcnlt]; rfl
        obtain ⟨v4, _, hbit, hadj⟩ := reaches_getAdj (row := .kI) (col := .kJ) (by decide) (by decide) (by decide)
          .gbPastAdj v3 st1 adj u wf (by simp [st1, hN]) (by simp [st1, hAdj]) (by simp [st1, hAT])
          (by simp [st1, hI]) (by simp [st1, hJ, wf]) (by simp [st1, hT1]) (by simp [st1, hT2])
        exact ⟨v4, by simp [hit, hlt, hbit], reaches_mono (reaches_trans hst4 hadj) (by omega)⟩
    obtain ⟨v4, hbit4, hadj4⟩ := hadj_step
    let delta : ℕ := if hit then 1 else 0
    have hdelta_eq : delta = (if b wf ≤ β ∧ adj u wf = true then 1 else 0) +
        (if β < b wf ∧ adj wf u = true then 1 else 0) := by
      dsimp only [delta, hit]
      by_cases hlt : β < b wf
      · have hle : ¬ b wf ≤ β := not_le.mpr hlt
        by_cases ha : adj wf u = true <;> simp [hlt, hle, ha]
      · have hle : b wf ≤ β := not_lt.mp hlt
        by_cases ha : adj u wf = true <;> simp [hlt, hle, ha]
    let st2 := Function.update st1 .kCurSc (uList (acc + s * delta))
    have hadd_step : ∃ v5, Reaches ⟨some (.ret .gbPastAdj), v4, st1⟩
        ⟨some (.clear .kVal1 .gbPastClrV1), v5, st2⟩ (2 * s + 4) := by
      cases hh : hit
      · have hseq2 : st1 = st2 := by
          funext j; by_cases hj : j = .kCurSc
          · subst hj; simp [st2, st1, delta, hh, hSc]
          · simp [st2, hj]
        refine ⟨v4, ?_⟩
        apply reaches_mono (reaches_step ?_) (by omega)
        rw [← hseq2, step_some, denseProg, retStmt, stepAux_branch, hbit4, hh]; rfl
      · have hst5 : Reaches ⟨some (.ret .gbPastAdj), v4, st1⟩ ⟨some (.copyU1 .kSlen .kCurSc .gbPastAddS), v4, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hbit4, hh]; rfl
        obtain ⟨v5, hcp⟩ := reaches_copyU (src := .kSlen) (dst := .kCurSc) (by decide) (by decide) (by decide)
          .gbPastAddS v4 st1 s (by simp [st1, hSL]) (by simp [st1, hT1])
        have hseq2 : Function.update st1 .kCurSc (uList s ++ st1 .kCurSc) = st2 := by
          funext j; by_cases hj : j = .kCurSc
          · subst hj
            have h1 : st1 .kCurSc = uList acc := by simp [st1, hSc]
            simp only [st2, Function.update_self, h1, delta, hh, ↓reduceIte, Nat.mul_one, uList, ← List.replicate_add]
            congr 1; omega
          · simp [st2, hj]
        rw [hseq2] at hcp
        have hst6 : Reaches ⟨some (.ret .gbPastAddS), v5, st2⟩ ⟨some (.clear .kVal1 .gbPastClrV1), v5, st2⟩ 1 := by
          apply reaches_step; rfl
        exact ⟨v5, reaches_mono (reaches_trans (reaches_trans hst5 hcp) hst6) (by omega)⟩
    obtain ⟨v5, hadd5⟩ := hadd_step
    obtain ⟨v6, hcl6⟩ := reaches_clear .kVal1 .gbPastClrV1 v5 st2
    let st3 := Function.update st2 .kVal1 []
    have hst7 : Reaches ⟨some (.ret .gbPastClrV1), v6, st3⟩
        ⟨some .gbPastLoop, v6, Function.update st3 .kJ (.blank :: st3 .kJ)⟩ 1 := by
      apply reaches_step; rfl
    let st4 := Function.update (Function.update st .kCurSc (uList (acc + s * delta))) .kJ (uList (w + 1))
    have hseq4 : Function.update st3 .kJ (.blank :: st3 .kJ) = st4 := by
      funext j; by_cases hj1 : j = .kJ
      · subst hj1; simp [st4, st3, st2, st1, hJ, uList, List.replicate_succ]
      · by_cases hj2 : j = .kCurSc
        · subst hj2; simp [st4, st3, st2, hj1]
        · by_cases hj3 : j = .kVal1
          · subst hj3; simp [st4, st3, hj1, hj2, hV1]
          · simp [st4, st3, st2, st1, hj1, hj2, hj3]
    rw [hseq4] at hst7
    obtain ⟨v7, hrec⟩ := ih (w + 1) (acc + s * delta) (by omega) v6 st4
      (by simp [st4, hN]) (by simp [st4, hAdj]) (by simp [st4, hSL]) (by simp [st4, hBk])
      (by simp [st4, hI]) (by simp [st4]) (by simp [st4, hBeta]) (by simp [st4])
      (by simp [st4, hV1]) (by simp [st4, hAT]) (by simp [st4, hArT]) (by simp [st4, hT1]) (by simp [st4, hT2])
    have hsc_eq : acc + s * delta + s * pastScoreFrom adj b u β d (w + 1) =
        acc + s * pastScoreFrom adj b u β (d + 1) w := by
      simp only [pastScoreFrom, dif_pos hwn, ← hdelta_eq, wf]; ring
    have hseq_end :
        Function.update (Function.update st4 .kJ []) .kCurSc (uList (acc + s * delta + s * pastScoreFrom adj b u β d (w + 1))) =
        Function.update (Function.update st .kJ []) .kCurSc (uList (acc + s * pastScoreFrom adj b u β (d + 1) w)) := by
      rw [hsc_eq]
      funext j; by_cases hj1 : j = .kCurSc
      · subst hj1; simp
      · by_cases hj2 : j = .kJ
        · subst hj2; simp [hj1]
        · simp [st4, hj1, hj2]
    rw [hseq_end] at hrec
    have hlenV1 : (st2 .kVal1).length ≤ B := by
      have : st2 .kVal1 = uList (b wf) := by simp [st2, st1]
      rw [this, uList, List.length_replicate]; exact le_of_lt (hb wf)
    have hminW : min w u.val ≤ n := le_trans (min_le_right _ _) (le_of_lt u.isLt)
    have hminB : min β (b wf) ≤ B := le_trans (min_le_right _ _) (le_of_lt (hb wf))
    have hw_le : w ≤ n := le_of_lt hwn
    have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
      (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hgl) hst3) hcmB)
      hadj4) hadd5) hcl6) hst7) hrec
    exact ⟨v7, reaches_mono htot (by
      have hL2 : 2 * (encList L).length ≤ 2 * n * (B + 1) := by nlinarith
      have hsq : 6 * (n + 1) ^ 2 = 6 * n * n + 12 * n + 6 := by ring
      have : (d + 1) * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) =
          d * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
          (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) := by ring
      omega)⟩

private lemma reaches_gbFutLoop {n B s : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (hg : ∀ j : Fin s, g j < B) (u : Fin n) (β : ℕ)
    (d j acc : ℕ) (hjd : j + d = s) (v : Reg) (st : K → List Γ')
    (hN : st .kN = uList n) (hAdj : st .kAdj = adjList adj) (hSL : st .kSlen = uList s)
    (hS : st .kS = encList (List.ofFn (fun i : Fin s => (S i).val)))
    (hG : st .kG = encList (List.ofFn g))
    (hI : st .kI = uList u.val) (hJ : st .kJ = uList j) (hBeta : st .kBeta = uList β)
    (hSc : st .kCurSc = uList acc) (hV1 : st .kVal1 = []) (hV2 : st .kVal2 = [])
    (hAT : st .kAdjT = []) (hArT : st .kArrT = []) (hT1 : st .kT1 = []) (hT2 : st .kT2 = []) :
    ∃ v', Reaches ⟨some .gbFutLoop, v, st⟩
      ⟨some (.ret .gbFutDone), v',
        Function.update (Function.update st .kJ []) .kCurSc (uList (acc + n * empFutScoreFrom adj S g u β d j))⟩
      (d * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) + 3 * s + 10) := by
  let LS := List.ofFn (fun i : Fin s => (S i).val)
  let LG := List.ofFn g
  have hLSlen : LS.length = s := by simp [LS]
  have hLGlen : LG.length = s := by simp [LG]
  have hLSenc : (encList LS).length ≤ s * (n + 1) := by
    have h1 := encList_length_le (L := LS) (M := n) (fun x hx => by
      simp only [LS, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact le_of_lt (S i).isLt)
    simpa [hLSlen] using h1
  have hLGenc : (encList LG).length ≤ s * (B + 1) := by
    have h1 := encList_length_le (L := LG) (M := B) (fun x hx => by
      simp only [LG, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact le_of_lt (hg i))
    simpa [hLGlen] using h1
  induction d generalizing j acc v st with
  | zero =>
    have hj : j = s := by omega
    subst j
    have hst1 : Reaches ⟨some .gbFutLoop, v, st⟩ ⟨some (.cmpU1 .kJ .kSlen .gbFutCmpJ), v, st⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kJ) (b := .kSlen) (by decide) (by decide) (by decide)
      .gbFutCmpJ v st s s hJ hSL hT1
    have hst2 : Reaches ⟨some (.ret .gbFutCmpJ), v1, st⟩ ⟨some (.clear .kJ .gbFutDone), v1, st⟩ 1 := by
      apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
    obtain ⟨v2, hcl⟩ := reaches_clear .kJ .gbFutDone v1 st
    have hseq : Function.update st .kJ [] =
        Function.update (Function.update st .kJ []) .kCurSc (uList (acc + n * empFutScoreFrom adj S g u β 0 s)) := by
      funext k; by_cases hk : k = .kCurSc
      · subst hk; simp [hSc, empFutScoreFrom]
      · simp [hk]
    rw [hseq] at hcl
    have hlenJ : (st .kJ).length = s := by simp [hJ, uList]
    exact ⟨v2, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hcl) (by omega)⟩
  | succ d ih =>
    have hjs : j < s := by omega
    let jf : Fin s := ⟨j, hjs⟩
    have hst1 : Reaches ⟨some .gbFutLoop, v, st⟩ ⟨some (.cmpU1 .kJ .kSlen .gbFutCmpJ), v, st⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kJ) (b := .kSlen) (by decide) (by decide) (by decide)
      .gbFutCmpJ v st j s hJ hSL hT1
    have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hjs]; rfl
    have hst2 : Reaches ⟨some (.ret .gbFutCmpJ), v1, st⟩ ⟨some (.getListIdx .kS .kJ .kVal1 .gbFutGotS), v1, st⟩ 1 := by
      apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
    obtain ⟨v2, hgl1⟩ := reaches_getList (arr := .kS) (idx := .kJ) (dst := .kVal1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      .gbFutGotS v1 st LS j (by omega) hS hJ hV1 hArT hT1
    have hLSj : LS[j]'(by omega) = (S jf).val := by simp [LS, jf]
    rw [hLSj] at hgl1
    let st1 := Function.update st .kVal1 (uList (S jf).val)
    have hst3 : Reaches ⟨some (.ret .gbFutGotS), v2, st1⟩ ⟨some (.cmpU1 .kI .kVal1 .gbFutCmpUS), v2, st1⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v3, hcmpUS, hcmUS⟩ := reaches_cmpU (a := .kI) (b := .kVal1) (by decide) (by decide) (by decide)
      .gbFutCmpUS v2 st1 u.val (S jf).val (by simp [st1, hI]) (by simp [st1]) (by simp [st1, hT1])
    let delta : ℕ :=
      if u < S jf then
        (if g jf < β ∧ adj u (S jf) = true then 1 else 0) +
        (if β ≤ g jf ∧ adj (S jf) u = true then 1 else 0)
      else 0
    let st_mid := Function.update st1 .kCurSc (uList (acc + n * delta))
    have hbranch : ∃ v5, Reaches ⟨some (.ret .gbFutCmpUS), v3, st1⟩
        ⟨some (.clear .kVal1 .gbFutClrV1), v5, st_mid⟩
        (2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 2 * n + 4 * B + 30) := by
      by_cases huS : u < S jf
      · have hclt : (v3.cmp == .lt) = true := by rw [hcmpUS, Nat.compare_eq_lt.mpr huS]; rfl
        have hst4 : Reaches ⟨some (.ret .gbFutCmpUS), v3, st1⟩ ⟨some (.getListIdx .kG .kJ .kVal2 .gbFutGotG), v3, st1⟩ 1 := by
          apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hclt]; rfl
        obtain ⟨v4, hgl2⟩ := reaches_getList (arr := .kG) (idx := .kJ) (dst := .kVal2)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          .gbFutGotG v3 st1 LG j (by omega) (by simp [st1, hG, LG]) (by simp [st1, hJ]) (by simp [st1, hV2])
          (by simp [st1, hArT]) (by simp [st1, hT1])
        have hLGj : LG[j]'(by omega) = g jf := by simp [LG, jf]
        rw [hLGj] at hgl2
        let st2 := Function.update st1 .kVal2 (uList (g jf))
        have hst5 : Reaches ⟨some (.ret .gbFutGotG), v4, st2⟩ ⟨some (.cmpU1 .kVal2 .kBeta .gbFutCmpGB), v4, st2⟩ 1 := by
          apply reaches_step; rfl
        obtain ⟨v5, hcmpGB, hcmGB⟩ := reaches_cmpU (a := .kVal2) (b := .kBeta) (by decide) (by decide) (by decide)
          .gbFutCmpGB v4 st2 (g jf) β (by simp [st2]) (by simp [st2, st1, hBeta]) (by simp [st2, st1, hT1])
        let hit : Bool := if g jf < β then adj u (S jf) else adj (S jf) u
        have hadj_st : ∃ v6, v6.bit = hit ∧
            Reaches ⟨some (.ret .gbFutCmpGB), v5, st2⟩ ⟨some (.ret .gbFutAdj), v6, st2⟩
              (6 * (n + 1) ^ 2 + 11) := by
          by_cases hltg : g jf < β
          · have hcg : (v5.cmp == .lt) = true := by rw [hcmpGB, Nat.compare_eq_lt.mpr hltg]; rfl
            have hst6 : Reaches ⟨some (.ret .gbFutCmpGB), v5, st2⟩ ⟨some (.getAdjRow .kI .kVal1 .gbFutAdj), v5, st2⟩ 1 := by
              apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcg]; rfl
            obtain ⟨v6, _, hbit, hadj⟩ := reaches_getAdj (row := .kI) (col := .kVal1) (by decide) (by decide) (by decide)
              .gbFutAdj v5 st2 adj u (S jf) (by simp [st2, st1, hN]) (by simp [st2, st1, hAdj]) (by simp [st2, st1, hAT])
              (by simp [st2, st1, hI]) (by simp [st2, st1]) (by simp [st2, st1, hT1]) (by simp [st2, st1, hT2])
            exact ⟨v6, by simp [hit, hltg, hbit], reaches_mono (reaches_trans hst6 hadj) (by omega)⟩
          · have hcg : (v5.cmp == .lt) = false := by
              rw [hcmpGB]
              have hge : β ≤ g jf := not_lt.mp hltg
              rcases lt_or_eq_of_le hge with hgt | heq
              · rw [Nat.compare_eq_gt.mpr hgt]; rfl
              · rw [heq, Nat.compare_eq_eq.mpr rfl]; rfl
            have hst6 : Reaches ⟨some (.ret .gbFutCmpGB), v5, st2⟩ ⟨some (.getAdjRow .kVal1 .kI .gbFutAdj), v5, st2⟩ 1 := by
              apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcg]; rfl
            obtain ⟨v6, _, hbit, hadj⟩ := reaches_getAdj (row := .kVal1) (col := .kI) (by decide) (by decide) (by decide)
              .gbFutAdj v5 st2 adj (S jf) u (by simp [st2, st1, hN]) (by simp [st2, st1, hAdj]) (by simp [st2, st1, hAT])
              (by simp [st2, st1]) (by simp [st2, st1, hI]) (by simp [st2, st1, hT1]) (by simp [st2, st1, hT2])
            exact ⟨v6, by simp [hit, hltg, hbit], reaches_mono (reaches_trans hst6 hadj) (by omega)⟩
        obtain ⟨v6, hbit6, hadj6⟩ := hadj_st
        have hdelta_hit : delta = if hit then 1 else 0 := by
          dsimp only [delta, hit]; rw [if_pos huS]
          by_cases hltg : g jf < β
          · have hle : ¬ β ≤ g jf := not_le.mpr hltg
            by_cases ha : adj u (S jf) = true <;> simp [hltg, hle, ha]
          · have hle : β ≤ g jf := not_lt.mp hltg
            by_cases ha : adj (S jf) u = true <;> simp [hltg, hle, ha]
        let st3 := Function.update st2 .kCurSc (uList (acc + n * delta))
        have hadd_st : ∃ v7, Reaches ⟨some (.ret .gbFutAdj), v6, st2⟩
            ⟨some (.clear .kVal2 .gbFutClrV2), v7, st3⟩ (2 * n + 4) := by
          cases hh : hit
          · have hseq3 : st2 = st3 := by
              funext k; by_cases hk : k = .kCurSc
              · subst hk; simp [st3, st2, st1, hdelta_hit, hh, hSc]
              · simp [st3, hk]
            refine ⟨v6, ?_⟩
            apply reaches_mono (reaches_step ?_) (by omega)
            rw [← hseq3, step_some, denseProg, retStmt, stepAux_branch, hbit6, hh]; rfl
          · have hst7 : Reaches ⟨some (.ret .gbFutAdj), v6, st2⟩ ⟨some (.copyU1 .kN .kCurSc .gbFutAddN), v6, st2⟩ 1 := by
              apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hbit6, hh]; rfl
            obtain ⟨v7, hcp⟩ := reaches_copyU (src := .kN) (dst := .kCurSc) (by decide) (by decide) (by decide)
              .gbFutAddN v6 st2 n (by simp [st2, st1, hN]) (by simp [st2, st1, hT1])
            have hseq3 : Function.update st2 .kCurSc (uList n ++ st2 .kCurSc) = st3 := by
              funext k; by_cases hk : k = .kCurSc
              · subst hk
                have h1 : st2 .kCurSc = uList acc := by simp [st2, st1, hSc]
                simp only [st3, Function.update_self, h1, hdelta_hit, hh, ↓reduceIte, Nat.mul_one, uList, ← List.replicate_add]
                congr 1; omega
              · simp [st3, hk]
            rw [hseq3] at hcp
            have hst8 : Reaches ⟨some (.ret .gbFutAddN), v7, st3⟩ ⟨some (.clear .kVal2 .gbFutClrV2), v7, st3⟩ 1 := by
              apply reaches_step; rfl
            exact ⟨v7, reaches_mono (reaches_trans (reaches_trans hst7 hcp) hst8) (by omega)⟩
        obtain ⟨v7, hadd7⟩ := hadd_st
        obtain ⟨v8, hcl8⟩ := reaches_clear .kVal2 .gbFutClrV2 v7 st3
        let st4 := Function.update st3 .kVal2 []
        have hseq4 : st4 = st_mid := by
          funext k; by_cases hk1 : k = .kCurSc
          · subst hk1; simp [st4, st3, st_mid]
          · by_cases hk2 : k = .kVal2
            · subst hk2; simp [st4, st_mid, st1, hV2]
            · simp [st4, st3, st2, st_mid, hk1, hk2]
        have hst9 : Reaches ⟨some (.ret .gbFutClrV2), v8, st4⟩ ⟨some (.clear .kVal1 .gbFutClrV1), v8, st_mid⟩ 1 := by
          rw [← hseq4]; apply reaches_step; rfl
        have hlenV2 : (st3 .kVal2).length ≤ B := by
          have : st3 .kVal2 = uList (g jf) := by simp [st3, st2]
          rw [this]; simp [uList]; exact le_of_lt (hg jf)
        have hminGB : min (g jf) β ≤ B := le_trans (min_le_left _ _) (le_of_lt (hg jf))
        have htotB := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
          (reaches_trans (reaches_trans hst4 hgl2) hst5) hcmGB) hadj6) hadd7) hcl8) hst9
        exact ⟨v8, reaches_mono htotB (by nlinarith)⟩
      · have hcnlt : (v3.cmp == .lt) = false := by
          rw [hcmpUS]
          have hge : (S jf).val ≤ u.val := not_lt.mp huS
          rcases lt_or_eq_of_le hge with hgt | heq
          · rw [Nat.compare_eq_gt.mpr hgt]; rfl
          · rw [heq, Nat.compare_eq_eq.mpr rfl]; rfl
        have hseq_m : st1 = st_mid := by
          funext k; by_cases hk : k = .kCurSc
          · subst hk; simp [st_mid, st1, delta, huS, hSc]
          · simp [st_mid, hk]
        refine ⟨v3, ?_⟩
        apply reaches_mono (reaches_step ?_) (by omega)
        rw [← hseq_m, step_some, denseProg, retStmt, stepAux_branch, hcnlt]; rfl
    obtain ⟨v5, hbr⟩ := hbranch
    obtain ⟨v6, hcl6⟩ := reaches_clear .kVal1 .gbFutClrV1 v5 st_mid
    let st_c := Function.update st_mid .kVal1 []
    let st_next := Function.update (Function.update st .kCurSc (uList (acc + n * delta))) .kJ (uList (j + 1))
    have hseq_next : Function.update st_c .kJ (.blank :: st_c .kJ) = st_next := by
      funext k; by_cases hk1 : k = .kJ
      · subst hk1; simp [st_next, st_c, st_mid, st1, hJ, uList, List.replicate_succ]
      · by_cases hk2 : k = .kCurSc
        · subst hk2; simp [st_next, st_c, st_mid, hk1]
        · by_cases hk3 : k = .kVal1
          · subst hk3; simp [st_next, st_c, hk1, hk2, hV1]
          · simp [st_next, st_c, st_mid, st1, hk1, hk2, hk3]
    have hst_n : Reaches ⟨some (.ret .gbFutClrV1), v6, st_c⟩ ⟨some .gbFutLoop, v6, st_next⟩ 1 := by
      rw [← hseq_next]; apply reaches_step; rfl
    obtain ⟨v7, hrec⟩ := ih (j + 1) (acc + n * delta) (by omega) v6 st_next
      (by simp [st_next, hN]) (by simp [st_next, hAdj]) (by simp [st_next, hSL])
      (by simp [st_next, hS]) (by simp [st_next, hG]) (by simp [st_next, hI])
      (by simp [st_next]) (by simp [st_next, hBeta]) (by simp [st_next])
      (by simp [st_next, hV1]) (by simp [st_next, hV2]) (by simp [st_next, hAT])
      (by simp [st_next, hArT]) (by simp [st_next, hT1]) (by simp [st_next, hT2])
    have hsc_eq : acc + n * delta + n * empFutScoreFrom adj S g u β d (j + 1) =
        acc + n * empFutScoreFrom adj S g u β (d + 1) j := by
      simp only [empFutScoreFrom, dif_pos hjs, delta, jf]; ring
    have hseq_end :
        Function.update (Function.update st_next .kJ []) .kCurSc
          (uList (acc + n * delta + n * empFutScoreFrom adj S g u β d (j + 1))) =
        Function.update (Function.update st .kJ []) .kCurSc
          (uList (acc + n * empFutScoreFrom adj S g u β (d + 1) j)) := by
      rw [hsc_eq]
      funext k; by_cases hk1 : k = .kCurSc
      · subst hk1; simp
      · by_cases hk2 : k = .kJ
        · subst hk2; simp [hk1]
        · simp [st_next, hk1, hk2]
    rw [hseq_end] at hrec
    have hlenV1 : (st_mid .kVal1).length ≤ n := by
      have : st_mid .kVal1 = uList (S jf).val := by simp [st_mid, st1]
      rw [this, uList, List.length_replicate]; exact le_of_lt (S jf).isLt
    have hminJ : min j s ≤ s := min_le_right _ _
    have hminU : min u.val (S jf).val ≤ n := le_trans (min_le_left _ _) (le_of_lt u.isLt)
    have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
      (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hgl1) hst3) hcmUS) hbr) hcl6)
      (reaches_trans hst_n hrec)
    exact ⟨v7, reaches_mono htot (by
      have hLS2 : 2 * (encList LS).length ≤ 2 * s * (n + 1) := by nlinarith
      have hLG2 : 2 * (encList LG).length ≤ 2 * s * (B + 1) := by nlinarith
      have hj_le : j ≤ s := le_of_lt hjs
      have : (d + 1) * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) =
          d * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
          (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) := by ring
      omega)⟩

private lemma hybridScore_le {n s : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (b : Fin n → ℕ) (u : Fin n) (β : ℕ) :
    hybridScore adj S g b u β ≤ 2 * s * n := by
  have hp : pastScore adj b u β ≤ n := by
    unfold pastScore
    calc ∑ w : Fin n, (if w < u then (if b w ≤ β ∧ adj u w = true then 1 else 0) +
            (if β < b w ∧ adj w u = true then 1 else 0) else 0)
        ≤ ∑ _w : Fin n, 1 := Finset.sum_le_sum (fun w _ => by
          by_cases h1 : w < u
          · rw [if_pos h1]
            by_cases h2 : b w ≤ β
            · have : ¬ β < b w := not_lt.mpr h2
              by_cases h3 : adj u w = true <;> simp [h2, this, h3]
            · have : β < b w := not_le.mp h2
              by_cases h3 : adj w u = true <;> simp [h2, this, h3]
          · rw [if_neg h1]; omega)
      _ = n := by simp
  have hf : empFutScore adj S g u β ≤ s := by
    unfold empFutScore
    calc ∑ j : Fin s, (if u < S j then (if g j < β ∧ adj u (S j) = true then 1 else 0) +
            (if β ≤ g j ∧ adj (S j) u = true then 1 else 0) else 0)
        ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum (fun j _ => by
          by_cases h1 : u < S j
          · rw [if_pos h1]
            by_cases h2 : g j < β
            · have : ¬ β ≤ g j := not_le.mpr h2
              by_cases h3 : adj u (S j) = true <;> simp [h2, this, h3]
            · have : β ≤ g j := not_lt.mp h2
              by_cases h3 : adj (S j) u = true <;> simp [h2, this, h3]
          · rw [if_neg h1]; omega)
      _ = s := by simp
  unfold hybridScore; nlinarith

private lemma reaches_gbLoopB {n B s : ℕ} (hB : 0 < B) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (hg : ∀ j : Fin s, g j < B)
    (b : Fin n → ℕ) (hb : ∀ w : Fin n, b w < B) (u : Fin n) (v0 : Reg) (st0 : K → List Γ')
    (hN : st0 .kN = uList n) (hAdj : st0 .kAdj = adjList adj) (hB' : st0 .kB = uList B)
    (hSL : st0 .kSlen = uList s)
    (hS : st0 .kS = encList (List.ofFn (fun i : Fin s => (S i).val)))
    (hG : st0 .kG = encList (List.ofFn g))
    (hBk : st0 .kBuckets = encList (List.ofFn (fun i : Fin u.val => b ⟨i.val, lt_trans i.isLt u.isLt⟩)))
    (hI : st0 .kI = uList u.val) (hJ : st0 .kJ = []) (hBeta : st0 .kBeta = [])
    (hBestB : st0 .kBestB = []) (hCurSc : st0 .kCurSc = []) (hBestSc : st0 .kBestSc = [])
    (hV1 : st0 .kVal1 = []) (hV2 : st0 .kVal2 = [])
    (hAT : st0 .kAdjT = []) (hArT : st0 .kArrT = []) (hT1 : st0 .kT1 = []) (hT2 : st0 .kT2 = []) :
    ∃ v', Reaches ⟨some .gbLoopB, v0, st0⟩
      ⟨some .gbLoopU, v',
        Function.update (Function.update st0 .kBuckets
          (encList (List.ofFn (fun i : Fin u.val => b ⟨i.val, lt_trans i.isLt u.isLt⟩) ++ [bestBucket B adj S g b u])))
          .kI (uList (u.val + 1))⟩
      (B * (n * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
            s * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
            16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
       2 * n * (B + 1) + 4 * s * n + 10 * B + 40) := by
  let L := List.ofFn (fun i : Fin u.val => b ⟨i.val, lt_trans i.isLt u.isLt⟩)
  let stepCost := n * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
      s * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
      16 * s * n + 10 * n + 10 * s + 10 * B + 80
  -- One evaluation of hybridScore for a given β: gbPastLoop -> gbFutLoop -> ret gbFutDone
  have hevalB : ∀ (β : ℕ) (v : Reg) (st : K → List Γ'),
      st .kN = uList n → st .kAdj = adjList adj → st .kSlen = uList s →
      st .kS = encList (List.ofFn (fun i : Fin s => (S i).val)) → st .kG = encList (List.ofFn g) →
      st .kBuckets = encList L → st .kI = uList u.val → st .kJ = [] → st .kBeta = uList β →
      st .kCurSc = [] → st .kVal1 = [] → st .kVal2 = [] →
      st .kAdjT = [] → st .kArrT = [] → st .kT1 = [] → st .kT2 = [] →
      ∃ v', Reaches ⟨some .gbPastLoop, v, st⟩
        ⟨some (.ret .gbFutDone), v', Function.update st .kCurSc (uList (hybridScore adj S g b u β))⟩
        (n * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
         s * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
         4 * n + 4 * s + 25) := by
    intro β v st hN' hAdj' hSL' hS' hG' hBk' hI' hJ' hBeta' hSc' hV1' hV2' hAT' hArT' hT1' hT2'
    obtain ⟨v1, hp⟩ := reaches_gbPastLoop adj b hb u β u.val 0 0 (by omega) v st
      hN' hAdj' hSL' hBk' hI' (by simpa [uList] using hJ') hBeta' (by simpa [uList] using hSc')
      hV1' hAT' hArT' hT1' hT2'
    let st1 := Function.update (Function.update st .kJ []) .kCurSc (uList (0 + s * pastScoreFrom adj b u β u.val 0))
    obtain ⟨v2, hf⟩ := reaches_gbFutLoop adj S g hg u β s 0 (s * pastScore adj b u β) (by omega) v1 st1
      (by simp [st1, hN']) (by simp [st1, hAdj']) (by simp [st1, hSL'])
      (by simp [st1, hS']) (by simp [st1, hG']) (by simp [st1, hI'])
      (by simp [st1, uList]) (by simp [st1, hBeta'])
      (by simp [st1, pastScoreFrom_eq]) (by simp [st1, hV1']) (by simp [st1, hV2'])
      (by simp [st1, hAT']) (by simp [st1, hArT']) (by simp [st1, hT1']) (by simp [st1, hT2'])
    have hseq : Function.update (Function.update st1 .kJ []) .kCurSc
          (uList (s * pastScore adj b u β + n * empFutScoreFrom adj S g u β s 0)) =
        Function.update st .kCurSc (uList (hybridScore adj S g b u β)) := by
      rw [empFutScoreFrom_eq]
      funext k; by_cases hk1 : k = .kCurSc
      · subst hk1; simp [hybridScore]
      · by_cases hk2 : k = .kJ
        · subst hk2; simp [hk1, hJ']
        · simp [st1, hk1, hk2]
    rw [hseq] at hf
    have hu_le : u.val ≤ n := le_of_lt u.isLt
    have hmul : u.val * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) ≤
        n * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) :=
      Nat.mul_le_mul_right _ hu_le
    exact ⟨v2, reaches_mono (reaches_trans hp hf) (by omega)⟩
  -- Inductive loop for β = 1..B-1 (matching bestBucketFrom)
  have hfrom : ∀ (d cur bestB bestSc : ℕ) (v : Reg) (st : K → List Γ'),
      cur + d = B → 0 < cur → bestB < B → bestSc ≤ 2 * s * n →
      st .kN = uList n → st .kAdj = adjList adj → st .kB = uList B → st .kSlen = uList s →
      st .kS = encList (List.ofFn (fun i : Fin s => (S i).val)) → st .kG = encList (List.ofFn g) →
      st .kBuckets = encList L → st .kI = uList u.val → st .kJ = [] →
      st .kBeta = uList cur → st .kBestB = uList bestB → st .kCurSc = [] → st .kBestSc = uList bestSc →
      st .kVal1 = [] → st .kVal2 = [] →
      st .kAdjT = [] → st .kArrT = [] → st .kT1 = [] → st .kT2 = [] →
      ∃ v', Reaches ⟨some .gbLoopB, v, st⟩
        ⟨some .gbLoopU, v',
          Function.update (Function.update (Function.update (Function.update (Function.update st .kBeta [])
            .kBestSc []) .kBestB [])
            .kBuckets (encList (L ++ [bestBucketFrom adj S g b u d cur bestB bestSc])))
            .kI (uList (u.val + 1))⟩
        (d * stepCost + 2 * n * (B + 1) + 4 * s * n + 10 * B + 30) := by
    intro d
    induction d with
    | zero =>
      intro cur bestB bestSc v st hcd _ hbb hbs hN' hAdj' hB'' hSL' hS' hG' hBk' hI' hJ' hBeta' hBestB' hCurSc' hBestSc' hV1' hV2' hAT' hArT' hT1' hT2'
      have hcur : cur = B := by omega
      subst cur
      have hst1 : Reaches ⟨some .gbLoopB, v, st⟩ ⟨some (.cmpU1 .kBeta .kB .gbCmpB), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kBeta) (b := .kB) (by decide) (by decide) (by decide)
        .gbCmpB v st B B hBeta' hB'' hT1'
      have hst2 : Reaches ⟨some (.ret .gbCmpB), v1, st⟩ ⟨some (.clear .kBeta .gbDoneB1), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
      obtain ⟨v2, hcl1⟩ := reaches_clear .kBeta .gbDoneB1 v1 st
      let st1 := Function.update st .kBeta []
      have hst3 : Reaches ⟨some (.ret .gbDoneB1), v2, st1⟩ ⟨some (.clear .kBestSc .gbDoneB2), v2, st1⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v3, hcl2⟩ := reaches_clear .kBestSc .gbDoneB2 v2 st1
      let st2 := Function.update st1 .kBestSc []
      have hst4 : Reaches ⟨some (.ret .gbDoneB2), v3, st2⟩ ⟨some (.appURev1 .kBuckets .kBestB .gbAppB), v3, st2⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v4, happ⟩ := reaches_appendU (arr := .kBuckets) (src := .kBestB) (by decide) (by decide) (by decide)
        (by decide) (by decide) .gbAppB v3 st2 L bestB (by simp [st2, st1, hBk']) (by simp [st2, st1, hBestB'])
        (by simp [st2, st1, hArT']) (by simp [st2, st1, hT1'])
      let st3 := Function.update st2 .kBuckets (encList (L ++ [bestB]))
      have hst5 : Reaches ⟨some (.ret .gbAppB), v4, st3⟩ ⟨some (.clear .kBestB .gbClrBestB), v4, st3⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v5, hcl3⟩ := reaches_clear .kBestB .gbClrBestB v4 st3
      let st4 := Function.update st3 .kBestB []
      have hseq : Function.update st4 .kI (.blank :: st4 .kI) =
          Function.update (Function.update (Function.update (Function.update (Function.update st .kBeta [])
            .kBestSc []) .kBestB [])
            .kBuckets (encList (L ++ [bestBucketFrom adj S g b u 0 B bestB bestSc])))
            .kI (uList (u.val + 1)) := by
        funext k; by_cases hk1 : k = .kI
        · subst hk1; simp [st4, st3, st2, st1, hI', uList, List.replicate_succ]
        · by_cases hk2 : k = .kBuckets
          · subst hk2; simp [st4, st3, bestBucketFrom, hk1]
          · by_cases hk3 : k = .kBestB
            · subst hk3; simp [st4, hk1, hk2]
            · by_cases hk4 : k = .kBestSc
              · subst hk4; simp [st4, st3, st2, hk1, hk2, hk3]
              · by_cases hk5 : k = .kBeta
                · subst hk5; simp [st4, st3, st2, st1, hk1, hk2, hk3, hk4]
                · simp [st4, st3, st2, st1, hk1, hk2, hk3, hk4, hk5]
      have hst6 : Reaches ⟨some (.ret .gbClrBestB), v5, st4⟩
          ⟨some .gbLoopU, v5,
            Function.update (Function.update (Function.update (Function.update (Function.update st .kBeta [])
              .kBestSc []) .kBestB [])
              .kBuckets (encList (L ++ [bestBucketFrom adj S g b u 0 B bestB bestSc])))
              .kI (uList (u.val + 1))⟩ 1 := by
        rw [← hseq]; apply reaches_step; rfl
      have hLenc : (encList L).length ≤ n * (B + 1) := by
        have h1 := encList_length_le (L := L) (M := B) (fun x hx => by
          simp only [L, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact le_of_lt (hb _))
        have hu : u.val ≤ n := le_of_lt u.isLt
        have hLl : L.length = u.val := by simp [L]
        rw [hLl] at h1; nlinarith
      have hl1 : (st .kBeta).length = B := by simp [hBeta', uList]
      have hl2 : (st1 .kBestSc).length ≤ 2 * s * n := by simp [st1, hBestSc', uList]; exact hbs
      have hl3 : (st3 .kBestB).length ≤ B := by simp [st3, st2, st1, hBestB', uList]; exact le_of_lt hbb
      have hminBB : min B B = B := min_self B
      have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
        (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hcl1) hst3) hcl2) hst4) happ) hst5)
        (reaches_trans hcl3 hst6)
      exact ⟨v5, reaches_mono htot (by
        have hL2 : 2 * (encList L).length ≤ 2 * n * (B + 1) := by nlinarith
        have hsn : 2 * s * n ≤ 4 * s * n := by nlinarith
        rw [hminBB]; omega)⟩
    | succ d ih =>
      intro cur bestB bestSc v st hcd hcur_pos hbb hbs hN' hAdj' hB'' hSL' hS' hG' hBk' hI' hJ' hBeta' hBestB' hCurSc' hBestSc' hV1' hV2' hAT' hArT' hT1' hT2'
      have hcur_lt : cur < B := by omega
      have hst1 : Reaches ⟨some .gbLoopB, v, st⟩ ⟨some (.cmpU1 .kBeta .kB .gbCmpB), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kBeta) (b := .kB) (by decide) (by decide) (by decide)
        .gbCmpB v st cur B hBeta' hB'' hT1'
      have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hcur_lt]; rfl
      have hst2 : Reaches ⟨some (.ret .gbCmpB), v1, st⟩ ⟨some .gbPastLoop, v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
      obtain ⟨v2, hev⟩ := hevalB cur v1 st hN' hAdj' hSL' hS' hG' hBk' hI' hJ' hBeta' hCurSc' hV1' hV2' hAT' hArT' hT1' hT2'
      let sc := hybridScore adj S g b u cur
      have hsc_le : sc ≤ 2 * s * n := hybridScore_le adj S g b u cur
      let st1 := Function.update st .kCurSc (uList sc)
      have hbeta_ne : (st1 .kBeta).head?.isSome = true := by
        have : st1 .kBeta = uList cur := by simp [st1, hBeta']
        rw [this]; cases cur with | zero => omega | succ k => simp [uList, List.replicate_succ]
      have hst3 : Reaches ⟨some (.ret .gbFutDone), v2, st1⟩ ⟨some (.cmpU1 .kCurSc .kBestSc .gbCmpSc), { v2 with bit := true }, st1⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_peek]; simp [hbeta_ne]
      obtain ⟨v3, hcmpSc, hcmSc⟩ := reaches_cmpU (a := .kCurSc) (b := .kBestSc) (by decide) (by decide) (by decide)
        .gbCmpSc { v2 with bit := true } st1 sc bestSc (by simp [st1]) (by simp [st1, hBestSc']) (by simp [st1, hT1'])
      let newBestB := if sc < bestSc then cur else bestB
      let newBestSc := if sc < bestSc then sc else bestSc
      let st_next := Function.update (Function.update (Function.update st .kBestB (uList newBestB))
        .kBestSc (uList newBestSc)) .kBeta (uList (cur + 1))
      have hupd_step : ∃ v4, Reaches ⟨some (.ret .gbCmpSc), v3, st1⟩ ⟨some .gbLoopB, v4, st_next⟩
          (8 * s * n + 4 * B + 20) := by
        by_cases hlt : sc < bestSc
        · have hclt : (v3.cmp == .lt) = true := by rw [hcmpSc, Nat.compare_eq_lt.mpr hlt]; rfl
          have hu1 : Reaches ⟨some (.ret .gbCmpSc), v3, st1⟩ ⟨some (.clear .kBestSc .gbUpdClrSc), v3, st1⟩ 1 := by
            apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hclt]; rfl
          obtain ⟨v4, hcl1⟩ := reaches_clear .kBestSc .gbUpdClrSc v3 st1
          let st2 := Function.update st1 .kBestSc []
          have hu2 : Reaches ⟨some (.ret .gbUpdClrSc), v4, st2⟩ ⟨some (.revMove .kCurSc .kBestSc .gbUpdMovSc), v4, st2⟩ 1 := by
            apply reaches_step; rfl
          obtain ⟨v5, hmv⟩ := reaches_revMove (by decide : K.kCurSc ≠ K.kBestSc) .gbUpdMovSc v4 st2
          let st3 := Function.update (Function.update st2 .kCurSc []) .kBestSc ((st2 .kCurSc).reverse ++ st2 .kBestSc)
          have hu3 : Reaches ⟨some (.ret .gbUpdMovSc), v5, st3⟩ ⟨some (.clear .kBestB .gbUpdClrB), v5, st3⟩ 1 := by
            apply reaches_step; rfl
          obtain ⟨v6, hcl2⟩ := reaches_clear .kBestB .gbUpdClrB v5 st3
          let st4 := Function.update st3 .kBestB []
          have hu4 : Reaches ⟨some (.ret .gbUpdClrB), v6, st4⟩ ⟨some (.copyU1 .kBeta .kBestB .gbUpdCopyB), v6, st4⟩ 1 := by
            apply reaches_step; rfl
          obtain ⟨v7, hcp⟩ := reaches_copyU (src := .kBeta) (dst := .kBestB) (by decide) (by decide) (by decide)
            .gbUpdCopyB v6 st4 cur (by simp [st4, st3, st2, st1, hBeta']) (by simp [st4, st3, st2, st1, hT1'])
          let st5 := Function.update st4 .kBestB (uList cur ++ st4 .kBestB)
          have hseq5 : Function.update st5 .kBeta (.blank :: st5 .kBeta) = st_next := by
            funext k; by_cases hk1 : k = .kBeta
            · subst hk1; simp [st_next, st5, st4, st3, st2, st1, hBeta', uList, List.replicate_succ]
            · by_cases hk2 : k = .kBestSc
              · subst hk2; simp [st_next, newBestSc, hlt, st5, st4, st3, st2, st1, uList_reverse]
              · by_cases hk3 : k = .kBestB
                · subst hk3; simp [st_next, newBestB, hlt, st5, st4]
                · by_cases hk4 : k = .kCurSc
                  · subst hk4; simp [st_next, st5, st4, st3, hCurSc', hk1, hk2, hk3]
                  · simp [st_next, st5, st4, st3, st2, st1, hk1, hk2, hk3, hk4]
          have hu5 : Reaches ⟨some (.ret .gbUpdCopyB), v7, st5⟩ ⟨some .gbLoopB, v7, st_next⟩ 1 := by
            rw [← hseq5]; apply reaches_step; rfl
          have hl1 : (st1 .kBestSc).length ≤ 2 * s * n := by simp [st1, hBestSc', uList]; exact hbs
          have hl2 : (st2 .kCurSc).length ≤ 2 * s * n := by simp [st2, st1, uList]; exact hsc_le
          have hl3 : (st3 .kBestB).length ≤ B := by simp [st3, st2, st1, hBestB', uList]; exact le_of_lt hbb
          have htotU := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
            (reaches_trans (reaches_trans (reaches_trans hu1 hcl1) hu2) hmv) hu3) hcl2) hu4) hcp) hu5
          exact ⟨v7, reaches_mono htotU (by nlinarith)⟩
        · have hcnlt : (v3.cmp == .lt) = false := by
            rw [hcmpSc]
            have hge : bestSc ≤ sc := not_lt.mp hlt
            rcases lt_or_eq_of_le hge with hgt | heq
            · rw [Nat.compare_eq_gt.mpr hgt]; rfl
            · rw [heq, Nat.compare_eq_eq.mpr rfl]; rfl
          have hu1 : Reaches ⟨some (.ret .gbCmpSc), v3, st1⟩ ⟨some (.clear .kCurSc .gbSkipClrSc), v3, st1⟩ 1 := by
            apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcnlt]; rfl
          obtain ⟨v4, hcl1⟩ := reaches_clear .kCurSc .gbSkipClrSc v3 st1
          let st2 := Function.update st1 .kCurSc []
          have hseq2 : Function.update st2 .kBeta (.blank :: st2 .kBeta) = st_next := by
            funext k; by_cases hk1 : k = .kBeta
            · subst hk1; simp [st_next, st2, st1, hBeta', uList, List.replicate_succ]
            · by_cases hk2 : k = .kBestSc
              · subst hk2; simp [st_next, newBestSc, hlt, st2, st1, hBestSc']
              · by_cases hk3 : k = .kBestB
                · subst hk3; simp [st_next, newBestB, hlt, st2, st1, hBestB']
                · by_cases hk4 : k = .kCurSc
                  · subst hk4; simp [st_next, st2, hCurSc', hk1, hk2, hk3]
                  · simp [st_next, st2, st1, hk1, hk2, hk3, hk4]
          have hu2 : Reaches ⟨some (.ret .gbSkipClrSc), v4, st2⟩ ⟨some .gbLoopB, v4, st_next⟩ 1 := by
            rw [← hseq2]; apply reaches_step; rfl
          have hl1 : (st1 .kCurSc).length ≤ 2 * s * n := by simp [st1, uList]; exact hsc_le
          exact ⟨v4, reaches_mono (reaches_trans (reaches_trans hu1 hcl1) hu2) (by nlinarith)⟩
      obtain ⟨v4, hup⟩ := hupd_step
      have hnb_lt : newBestB < B := by dsimp [newBestB]; split_ifs <;> omega
      have hns_le : newBestSc ≤ 2 * s * n := by dsimp [newBestSc]; split_ifs <;> omega
      obtain ⟨v5, hrec⟩ := ih (cur + 1) newBestB newBestSc v4 st_next (by omega) (by omega) hnb_lt hns_le
        (by simp [st_next, hN']) (by simp [st_next, hAdj']) (by simp [st_next, hB'']) (by simp [st_next, hSL'])
        (by simp [st_next, hS']) (by simp [st_next, hG']) (by simp [st_next, hBk']) (by simp [st_next, hI'])
        (by simp [st_next, hJ']) (by simp [st_next]) (by simp [st_next]) (by simp [st_next, hCurSc'])
        (by simp [st_next]) (by simp [st_next, hV1']) (by simp [st_next, hV2'])
        (by simp [st_next, hAT']) (by simp [st_next, hArT']) (by simp [st_next, hT1']) (by simp [st_next, hT2'])
      have hbb_eq : bestBucketFrom adj S g b u d (cur + 1) newBestB newBestSc =
          bestBucketFrom adj S g b u (d + 1) cur bestB bestSc := by
        simp only [bestBucketFrom, newBestB, newBestSc, sc]
        split_ifs <;> rfl
      have hseq_end :
          Function.update (Function.update (Function.update (Function.update (Function.update st_next .kBeta [])
            .kBestSc []) .kBestB [])
            .kBuckets (encList (L ++ [bestBucketFrom adj S g b u d (cur + 1) newBestB newBestSc])))
            .kI (uList (u.val + 1)) =
          Function.update (Function.update (Function.update (Function.update (Function.update st .kBeta [])
            .kBestSc []) .kBestB [])
            .kBuckets (encList (L ++ [bestBucketFrom adj S g b u (d + 1) cur bestB bestSc])))
            .kI (uList (u.val + 1)) := by
        rw [hbb_eq]
        funext k; by_cases hk1 : k = .kI
        · subst hk1; simp
        · by_cases hk2 : k = .kBuckets
          · subst hk2; simp [hk1]
          · by_cases hk3 : k = .kBestB
            · subst hk3; simp [hk1, hk2]
            · by_cases hk4 : k = .kBestSc
              · subst hk4; simp [hk1, hk2, hk3]
              · by_cases hk5 : k = .kBeta
                · subst hk5; simp [hk1, hk2, hk3, hk4]
                · simp [st_next, hk1, hk2, hk3, hk4, hk5]
      rw [hseq_end] at hrec
      have hmin_cur : min cur B ≤ B := min_le_right _ _
      have hmin_sc : min sc bestSc ≤ 2 * s * n := le_trans (min_le_left _ _) hsc_le
      have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
        (reaches_trans (reaches_trans hst1 hcm) hst2) hev) hst3) hcmSc) hup) hrec
      exact ⟨v5, reaches_mono htot (by dsimp only [stepCost]; nlinarith)⟩
  -- Initial step β = 0 -> then hfrom (B - 1) 1 0 (hybridScore 0)
  have hst1 : Reaches ⟨some .gbLoopB, v0, st0⟩ ⟨some (.cmpU1 .kBeta .kB .gbCmpB), v0, st0⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kBeta) (b := .kB) (by decide) (by decide) (by decide)
    .gbCmpB v0 st0 0 B (by simpa [uList] using hBeta) hB' hT1
  have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hB]; rfl
  have hst2 : Reaches ⟨some (.ret .gbCmpB), v1, st0⟩ ⟨some .gbPastLoop, v1, st0⟩ 1 := by
    apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
  obtain ⟨v2, hev⟩ := hevalB 0 v1 st0 hN hAdj hSL hS hG hBk hI hJ (by simpa [uList] using hBeta)
    hCurSc hV1 hV2 hAT hArT hT1 hT2
  let sc0 := hybridScore adj S g b u 0
  let st1 := Function.update st0 .kCurSc (uList sc0)
  have hst3 : Reaches ⟨some (.ret .gbFutDone), v2, st1⟩
      ⟨some (.revMove .kCurSc .kBestSc .gbInitSc), { v2 with bit := false }, st1⟩ 1 := by
    apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_peek]; simp [st1, hBeta]
  obtain ⟨v3, hmv⟩ := reaches_revMove (by decide : K.kCurSc ≠ K.kBestSc) .gbInitSc { v2 with bit := false } st1
  let st2 := Function.update (Function.update st1 .kCurSc []) .kBestSc ((st1 .kCurSc).reverse ++ st1 .kBestSc)
  let st3 := Function.update (Function.update st0 .kBestSc (uList sc0)) .kBeta (uList 1)
  have hseq3 : Function.update st2 .kBeta (.blank :: st2 .kBeta) = st3 := by
    funext k; by_cases hk1 : k = .kBeta
    · subst hk1; simp [st3, st2, st1, hBeta, uList]
    · by_cases hk2 : k = .kBestSc
      · subst hk2; simp [st3, st2, st1, hBestSc, uList_reverse]
      · by_cases hk3 : k = .kCurSc
        · subst hk3; simp [st3, st2, hCurSc, hk1, hk2]
        · simp [st3, st2, st1, hk1, hk2, hk3]
  have hst4 : Reaches ⟨some (.ret .gbInitSc), v3, st2⟩ ⟨some .gbLoopB, v3, st3⟩ 1 := by
    rw [← hseq3]; apply reaches_step; rfl
  obtain ⟨v4, hfr⟩ := hfrom (B - 1) 1 0 sc0 v3 st3 (by omega) (by omega) hB (hybridScore_le adj S g b u 0)
    (by simp [st3, hN]) (by simp [st3, hAdj]) (by simp [st3, hB']) (by simp [st3, hSL])
    (by simp [st3, hS]) (by simp [st3, hG]) (by simp [st3, hBk, L]) (by simp [st3, hI])
    (by simp [st3, hJ]) (by simp [st3]) (by simp [st3, hBestB, uList]) (by simp [st3, hCurSc])
    (by simp [st3]) (by simp [st3, hV1]) (by simp [st3, hV2])
    (by simp [st3, hAT]) (by simp [st3, hArT]) (by simp [st3, hT1]) (by simp [st3, hT2])
  have hseq_final :
      Function.update (Function.update (Function.update (Function.update (Function.update st3 .kBeta [])
        .kBestSc []) .kBestB [])
        .kBuckets (encList (L ++ [bestBucketFrom adj S g b u (B - 1) 1 0 sc0])))
        .kI (uList (u.val + 1)) =
      Function.update (Function.update st0 .kBuckets (encList (L ++ [bestBucket B adj S g b u])))
        .kI (uList (u.val + 1)) := by
    funext k; by_cases hk1 : k = .kI
    · subst hk1; simp
    · by_cases hk2 : k = .kBuckets
      · subst hk2; simp [bestBucket, sc0, hk1]
      · by_cases hk3 : k = .kBestB
        · subst hk3; simp [hBestB, hk1, hk2]
        · by_cases hk4 : k = .kBestSc
          · subst hk4; simp [hBestSc, hk1, hk2, hk3]
          · by_cases hk5 : k = .kBeta
            · subst hk5; simp [hBeta, hk1, hk2, hk3, hk4]
            · simp [st3, hk1, hk2, hk3, hk4, hk5]
  rw [hseq_final] at hfr
  have hl_sc0 : (st1 .kCurSc).length ≤ 2 * s * n := by
    simp [st1, uList]; exact hybridScore_le adj S g b u 0
  have hB_split : (B - 1) * stepCost + stepCost = B * stepCost := by
    have : B = (B - 1) + 1 := by omega
    conv_rhs => rw [this, add_mul, one_mul]
  have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
    (reaches_trans hst1 hcm) hst2) hev) hst3) (reaches_trans hmv hst4)) hfr
  exact ⟨v4, reaches_mono htot (by
    have hmul : (B - 1) * stepCost + stepCost = B * stepCost := hB_split
    have hmin0 : min 0 B = 0 := Nat.zero_min B
    have hsn : 2 * s * n ≤ 16 * s * n := by nlinarith
    rw [hmin0]
    dsimp only [stepCost] at hmul ⊢
    omega)⟩

private lemma reaches_greedyBuckets {n B s : ℕ} (hB : 0 < B) (adj : Fin n → Fin n → Bool)
    (S : Fin s → Fin n) (g : Fin s → ℕ) (hg : ∀ j : Fin s, g j < B)
    (v0 : Reg) (st0 : K → List Γ')
    (hN : st0 .kN = uList n) (hAdj : st0 .kAdj = adjList adj) (hB' : st0 .kB = uList B)
    (hSL : st0 .kSlen = uList s)
    (hS : st0 .kS = encList (List.ofFn (fun i : Fin s => (S i).val)))
    (hG : st0 .kG = encList (List.ofFn g))
    (hBk : st0 .kBuckets = []) (hI : st0 .kI = []) (hJ : st0 .kJ = [])
    (hBeta : st0 .kBeta = []) (hBestB : st0 .kBestB = []) (hCurSc : st0 .kCurSc = []) (hBestSc : st0 .kBestSc = [])
    (hV1 : st0 .kVal1 = []) (hV2 : st0 .kVal2 = [])
    (hAT : st0 .kAdjT = []) (hArT : st0 .kArrT = []) (hT1 : st0 .kT1 = []) (hT2 : st0 .kT2 = []) :
    ∃ v', Reaches ⟨some .gbLoopU, v0, st0⟩
      ⟨some .bpLoopV, v', Function.update st0 .kBuckets (encList (List.ofFn (greedyBuckets B adj S g)))⟩
      (n * (B * (n * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
                 s * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
                 16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
            2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50) + 3 * n + 10) := by
  let uStep := B * (n * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
      s * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
      16 * s * n + 10 * n + 10 * s + 10 * B + 80) + 2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50
  have hgen : ∀ (d u : ℕ) (b : Fin n → ℕ) (hu : u + d = n) (hb : ∀ w : Fin n, b w < B)
      (v : Reg) (st : K → List Γ'),
      st .kN = uList n → st .kAdj = adjList adj → st .kB = uList B → st .kSlen = uList s →
      st .kS = encList (List.ofFn (fun i : Fin s => (S i).val)) → st .kG = encList (List.ofFn g) →
      st .kBuckets = encList (List.ofFn (fun i : Fin u => b ⟨i.val, by omega⟩)) →
      st .kI = uList u → st .kJ = [] → st .kBeta = [] → st .kBestB = [] → st .kCurSc = [] → st .kBestSc = [] →
      st .kVal1 = [] → st .kVal2 = [] → st .kAdjT = [] → st .kArrT = [] → st .kT1 = [] → st .kT2 = [] →
      ∃ v', Reaches ⟨some .gbLoopU, v, st⟩
        ⟨some .bpLoopV, v',
          Function.update (Function.update st .kI []) .kBuckets
            (encList (List.ofFn (greedyBucketsFrom B adj S g d u b)))⟩
        (d * uStep + 3 * n + 10) := by
    intro d
    induction d with
    | zero =>
      intro u b hu _ v st hN' _ _ _ _ _ hBk' hI' _ _ _ _ _ _ _ _ _ hT1' _
      have hun : u = n := by omega
      subst u
      have hst1 : Reaches ⟨some .gbLoopU, v, st⟩ ⟨some (.cmpU1 .kI .kN .gbCmpU), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kI) (b := .kN) (by decide) (by decide) (by decide)
        .gbCmpU v st n n hI' hN' hT1'
      have hst2 : Reaches ⟨some (.ret .gbCmpU), v1, st⟩ ⟨some (.clear .kI .gbDoneU), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
      obtain ⟨v2, hcl⟩ := reaches_clear .kI .gbDoneU v1 st
      let st1 := Function.update st .kI []
      have hseq : st1 = Function.update (Function.update st .kI []) .kBuckets
          (encList (List.ofFn (greedyBucketsFrom B adj S g 0 n b))) := by
        funext k; by_cases hk : k = .kBuckets
        · subst hk; simp [st1, hBk', greedyBucketsFrom]
        · simp [st1, hk]
      have hst3 : Reaches ⟨some (.ret .gbDoneU), v2, st1⟩
          ⟨some .bpLoopV, v2, Function.update (Function.update st .kI []) .kBuckets
            (encList (List.ofFn (greedyBucketsFrom B adj S g 0 n b)))⟩ 1 := by
        rw [← hseq]; apply reaches_step; rfl
      have hlI : (st .kI).length = n := by simp [hI', uList]
      have hminN : min n n = n := min_self n
      exact ⟨v2, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) (reaches_trans hcl hst3)) (by rw [hminN]; omega)⟩
    | succ d ih =>
      intro u b hu hb v st hN' hAdj' hB'' hSL' hS' hG' hBk' hI' hJ' hBeta' hBestB' hCurSc' hBestSc' hV1' hV2' hAT' hArT' hT1' hT2'
      have hun : u < n := by omega
      let uf : Fin n := ⟨u, hun⟩
      have hst1 : Reaches ⟨some .gbLoopU, v, st⟩ ⟨some (.cmpU1 .kI .kN .gbCmpU), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kI) (b := .kN) (by decide) (by decide) (by decide)
        .gbCmpU v st u n hI' hN' hT1'
      have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hun]; rfl
      have hst2 : Reaches ⟨some (.ret .gbCmpU), v1, st⟩ ⟨some .gbLoopB, v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
      obtain ⟨v2, hlb⟩ := reaches_gbLoopB hB adj S g hg b hb uf v1 st hN' hAdj' hB'' hSL' hS' hG'
        hBk' hI' hJ' hBeta' hBestB' hCurSc' hBestSc' hV1' hV2' hAT' hArT' hT1' hT2'
      let β := bestBucket B adj S g b uf
      let b' := Function.update b uf β
      have hb' : ∀ w : Fin n, b' w < B := by
        intro w; by_cases hw : w = uf
        · subst hw; simp [b', β, (bestBucket_spec hB adj S g b uf).1]
        · simp [b', hw, hb w]
      have hlist_upd : List.ofFn (fun i : Fin u => b ⟨i.val, by omega⟩) ++ [β] =
          List.ofFn (fun i : Fin (u + 1) => b' ⟨i.val, by omega⟩) := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi
          by_cases hiu : i < u
          · rw [List.getElem_append_left (by simp [hiu])]
            simp only [List.getElem_ofFn, b']
            rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp [uf] at this; omega)]
          · have heq : i = u := by omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn, b', uf, Function.update_self]
      let st1 := Function.update (Function.update st .kBuckets
        (encList (List.ofFn (fun i : Fin u => b ⟨i.val, by omega⟩) ++ [β]))) .kI (uList (u + 1))
      obtain ⟨v3, hrec⟩ := ih (u + 1) b' (by omega) hb' v2 st1
        (by simp [st1, hN']) (by simp [st1, hAdj']) (by simp [st1, hB'']) (by simp [st1, hSL'])
        (by simp [st1, hS']) (by simp [st1, hG']) (by simp [st1, hlist_upd]) (by simp [st1])
        (by simp [st1, hJ']) (by simp [st1, hBeta']) (by simp [st1, hBestB']) (by simp [st1, hCurSc'])
        (by simp [st1, hBestSc']) (by simp [st1, hV1']) (by simp [st1, hV2']) (by simp [st1, hAT'])
        (by simp [st1, hArT']) (by simp [st1, hT1']) (by simp [st1, hT2'])
      have hgb_eq : greedyBucketsFrom B adj S g d (u + 1) b' = greedyBucketsFrom B adj S g (d + 1) u b := by
        simp only [greedyBucketsFrom, dif_pos hun, b', β, uf]
      have hseq :
          Function.update (Function.update st1 .kI []) .kBuckets (encList (List.ofFn (greedyBucketsFrom B adj S g d (u + 1) b'))) =
          Function.update (Function.update st .kI []) .kBuckets (encList (List.ofFn (greedyBucketsFrom B adj S g (d + 1) u b))) := by
        rw [hgb_eq]
        funext k; by_cases hk1 : k = .kBuckets
        · subst hk1; simp
        · by_cases hk2 : k = .kI
          · subst hk2; simp [hk1]
          · simp [st1, hk1, hk2]
      rw [hseq] at hrec
      have hminU : min u n ≤ n := min_le_right _ _
      have htot := reaches_trans (reaches_trans (reaches_trans hst1 hcm) (reaches_trans hst2 hlb)) hrec
      exact ⟨v3, reaches_mono htot (by
        have : (d + 1) * uStep = d * uStep + uStep := by ring
        dsimp only [uStep] at this ⊢; omega)⟩
  obtain ⟨v', hr⟩ := hgen n 0 (fun _ => 0) (by omega) (fun _ => hB) v0 st0
    hN hAdj hB' hSL hS hG (by simp [hBk, encList]) (by simp [hI, uList])
    hJ hBeta hBestB hCurSc hBestSc hV1 hV2 hAT hArT hT1 hT2
  have hseq : Function.update (Function.update st0 .kI []) .kBuckets
      (encList (List.ofFn (greedyBucketsFrom B adj S g n 0 (fun _ => 0)))) =
      Function.update st0 .kBuckets (encList (List.ofFn (greedyBuckets B adj S g))) := by
    funext k; by_cases hk1 : k = .kBuckets
    · subst hk1; simp [greedyBuckets]
    · by_cases hk2 : k = .kI
      · subst hk2; simp [hk1, hI]
      · simp [hk1, hk2]
  rw [hseq] at hr
  exact ⟨v', hr⟩

private def rankOfFrom {n : ℕ} (b : Fin n → ℕ) (v : Fin n) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, w =>
    (if hw : w < n then if b ⟨w, hw⟩ < b v ∨ (b ⟨w, hw⟩ = b v ∧ (⟨w, hw⟩ : Fin n) < v) then 1 else 0 else 0) +
    rankOfFrom b v d (w + 1)

private lemma rankOfFrom_eq {n : ℕ} (b : Fin n → ℕ) (v : Fin n) :
    rankOfFrom b v n 0 = (permOfBuckets b v).val := by
  have hgen : ∀ d k, k + d = n →
      rankOfFrom b v d k =
        ∑ w : Fin n, if k ≤ w.val then (if keyLt b w v then 1 else 0) else 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk; simp only [rankOfFrom]
      symm; apply Finset.sum_eq_zero; intro w _; have := w.isLt; rw [if_neg (by omega)]
    | succ d ih =>
      intro k hk
      have hkn : k < n := by omega
      simp only [rankOfFrom, dif_pos hkn]
      rw [ih (k + 1) (by omega)]
      let w0 : Fin n := ⟨k, hkn⟩
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w0)]
      have h0 : (if k ≤ w0.val then (if keyLt b w0 v then 1 else 0) else 0) =
          (if b ⟨k, hkn⟩ < b v ∨ (b ⟨k, hkn⟩ = b v ∧ (⟨k, hkn⟩ : Fin n) < v) then 1 else 0) := by
        simp [w0, keyLt, Fin.lt_def]
      rw [h0]; congr 1
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w0)]
      have h0' : (if k + 1 ≤ w0.val then (if keyLt b w0 v then 1 else 0) else 0) = 0 := by
        rw [if_neg (by simp [w0])]
      rw [h0', Nat.zero_add]
      apply Finset.sum_congr rfl; intro w hw
      have hne : w.val ≠ k := fun h => (Finset.mem_erase.mp hw).1 (Fin.ext h)
      by_cases hle : k ≤ w.val
      · rw [if_pos (by omega), if_pos hle]
      · rw [if_neg (by omega), if_neg hle]
  rw [hgen n 0 (by omega)]
  change _ = (Finset.univ.filter (fun w : Fin n => keyLt b w v)).card
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl; intro w _; simp

private lemma reaches_bucketsToPerm {n B : ℕ} (b : Fin n → ℕ) (hb : ∀ w : Fin n, b w < B)
    (v0 : Reg) (st0 : K → List Γ')
    (hN : st0 .kN = uList n) (hBk : st0 .kBuckets = encList (List.ofFn b))
    (hPerm : st0 .kPerm = []) (hI : st0 .kI = []) (hJ : st0 .kJ = []) (hSc : st0 .kCurSc = [])
    (hV1 : st0 .kVal1 = []) (hV2 : st0 .kVal2 = []) (hArT : st0 .kArrT = []) (hT1 : st0 .kT1 = []) :
    ∃ v', Reaches ⟨some .bpLoopV, v0, st0⟩
      ⟨some (.ccLoopX true), v',
        Function.update (Function.update st0 .kBuckets []) .kPerm
          (encList (List.ofFn (fun v : Fin n => (permOfBuckets b v).val)))⟩
      (n * (n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) + 4 * n * (B + 1) + 2 * n * (n + 1) + 12 * n + 2 * B + 40) +
       n * (B + 1) + 4 * n + 20) := by
  let LB := List.ofFn b
  have hLBlen : LB.length = n := by simp [LB]
  have hLBenc : (encList LB).length ≤ n * (B + 1) := by
    have h1 := encList_length_le (L := LB) (M := B) (fun x hx => by
      simp only [LB, List.mem_ofFn] at hx; obtain ⟨w, rfl⟩ := hx; exact le_of_lt (hb w))
    simpa [hLBlen] using h1
  let wStep := 2 * n * (B + 1) + 8 * n + 4 * B + 30
  have hLoopW : ∀ (vf : Fin n) (d w acc : ℕ) (hwd : w + d = n) (v : Reg) (st : K → List Γ'),
      st .kN = uList n → st .kBuckets = encList LB → st .kI = uList vf.val → st .kJ = uList w →
      st .kVal1 = uList (b vf) → st .kVal2 = [] → st .kCurSc = uList acc →
      st .kArrT = [] → st .kT1 = [] →
      ∃ v', Reaches ⟨some .bpLoopW, v, st⟩
        ⟨some (.ret .bpDoneW1), v',
          Function.update (Function.update st .kJ []) .kCurSc (uList (acc + rankOfFrom b vf d w))⟩
        (d * wStep + 3 * n + 10) := by
    intro vf d
    induction d with
    | zero =>
      intro w acc hwd v st hN' _ _ hJ' _ _ hSc' _ hT1'
      have hwn : w = n := by omega
      subst w
      have hst1 : Reaches ⟨some .bpLoopW, v, st⟩ ⟨some (.cmpU1 .kJ .kN .bpCmpW), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kJ) (b := .kN) (by decide) (by decide) (by decide)
        .bpCmpW v st n n hJ' hN' hT1'
      have hst2 : Reaches ⟨some (.ret .bpCmpW), v1, st⟩ ⟨some (.clear .kJ .bpDoneW1), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
      obtain ⟨v2, hcl⟩ := reaches_clear .kJ .bpDoneW1 v1 st
      have hseq : Function.update st .kJ [] =
          Function.update (Function.update st .kJ []) .kCurSc (uList (acc + rankOfFrom b vf 0 n)) := by
        funext k; by_cases hk : k = .kCurSc
        · subst hk; simp [hSc', rankOfFrom]
        · simp [hk]
      rw [hseq] at hcl
      have hlJ : (st .kJ).length = n := by simp [hJ', uList]
      have hminN : min n n = n := min_self n
      exact ⟨v2, reaches_mono (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hcl) (by rw [hminN]; omega)⟩
    | succ d ih =>
      intro w acc hwd v st hN' hBk' hI' hJ' hV1' hV2' hSc' hArT' hT1'
      have hwn : w < n := by omega
      let wf : Fin n := ⟨w, hwn⟩
      have hst1 : Reaches ⟨some .bpLoopW, v, st⟩ ⟨some (.cmpU1 .kJ .kN .bpCmpW), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kJ) (b := .kN) (by decide) (by decide) (by decide)
        .bpCmpW v st w n hJ' hN' hT1'
      have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hwn]; rfl
      have hst2 : Reaches ⟨some (.ret .bpCmpW), v1, st⟩ ⟨some (.getListIdx .kBuckets .kJ .kVal2 .bpGotBW), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
      obtain ⟨v2, hgl⟩ := reaches_getList (arr := .kBuckets) (idx := .kJ) (dst := .kVal2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        .bpGotBW v1 st LB w (by omega) hBk' hJ' hV2' hArT' hT1'
      have hLBw : LB[w]'(by omega) = b wf := by simp [LB, wf]
      rw [hLBw] at hgl
      let st1 := Function.update st .kVal2 (uList (b wf))
      have hst3 : Reaches ⟨some (.ret .bpGotBW), v2, st1⟩ ⟨some (.cmpU1 .kVal2 .kVal1 .bpCmpB), v2, st1⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v3, hcmpB, hcmB⟩ := reaches_cmpU (a := .kVal2) (b := .kVal1) (by decide) (by decide) (by decide)
        .bpCmpB v2 st1 (b wf) (b vf) (by simp [st1]) (by simp [st1, hV1']) (by simp [st1, hT1'])
      let delta := if b wf < b vf ∨ (b wf = b vf ∧ wf < vf) then 1 else 0
      let st2 := Function.update st1 .kCurSc (uList (acc + delta))
      have hcmp_step : ∃ v4, Reaches ⟨some (.ret .bpCmpB), v3, st1⟩
          ⟨some (.clear .kVal2 .bpClrV2), v4, st2⟩ (2 * n + 4) := by
        rcases lt_trichotomy (b wf) (b vf) with hlt | heq | hgt
        · have hclt : (v3.cmp == .lt) = true := by rw [hcmpB, Nat.compare_eq_lt.mpr hlt]; rfl
          have hd1 : delta = 1 := by simp [delta, hlt]
          refine ⟨v3, ?_⟩
          apply reaches_mono (reaches_step ?_) (by omega)
          rw [step_some, denseProg, retStmt, stepAux_branch, hclt]
          simp only [cond_true, stepAux_push, stepAux_goto, st2, hd1]
          congr 2; funext k; by_cases hk : k = .kCurSc
          · subst hk; simp [st1, hSc', uList, List.replicate_succ]
          · simp [hk]
        · have hceq : v3.cmp = .eq := by rw [hcmpB, heq, Nat.compare_eq_eq.mpr rfl]
          have hst4 : Reaches ⟨some (.ret .bpCmpB), v3, st1⟩ ⟨some (.cmpU1 .kJ .kI .bpCmpTie), v3, st1⟩ 1 := by
            apply reaches_step
            have h1 : (Ordering.eq == Ordering.lt) = false := rfl
            have h2 : (Ordering.eq == Ordering.eq) = true := rfl
            rw [step_some, denseProg, retStmt, stepAux_branch, hceq, h1, cond_false, stepAux_branch, hceq, h2, cond_true, stepAux_goto]
          obtain ⟨v4, hcmpT, hcmT⟩ := reaches_cmpU (a := .kJ) (b := .kI) (by decide) (by decide) (by decide)
            .bpCmpTie v3 st1 w vf.val (by simp [st1, hJ']) (by simp [st1, hI']) (by simp [st1, hT1'])
          have hst5 : Reaches ⟨some (.ret .bpCmpTie), v4, st1⟩ ⟨some (.clear .kVal2 .bpClrV2), v4, st2⟩ 1 := by
            apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]
            by_cases hltw : wf < vf
            · have hltw' : w < vf.val := hltw
              have hct : (v4.cmp == .lt) = true := by rw [hcmpT, Nat.compare_eq_lt.mpr hltw']; rfl
              have hd1 : delta = 1 := by simp [delta, heq, hltw]
              simp only [hct, cond_true, stepAux_push, stepAux_goto, st2, hd1]
              congr 2; funext k; by_cases hk : k = .kCurSc
              · subst hk; simp [st1, hSc', uList, List.replicate_succ]
              · simp [hk]
            · have hgew : vf.val ≤ w := not_lt.mp hltw
              have hcf : (v4.cmp == .lt) = false := by
                rw [hcmpT]
                rcases lt_or_eq_of_le hgew with hgtw | heqw
                · rw [Nat.compare_eq_gt.mpr hgtw]; rfl
                · rw [heqw, Nat.compare_eq_eq.mpr rfl]; rfl
              have hd0 : delta = 0 := by simp [delta, heq, hltw]
              simp only [hcf, cond_false, stepAux_goto, st2, hd0, Nat.add_zero]
              congr 2; funext k; by_cases hk : k = .kCurSc
              · subst hk; simp [st1, hSc']
              · simp [hk]
          have hminW : min w vf.val ≤ n := le_trans (min_le_left _ _) (le_of_lt hwn)
          exact ⟨v4, reaches_mono (reaches_trans (reaches_trans hst4 hcmT) hst5) (by omega)⟩
        · have hcgt : v3.cmp = .gt := by rw [hcmpB, Nat.compare_eq_gt.mpr hgt]
          have hd0 : delta = 0 := by simp [delta, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]
          refine ⟨v3, ?_⟩
          apply reaches_mono (reaches_step ?_) (by omega)
          have h1 : (Ordering.gt == Ordering.lt) = false := rfl
          have h2 : (Ordering.gt == Ordering.eq) = false := rfl
          rw [step_some, denseProg, retStmt, stepAux_branch, hcgt, h1, cond_false, stepAux_branch, hcgt, h2, cond_false, stepAux_goto]
          simp only [st2, hd0, Nat.add_zero]
          congr 2; funext k; by_cases hk : k = .kCurSc
          · subst hk; simp [st1, hSc']
          · simp [hk]
      obtain ⟨v4, hcs⟩ := hcmp_step
      obtain ⟨v5, hcl5⟩ := reaches_clear .kVal2 .bpClrV2 v4 st2
      let st3 := Function.update st2 .kVal2 []
      let st_next := Function.update (Function.update st .kCurSc (uList (acc + delta))) .kJ (uList (w + 1))
      have hseq_n : Function.update st3 .kJ (.blank :: st3 .kJ) = st_next := by
        funext k; by_cases hk1 : k = .kJ
        · subst hk1; simp [st_next, st3, st2, st1, hJ', uList, List.replicate_succ]
        · by_cases hk2 : k = .kCurSc
          · subst hk2; simp [st_next, st3, st2, hk1]
          · by_cases hk3 : k = .kVal2
            · subst hk3; simp [st_next, st3, hk1, hk2, hV2']
            · simp [st_next, st3, st2, st1, hk1, hk2, hk3]
      have hst_n : Reaches ⟨some (.ret .bpClrV2), v5, st3⟩ ⟨some .bpLoopW, v5, st_next⟩ 1 := by
        rw [← hseq_n]; apply reaches_step; rfl
      obtain ⟨v6, hrec⟩ := ih (w + 1) (acc + delta) (by omega) v5 st_next
        (by simp [st_next, hN']) (by simp [st_next, hBk']) (by simp [st_next, hI'])
        (by simp [st_next]) (by simp [st_next, hV1']) (by simp [st_next, hV2'])
        (by simp [st_next]) (by simp [st_next, hArT']) (by simp [st_next, hT1'])
      have hrk_eq : acc + delta + rankOfFrom b vf d (w + 1) = acc + rankOfFrom b vf (d + 1) w := by
        simp only [rankOfFrom, dif_pos hwn, delta, wf]; omega
      have hseq_end :
          Function.update (Function.update st_next .kJ []) .kCurSc (uList (acc + delta + rankOfFrom b vf d (w + 1))) =
          Function.update (Function.update st .kJ []) .kCurSc (uList (acc + rankOfFrom b vf (d + 1) w)) := by
        rw [hrk_eq]
        funext k; by_cases hk1 : k = .kCurSc
        · subst hk1; simp
        · by_cases hk2 : k = .kJ
          · subst hk2; simp [hk1]
          · simp [st_next, hk1, hk2]
      rw [hseq_end] at hrec
      have hlV2 : (st2 .kVal2).length ≤ B := by
        have : st2 .kVal2 = uList (b wf) := by simp [st2, st1]
        rw [this, uList, List.length_replicate]; exact le_of_lt (hb wf)
      have hminW : min w n ≤ n := min_le_right _ _
      have hminB : min (b wf) (b vf) ≤ B := le_trans (min_le_left _ _) (le_of_lt (hb wf))
      have hw_le : w ≤ n := le_of_lt hwn
      have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
        (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hgl) hst3) hcmB) hcs) hcl5)
        (reaches_trans hst_n hrec)
      exact ⟨v6, reaches_mono htot (by
        have hLB2 : 2 * (encList LB).length ≤ 2 * n * (B + 1) := by nlinarith
        have : (d + 1) * wStep = d * wStep + wStep := by ring
        dsimp only [wStep] at this ⊢; omega)⟩
  -- Outer loop over v = 0..n-1
  let vStep := n * wStep + 4 * n * (B + 1) + 2 * n * (n + 1) + 12 * n + 2 * B + 40
  have hLoopV : ∀ (d i : ℕ) (hid : i + d = n) (v : Reg) (st : K → List Γ'),
      st .kN = uList n → st .kBuckets = encList LB →
      st .kPerm = encList (List.ofFn (fun x : Fin i => (permOfBuckets b ⟨x.val, by omega⟩).val)) →
      st .kI = uList i → st .kJ = [] → st .kCurSc = [] → st .kVal1 = [] → st .kVal2 = [] →
      st .kArrT = [] → st .kT1 = [] →
      ∃ v', Reaches ⟨some .bpLoopV, v, st⟩
        ⟨some (.ccLoopX true), v',
          Function.update (Function.update (Function.update st .kI []) .kBuckets []) .kPerm
            (encList (List.ofFn (fun x : Fin n => (permOfBuckets b x).val)))⟩
        (d * vStep + n * (B + 1) + 4 * n + 20) := by
    intro d
    induction d with
    | zero =>
      intro i hid v st hN' hBk' hP' hI' _ _ _ _ _ hT1'
      have hin : i = n := by omega
      subst i
      have hst1 : Reaches ⟨some .bpLoopV, v, st⟩ ⟨some (.cmpU1 .kI .kN .bpCmpV), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kI) (b := .kN) (by decide) (by decide) (by decide)
        .bpCmpV v st n n hI' hN' hT1'
      have hst2 : Reaches ⟨some (.ret .bpCmpV), v1, st⟩ ⟨some (.clear .kI .bpDoneV1), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch]; simp [hcmp]
      obtain ⟨v2, hcl1⟩ := reaches_clear .kI .bpDoneV1 v1 st
      let st1 := Function.update st .kI []
      have hst3 : Reaches ⟨some (.ret .bpDoneV1), v2, st1⟩ ⟨some (.clear .kBuckets .bpDoneV2), v2, st1⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v3, hcl2⟩ := reaches_clear .kBuckets .bpDoneV2 v2 st1
      let st2 := Function.update st1 .kBuckets []
      have hseq : st2 = Function.update (Function.update (Function.update st .kI []) .kBuckets []) .kPerm
          (encList (List.ofFn (fun x : Fin n => (permOfBuckets b x).val))) := by
        funext k; by_cases hk : k = .kPerm
        · subst hk; simp [st2, st1, hP']
        · simp [st2, st1, hk]
      have hst4 : Reaches ⟨some (.ret .bpDoneV2), v3, st2⟩
          ⟨some (.ccLoopX true), v3,
            Function.update (Function.update (Function.update st .kI []) .kBuckets []) .kPerm
              (encList (List.ofFn (fun x : Fin n => (permOfBuckets b x).val)))⟩ 1 := by
        rw [← hseq]; apply reaches_step; rfl
      have hlI : (st .kI).length = n := by simp [hI', uList]
      have hlBk : (st1 .kBuckets).length ≤ n * (B + 1) := by simp [st1, hBk']; exact hLBenc
      have hminN : min n n = n := min_self n
      exact ⟨v3, reaches_mono (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hcl1) hst3) (reaches_trans hcl2 hst4)) (by rw [hminN]; omega)⟩
    | succ d ih =>
      intro i hid v st hN' hBk' hP' hI' hJ' hSc' hV1' hV2' hArT' hT1'
      have hin : i < n := by omega
      let vf : Fin n := ⟨i, hin⟩
      have hst1 : Reaches ⟨some .bpLoopV, v, st⟩ ⟨some (.cmpU1 .kI .kN .bpCmpV), v, st⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v1, hcmp, hcm⟩ := reaches_cmpU (a := .kI) (b := .kN) (by decide) (by decide) (by decide)
        .bpCmpV v st i n hI' hN' hT1'
      have hcmp_ne : (v1.cmp == .eq) = false := by rw [hcmp, Nat.compare_eq_lt.mpr hin]; rfl
      have hst2 : Reaches ⟨some (.ret .bpCmpV), v1, st⟩ ⟨some (.getListIdx .kBuckets .kI .kVal1 .bpGotBV), v1, st⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_ne]; rfl
      obtain ⟨v2, hgl⟩ := reaches_getList (arr := .kBuckets) (idx := .kI) (dst := .kVal1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        .bpGotBV v1 st LB i (by omega) hBk' hI' hV1' hArT' hT1'
      have hLBi : LB[i]'(by omega) = b vf := by simp [LB, vf]
      rw [hLBi] at hgl
      let st1 := Function.update st .kVal1 (uList (b vf))
      have hst3 : Reaches ⟨some (.ret .bpGotBV), v2, st1⟩ ⟨some .bpLoopW, v2, st1⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v3, hlw⟩ := hLoopW vf n 0 0 (by omega) v2 st1
        (by simp [st1, hN']) (by simp [st1, hBk']) (by simp [st1, hI', vf]) (by simp [st1, hJ', uList])
        (by simp [st1]) (by simp [st1, hV2']) (by simp [st1, hSc', uList]) (by simp [st1, hArT']) (by simp [st1, hT1'])
      let st2 := Function.update (Function.update st1 .kJ []) .kCurSc (uList (0 + rankOfFrom b vf n 0))
      have hst4 : Reaches ⟨some (.ret .bpDoneW1), v3, st2⟩ ⟨some (.clear .kVal1 .bpDoneW2), v3, st2⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v4, hcl1⟩ := reaches_clear .kVal1 .bpDoneW2 v3 st2
      let st3 := Function.update st2 .kVal1 []
      have hst5 : Reaches ⟨some (.ret .bpDoneW2), v4, st3⟩ ⟨some (.appURev1 .kPerm .kCurSc .bpAppRank), v4, st3⟩ 1 := by
        apply reaches_step; rfl
      let LP := List.ofFn (fun x : Fin i => (permOfBuckets b ⟨x.val, by omega⟩).val)
      obtain ⟨v5, happ⟩ := reaches_appendU (arr := .kPerm) (src := .kCurSc) (by decide) (by decide) (by decide)
        (by decide) (by decide) .bpAppRank v4 st3 LP (permOfBuckets b vf).val
        (by simp [st3, st2, st1, hP', LP]) (by simp [st3, st2, rankOfFrom_eq])
        (by simp [st3, st2, st1, hArT']) (by simp [st3, st2, st1, hT1'])
      let st4 := Function.update st3 .kPerm (encList (LP ++ [(permOfBuckets b vf).val]))
      have hst6 : Reaches ⟨some (.ret .bpAppRank), v5, st4⟩ ⟨some (.clear .kCurSc .bpClrRank), v5, st4⟩ 1 := by
        apply reaches_step; rfl
      obtain ⟨v6, hcl2⟩ := reaches_clear .kCurSc .bpClrRank v5 st4
      let st5 := Function.update st4 .kCurSc []
      let st_next := Function.update (Function.update st .kPerm (encList (LP ++ [(permOfBuckets b vf).val]))) .kI (uList (i + 1))
      have hseq_n : Function.update st5 .kI (.blank :: st5 .kI) = st_next := by
        funext k; by_cases hk1 : k = .kI
        · subst hk1; simp [st_next, st5, st4, st3, st2, st1, hI', uList, List.replicate_succ]
        · by_cases hk2 : k = .kPerm
          · subst hk2; simp [st_next, st5, st4, hk1]
          · by_cases hk3 : k = .kCurSc
            · subst hk3; simp [st_next, st5, hk1, hk2, hSc']
            · by_cases hk4 : k = .kVal1
              · subst hk4; simp [st_next, st5, st4, st3, hk1, hk2, hk3, hV1']
              · by_cases hk5 : k = .kJ
                · subst hk5; simp [st_next, st5, st4, st3, st2, hk1, hk2, hk3, hk4, hJ']
                · simp [st_next, st5, st4, st3, st2, st1, hk1, hk2, hk3, hk4, hk5]
      have hst7 : Reaches ⟨some (.ret .bpClrRank), v6, st5⟩ ⟨some .bpLoopV, v6, st_next⟩ 1 := by
        rw [← hseq_n]; apply reaches_step; rfl
      have hLP_upd : LP ++ [(permOfBuckets b vf).val] =
          List.ofFn (fun x : Fin (i + 1) => (permOfBuckets b ⟨x.val, by omega⟩).val) := by
        apply List.ext_getElem
        · simp [LP]
        · intro k hk _
          simp only [LP, List.length_append, List.length_ofFn, List.length_singleton] at hk
          by_cases hki : k < i
          · rw [List.getElem_append_left (by simpa [LP] using hki)]
            simp only [LP, List.getElem_ofFn]
          · have heq : k = i := by omega
            subst heq
            rw [List.getElem_append_right (by simp [LP])]
            simp only [LP, List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn, vf]
      obtain ⟨v7, hrec⟩ := ih (i + 1) (by omega) v6 st_next
        (by simp [st_next, hN']) (by simp [st_next, hBk']) (by simp [st_next, hLP_upd])
        (by simp [st_next]) (by simp [st_next, hJ']) (by simp [st_next, hSc'])
        (by simp [st_next, hV1']) (by simp [st_next, hV2']) (by simp [st_next, hArT']) (by simp [st_next, hT1'])
      have hseq_end :
          Function.update (Function.update (Function.update st_next .kI []) .kBuckets []) .kPerm
            (encList (List.ofFn (fun x : Fin n => (permOfBuckets b x).val))) =
          Function.update (Function.update (Function.update st .kI []) .kBuckets []) .kPerm
            (encList (List.ofFn (fun x : Fin n => (permOfBuckets b x).val))) := by
        funext k; by_cases hk1 : k = .kPerm
        · subst hk1; simp
        · by_cases hk2 : k = .kBuckets
          · subst hk2; simp [hk1]
          · by_cases hk3 : k = .kI
            · subst hk3; simp [hk1, hk2]
            · simp [st_next, hk1, hk2, hk3]
      rw [hseq_end] at hrec
      have hLPenc : (encList LP).length ≤ n * (n + 1) := by
        have h1 := encList_length_le (L := LP) (M := n) (fun x hx => by
          simp only [LP, List.mem_ofFn] at hx; obtain ⟨w, rfl⟩ := hx; exact le_of_lt (permOfBuckets b _).isLt)
        have hlen : LP.length = i := by simp [LP]
        rw [hlen] at h1; nlinarith
      have hlV1 : (st2 .kVal1).length ≤ B := by
        have : st2 .kVal1 = uList (b vf) := by simp [st2, st1]
        rw [this, uList, List.length_replicate]; exact le_of_lt (hb vf)
      have hlSc : (st4 .kCurSc).length ≤ n := by
        have : st4 .kCurSc = uList (permOfBuckets b vf).val := by simp [st4, st3, st2, rankOfFrom_eq]
        rw [this, uList, List.length_replicate]; exact le_of_lt (permOfBuckets b vf).isLt
      have hminI : min i n ≤ n := min_le_right _ _
      have hrk_le : (permOfBuckets b vf).val ≤ n := le_of_lt (permOfBuckets b vf).isLt
      have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
        (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst1 hcm) hst2) hgl) hst3) hlw)
        hst4) hcl1) hst5) (reaches_trans (reaches_trans happ hst6) (reaches_trans hcl2 hst7))) hrec
      exact ⟨v7, reaches_mono htot (by
        have hLB4 : 2 * (encList LB).length ≤ 4 * n * (B + 1) := by nlinarith
        have hLP2 : 2 * (encList LP).length ≤ 2 * n * (n + 1) := by nlinarith
        have hi_le : i ≤ n := le_of_lt hin
        have : (d + 1) * vStep = d * vStep + vStep := by ring
        dsimp only [vStep] at this ⊢; omega)⟩
  obtain ⟨v', hr⟩ := hLoopV n 0 (by omega) v0 st0 hN hBk (by simp [hPerm, encList])
    (by simp [hI, uList]) hJ hSc hV1 hV2 hArT hT1
  have hseq : Function.update (Function.update (Function.update st0 .kI []) .kBuckets []) .kPerm
      (encList (List.ofFn (fun x : Fin n => (permOfBuckets b x).val))) =
      Function.update (Function.update st0 .kBuckets []) .kPerm
        (encList (List.ofFn (fun x : Fin n => (permOfBuckets b x).val))) := by
    funext k; by_cases hk1 : k = .kPerm
    · subst hk1; simp
    · by_cases hk2 : k = .kBuckets
      · subst hk2; simp [hk1]
      · by_cases hk3 : k = .kI
        · subst hk3; simp [hk1, hk2, hI]
        · simp [hk1, hk2, hk3]
  rw [hseq] at hr
  exact ⟨v', hr⟩

/-! ### Section 7: `evalCand`, Phase 3 (Odometer Loop), Polynomial Time Bound, and `OMA.solution` -/

private lemma cost_le_sq {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) :
    cost adj π ≤ n * n := by
  unfold cost
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp

private lemma evalCand_pre_bound (B s n m : ℕ) (hB : 0 < B) (hm : m ≤ n * n) :
    1 +
    (n * (B * (n * (2 * n * (B + 1) + 6 * (n + 1) ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
               s * (2 * s * (n + 1) + 2 * s * (B + 1) + 6 * (n + 1) ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
               16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
          2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50) + 3 * n + 10) +
    (n * (n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) + 4 * n * (B + 1) + 2 * n * (n + 1) + 12 * n + 2 * B + 40) +
     n * (B + 1) + 4 * n + 20) +
    (20 * (n + 1) ^ 4 + 30) + 1 + (2 * m + 2) ≤
    150 * (B + s + 1) ^ 4 * (n + 1) ^ 4 := by
  let M := B + s + 1
  let N := n + 1
  have hM2 : 2 ≤ M := by omega
  have hM_le2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) _
  have hM2_le3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hM3_le4 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hM2_ge : 4 ≤ M ^ 2 := by nlinarith
  have hM3_ge : 8 ≤ M ^ 3 := by nlinarith
  have hM4_ge : 16 ≤ M ^ 4 := by nlinarith
  have hN1 : 1 ≤ N := by omega
  have hN_le2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
  have hN2_le3 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hN3_le4 : N ^ 3 ≤ N ^ 4 := by nlinarith
  have hB_le : B ≤ M := by omega
  have hs_le : s ≤ M := by omega
  have hn_le : n ≤ N := by omega
  have hMN1 : 1 ≤ M * N := Nat.mul_pos (by omega) hN1
  have hM2N2_ge : 4 ≤ M ^ 2 * N ^ 2 := by
    calc 4 ≤ M ^ 2 := hM2_ge
      _ ≤ M ^ 2 * N ^ 2 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 N hN1)
  have hM3N2_ge : 8 ≤ M ^ 3 * N ^ 2 := by
    calc 8 ≤ M ^ 3 := hM3_ge
      _ ≤ M ^ 3 * N ^ 2 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 N hN1)
  have hM3N3_ge : 8 ≤ M ^ 3 * N ^ 3 := by
    calc 8 ≤ M ^ 3 := hM3_ge
      _ ≤ M ^ 3 * N ^ 3 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 N hN1)
  have hM4N3_ge : 16 ≤ M ^ 4 * N ^ 3 := by
    calc 16 ≤ M ^ 4 := hM4_ge
      _ ≤ M ^ 4 * N ^ 3 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 N hN1)
  have hM4N4_ge : 16 ≤ M ^ 4 * N ^ 4 := by
    calc 16 ≤ M ^ 4 := hM4_ge
      _ ≤ M ^ 4 * N ^ 4 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 4 N hN1)
  have hMN_le_M2N2 : M * N ≤ M ^ 2 * N ^ 2 := Nat.mul_le_mul hM_le2 hN_le2
  have hM2N2_le_M3N2 : M ^ 2 * N ^ 2 ≤ M ^ 3 * N ^ 2 := Nat.mul_le_mul_right _ hM2_le3
  have hM3N2_le_M3N3 : M ^ 3 * N ^ 2 ≤ M ^ 3 * N ^ 3 := Nat.mul_le_mul_left _ hN2_le3
  have hM3N3_le_M4N3 : M ^ 3 * N ^ 3 ≤ M ^ 4 * N ^ 3 := Nat.mul_le_mul_right _ hM3_le4
  have hM4N3_le_M4N4 : M ^ 4 * N ^ 3 ≤ M ^ 4 * N ^ 4 := Nat.mul_le_mul_left _ hN3_le4
  have hMN_le_M3N3 : M * N ≤ M ^ 3 * N ^ 3 := le_trans hMN_le_M2N2 (le_trans hM2N2_le_M3N2 hM3N2_le_M3N3)
  have hMN_le_M4N3 : M * N ≤ M ^ 4 * N ^ 3 := le_trans hMN_le_M3N3 hM3N3_le_M4N3
  have hN2_le_M2N2 : N ^ 2 ≤ M ^ 2 * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hM2_le_M2N2 : M ^ 2 ≤ M ^ 2 * N ^ 2 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 N hN1)
  have hM_le_MN : M ≤ M * N := Nat.le_mul_of_pos_right _ hN1
  have hN_le_MN : N ≤ M * N := Nat.le_mul_of_pos_left _ (by omega)
  have hnB : n * (B + 1) ≤ M * N := by
    have : B + 1 ≤ M := by omega
    calc n * (B + 1) ≤ N * M := Nat.mul_le_mul hn_le this
      _ = M * N := mul_comm N M
  have hsN : s * N ≤ M * N := Nat.mul_le_mul_right N hs_le
  have hsn : s * n ≤ M * N := Nat.mul_le_mul hs_le hn_le
  have hsB : s * (B + 1) ≤ M ^ 2 := by
    have : B + 1 ≤ M := by omega
    calc s * (B + 1) ≤ M * M := Nat.mul_le_mul hs_le this
      _ = M ^ 2 := (sq M).symm
  have hgb_b : B * (n * (2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
      s * (2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
      16 * s * n + 10 * n + 10 * s + 10 * B + 80) ≤ 100 * (M ^ 4 * N ^ 3) := by
    have ha : n * (2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40) ≤ 25 * (M ^ 3 * N ^ 3) := by
      have h2 : 2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40 ≤ 25 * (M ^ 3 * N ^ 2) := by
        rw [mul_assoc 2 n (B + 1)]; omega
      calc n * _ ≤ N * (25 * (M ^ 3 * N ^ 2)) := Nat.mul_le_mul hn_le h2
        _ = 25 * (M ^ 3 * N ^ 3) := by ring
    have hb' : s * (2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50) ≤ 45 * (M ^ 3 * N ^ 3) := by
      have h3 : 2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50 ≤ 45 * (M ^ 2 * N ^ 2) := by
        rw [mul_assoc 2 s N, mul_assoc 2 s (B + 1)]; omega
      calc s * _ ≤ M * (45 * (M ^ 2 * N ^ 2)) := Nat.mul_le_mul hs_le h3
        _ = 45 * (M ^ 3 * N ^ 2) := by ring
        _ ≤ 45 * (M ^ 3 * N ^ 3) := Nat.mul_le_mul_left 45 hM3N2_le_M3N3
    have h4MN : 4 * (M * N) ≤ M ^ 3 * N ^ 3 := by
      calc 4 * (M * N) ≤ M ^ 2 * (M * N) := Nat.mul_le_mul_right _ hM2_ge
        _ = M ^ 3 * N := by ring
        _ ≤ M ^ 3 * N ^ 3 := Nat.mul_le_mul_left _ (le_trans hN_le2 hN2_le3)
    have hc' : 16 * s * n + 10 * n + 10 * s + 10 * B + 80 ≤ 30 * (M ^ 3 * N ^ 3) := by
      rw [mul_assoc 16 s n]; omega
    calc B * _ ≤ M * (100 * (M ^ 3 * N ^ 3)) := Nat.mul_le_mul hB_le (by omega)
      _ = 100 * (M ^ 4 * N ^ 3) := by ring
  have hgb_tot : n * (B * (n * (2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
      s * (2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
      16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
      2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50) + 3 * n + 10 ≤ 115 * (M ^ 4 * N ^ 4) := by
    have h4MN4 : 4 * (M * N) ≤ M ^ 4 * N ^ 3 := by
      calc 4 * (M * N) ≤ M ^ 2 * (M * N) := Nat.mul_le_mul_right _ hM2_ge
        _ = M ^ 3 * N := by ring
        _ ≤ M ^ 4 * N ^ 3 := Nat.mul_le_mul hM3_le4 (le_trans hN_le2 hN2_le3)
    have hrem : 2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50 ≤ 10 * (M ^ 4 * N ^ 3) := by
      rw [mul_assoc 2 n (B + 1), mul_assoc 4 s n]; omega
    have hinner : B * (n * (2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
        s * (2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
        16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
        2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50 ≤ 110 * (M ^ 4 * N ^ 3) := by
      calc _ = B * (n * (2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
                s * (2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
                16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
                (2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50) := by ring
        _ ≤ 100 * (M ^ 4 * N ^ 3) + 10 * (M ^ 4 * N ^ 3) := Nat.add_le_add hgb_b hrem
        _ = 110 * (M ^ 4 * N ^ 3) := by ring
    have h1 : n * (B * (n * (2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
        s * (2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
        16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
        2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50) ≤ N * (110 * (M ^ 4 * N ^ 3)) :=
      Nat.mul_le_mul hn_le hinner
    have h2 : N * (110 * (M ^ 4 * N ^ 3)) = 110 * (M ^ 4 * N ^ 4) := by ring
    have h3 : 3 * n + 10 ≤ 5 * (M ^ 4 * N ^ 4) := by omega
    calc _ = n * (B * (n * (2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
              s * (2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
              16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
              2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50) + (3 * n + 10) := by ring
      _ ≤ 110 * (M ^ 4 * N ^ 4) + 5 * (M ^ 4 * N ^ 4) := Nat.add_le_add (h2 ▸ h1) h3
      _ = 115 * (M ^ 4 * N ^ 4) := by ring
  have hbp_tot : n * (n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) + 4 * n * (B + 1) + 2 * n * N + 12 * n + 2 * B + 40) +
      n * (B + 1) + 4 * n + 20 ≤ 17 * (M ^ 4 * N ^ 4) := by
    have hM4N_ge : 16 ≤ M ^ 4 * N := le_trans hM4_ge (Nat.le_mul_of_pos_right _ hN1)
    have hMN_le_M4N : M * N ≤ M ^ 4 * N := Nat.mul_le_mul_right N (le_trans hM_le2 (le_trans hM2_le3 hM3_le4))
    have hM4N2_ge : 16 ≤ M ^ 4 * N ^ 2 := le_trans hM4_ge (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 N hN1))
    have hN2_le_M4N2 : N ^ 2 ≤ M ^ 4 * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have hMN_le_M4N2 : M * N ≤ M ^ 4 * N ^ 2 := le_trans hMN_le_M4N (Nat.mul_le_mul_left _ hN_le2)
    have h8MN : 8 * (M * N) ≤ M ^ 4 * N ^ 2 := by
      calc 8 * (M * N) ≤ M ^ 3 * (M * N) := Nat.mul_le_mul_right _ hM3_ge
        _ = M ^ 4 * N := by ring
        _ ≤ M ^ 4 * N ^ 2 := Nat.mul_le_mul_left _ hN_le2
    have h1 : 2 * n * (B + 1) + 8 * n + 4 * B + 30 ≤ 7 * (M ^ 4 * N) := by
      have h8MN1 : 8 * (M * N) ≤ M ^ 4 * N := by
        calc 8 * (M * N) ≤ M ^ 3 * (M * N) := Nat.mul_le_mul_right _ hM3_ge
          _ = M ^ 4 * N := by ring
      rw [mul_assoc 2 n (B + 1)]; omega
    have h2 : n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) ≤ 7 * (M ^ 4 * N ^ 2) := by
      calc n * _ ≤ N * (7 * (M ^ 4 * N)) := Nat.mul_le_mul hn_le h1
        _ = 7 * (M ^ 4 * N ^ 2) := by ring
    have h3 : 4 * n * (B + 1) + 2 * n * N + 12 * n + 2 * B + 40 ≤ 7 * (M ^ 4 * N ^ 2) := by
      have h2nN : 2 * n * N ≤ 2 * N ^ 2 := by
        calc 2 * n * N = 2 * (n * N) := by ring
          _ ≤ 2 * (N * N) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N hn_le)
          _ = 2 * N ^ 2 := by ring
      rw [mul_assoc 4 n (B + 1)]; omega
    have h4 : n * (n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) + 4 * n * (B + 1) + 2 * n * N + 12 * n + 2 * B + 40) ≤
        14 * (M ^ 4 * N ^ 3) := by
      have h23 : n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) + 4 * n * (B + 1) + 2 * n * N + 12 * n + 2 * B + 40 ≤
          14 * (M ^ 4 * N ^ 2) := by
        calc _ = n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) + (4 * n * (B + 1) + 2 * n * N + 12 * n + 2 * B + 40) := by ring
          _ ≤ 7 * (M ^ 4 * N ^ 2) + 7 * (M ^ 4 * N ^ 2) := Nat.add_le_add h2 h3
          _ = 14 * (M ^ 4 * N ^ 2) := by ring
      calc n * _ ≤ N * (14 * (M ^ 4 * N ^ 2)) := Nat.mul_le_mul hn_le h23
        _ = 14 * (M ^ 4 * N ^ 3) := by ring
    have h5 : n * (B + 1) + 4 * n + 20 ≤ 3 * (M ^ 4 * N ^ 4) := by
      have h4MN4 : 4 * (M * N) ≤ M ^ 4 * N ^ 4 := by
        calc 4 * (M * N) ≤ M ^ 2 * (M * N) := Nat.mul_le_mul_right _ hM2_ge
          _ = M ^ 3 * N := by ring
          _ ≤ M ^ 4 * N ^ 4 := Nat.mul_le_mul hM3_le4 (le_trans hN_le2 (le_trans hN2_le3 hN3_le4))
      omega
    calc _ = n * (n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) + 4 * n * (B + 1) + 2 * n * N + 12 * n + 2 * B + 40) +
              (n * (B + 1) + 4 * n + 20) := by ring
      _ ≤ 14 * (M ^ 4 * N ^ 4) + 3 * (M ^ 4 * N ^ 4) :=
          Nat.add_le_add (le_trans h4 (Nat.mul_le_mul_left 14 hM4N3_le_M4N4)) h5
      _ = 17 * (M ^ 4 * N ^ 4) := by ring
  have hcc_tot : 20 * N ^ 4 + 30 + 1 + (2 * m + 2) ≤ 17 * (M ^ 4 * N ^ 4) := by
    have hN4_le : 16 * N ^ 4 ≤ M ^ 4 * N ^ 4 := Nat.mul_le_mul_right _ hM4_ge
    have hnn : n * n ≤ N ^ 4 := by
      have : n * n ≤ N ^ 2 := by
        calc n * n ≤ N * N := Nat.mul_le_mul hn_le hn_le
          _ = N ^ 2 := (sq N).symm
      omega
    omega
  have hrhs : 150 * (B + s + 1) ^ 4 * (n + 1) ^ 4 = 150 * (M ^ 4 * N ^ 4) := by dsimp only [M, N]; ring
  rw [hrhs]
  have h1 : 1 ≤ M ^ 4 * N ^ 4 := by omega
  have hsum : 1 +
      (n * (B * (n * (2 * n * (B + 1) + 6 * N ^ 2 + 2 * s + 4 * n + 4 * B + 40) +
                 s * (2 * s * N + 2 * s * (B + 1) + 6 * N ^ 2 + 6 * s + 6 * n + 4 * B + 50) +
                 16 * s * n + 10 * n + 10 * s + 10 * B + 80) +
            2 * n * (B + 1) + 4 * s * n + 10 * B + 2 * n + 50) + 3 * n + 10) +
      (n * (n * (2 * n * (B + 1) + 8 * n + 4 * B + 30) + 4 * n * (B + 1) + 2 * n * N + 12 * n + 2 * B + 40) +
       n * (B + 1) + 4 * n + 20) +
      (20 * N ^ 4 + 30 + 1 + (2 * m + 2)) ≤ 150 * (M ^ 4 * N ^ 4) := by
    calc _ ≤ M ^ 4 * N ^ 4 + 115 * (M ^ 4 * N ^ 4) + 17 * (M ^ 4 * N ^ 4) + 17 * (M ^ 4 * N ^ 4) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 hgb_tot) hbp_tot) hcc_tot
      _ = 150 * (M ^ 4 * N ^ 4) := by ring
  simpa only [Nat.add_assoc] using hsum

private lemma reaches_evalCand (δ : Tolerance) (input : Input)
    (S : Fin (paramS (paramB δ.val.num.natAbs δ.val.den)) → Fin input.1)
    (g : Fin (paramS (paramB δ.val.num.natAbs δ.val.den)) → ℕ)
    (hg : ∀ j, g j < paramB δ.val.num.natAbs δ.val.den)
    (bestP : Perm (Fin input.1)) (bestC : ℕ) (hbc : bestC ≤ input.1 * input.1) (v0 : Reg) :
    let B := paramB δ.val.num.natAbs δ.val.den
    let s := paramS B
    let π := permOfBuckets (greedyBuckets B input.2 S g)
    let c := cost input.2 π
    let nextP := if c < bestC then π else bestP
    let nextC := if c < bestC then c else bestC
    ∃ v', Reaches
      ⟨some .p3Loop, v0, p3State δ input (List.ofFn fun i => (S i).val) (List.ofFn g)
        (List.ofFn fun v => (bestP v).val) bestC⟩
      ⟨some (.incOdomLoop .kG .kB .p3AfterIncG), v',
        p3State δ input (List.ofFn fun i => (S i).val) (List.ofFn g)
          (List.ofFn fun v => (nextP v).val) nextC⟩
      (200 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4) := by
  intro B s π c nextP nextC
  have hB : 0 < B := paramB_pos _ _
  let SList := List.ofFn fun i => (S i).val
  let gList := List.ofFn g
  let bestPList := List.ofFn fun v : Fin input.1 => (bestP v).val
  let PList := List.ofFn fun v : Fin input.1 => (π v).val
  let st0 := p3State δ input SList gList bestPList bestC
  have hst1 : Reaches ⟨some .p3Loop, v0, st0⟩ ⟨some .gbLoopU, v0, st0⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v1, hgb⟩ := reaches_greedyBuckets hB input.2 S g hg v0 st0
    (by simp [st0, p3State]) (by simp [st0, p3State]) (by simp [st0, p3State, B])
    (by simp [st0, p3State]) (by simp [st0, p3State, SList]) (by simp [st0, p3State, gList])
    (by simp [st0, p3State]) (by simp [st0, p3State]) (by simp [st0, p3State])
    (by simp [st0, p3State]) (by simp [st0, p3State]) (by simp [st0, p3State]) (by simp [st0, p3State])
    (by simp [st0, p3State]) (by simp [st0, p3State])
    (by simp [st0, p3State]) (by simp [st0, p3State]) (by simp [st0, p3State]) (by simp [st0, p3State])
  let st1 := Function.update st0 .kBuckets (encList (List.ofFn (greedyBuckets B input.2 S g)))
  obtain ⟨v2, hbp⟩ := reaches_bucketsToPerm (B := B) (greedyBuckets B input.2 S g)
    (fun v => (greedyBuckets_step_opt hB input.2 S g v).1) v1 st1
    (by simp [st1, st0, p3State]) (by simp [st1]) (by simp [st1, st0, p3State])
    (by simp [st1, st0, p3State]) (by simp [st1, st0, p3State]) (by simp [st1, st0, p3State])
    (by simp [st1, st0, p3State]) (by simp [st1, st0, p3State]) (by simp [st1, st0, p3State]) (by simp [st1, st0, p3State])
  let st2 := Function.update (Function.update st1 .kBuckets []) .kPerm (encList PList)
  obtain ⟨v3, hcc⟩ := reaches_computeCost true input.2 π v2 st2
    (by simp [st2, PList]) (by simp [st2, st1, st0, p3State])
    (by simp [st2, st1, st0, p3State]) (by simp [st2, st1, st0, p3State])
    (by simp [st2, st1, st0, p3State]) (by simp [st2, st1, st0, p3State])
    (by simp [st2, st1, st0, p3State]) (by simp [st2, st1, st0, p3State])
    (by simp [st2, st1, st0, p3State]) (by simp [st2, st1, st0, p3State])
    (by simp [st2, st1, st0, p3State]) (by simp [st2, st1, st0, p3State])
  let st3 := Function.update st2 .kCurCost (uList c)
  have hst4 : Reaches ⟨some (.ret .ecGotCost), v3, st3⟩ ⟨some (.cmpU1 .kCurCost .kBestCost .ecCmpCost), v3, st3⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v4, hcmp, hcm⟩ := reaches_cmpU (a := .kCurCost) (b := .kBestCost) (by decide) (by decide) (by decide)
    .ecCmpCost v3 st3 c bestC (by simp [st3]) (by simp [st3, st2, st1, st0, p3State])
    (by simp [st3, st2, st1, st0, p3State])
  have hc_le : c ≤ input.1 * input.1 := cost_le_sq input.2 π
  have hPenc : (encList PList).length ≤ input.1 * (input.1 + 1) := by
    have h1 := encList_length_le (L := PList) (M := input.1) (fun x hx => by
      simp only [PList, List.mem_ofFn] at hx; obtain ⟨w, rfl⟩ := hx; exact le_of_lt (π w).isLt)
    have hlen : PList.length = input.1 := by simp [PList]
    simpa [hlen] using h1
  have hBPenc : (encList bestPList).length ≤ input.1 * (input.1 + 1) := by
    have h1 := encList_length_le (L := bestPList) (M := input.1) (fun x hx => by
      simp only [bestPList, List.mem_ofFn] at hx; obtain ⟨w, rfl⟩ := hx; exact le_of_lt (bestP w).isLt)
    have hlen : bestPList.length = input.1 := by simp [bestPList]
    simpa [hlen] using h1
  have hpre : Reaches ⟨some .p3Loop, v0, st0⟩ ⟨some (.ret .ecCmpCost), v4, st3⟩
      (150 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4) := by
    have hcomb := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans hst1 hgb) hbp) hcc) hst4) hcm
    exact reaches_mono hcomb (evalCand_pre_bound B s input.1 (min c bestC) hB (le_trans (min_le_left _ _) hc_le))
  by_cases hlt : c < bestC
  · have hcmp_lt : (v4.cmp == .lt) = true := by rw [hcmp, Nat.compare_eq_lt.mpr hlt]; rfl
    have hst5 : Reaches ⟨some (.ret .ecCmpCost), v4, st3⟩ ⟨some (.clear .kBestCost .ecUpdClrBC), v4, st3⟩ 1 := by
      apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_lt]; rfl
    obtain ⟨v5, hcl1⟩ := reaches_clear .kBestCost .ecUpdClrBC v4 st3
    let st4 := Function.update st3 .kBestCost []
    have hst6 : Reaches ⟨some (.ret .ecUpdClrBC), v5, st4⟩ ⟨some (.revMove .kCurCost .kBestCost .ecUpdMovC), v5, st4⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v6, hmv1⟩ := reaches_revMove (by decide : K.kCurCost ≠ K.kBestCost) .ecUpdMovC v5 st4
    let st5 := Function.update (Function.update st4 .kCurCost []) .kBestCost ((st4 .kCurCost).reverse ++ st4 .kBestCost)
    have hst7 : Reaches ⟨some (.ret .ecUpdMovC), v6, st5⟩ ⟨some (.clear .kBestPerm .ecUpdClrBP), v6, st5⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v7, hcl2⟩ := reaches_clear .kBestPerm .ecUpdClrBP v6 st5
    let st6 := Function.update st5 .kBestPerm []
    have hst8 : Reaches ⟨some (.ret .ecUpdClrBP), v7, st6⟩ ⟨some (.revMove .kPerm .kArrT .ecUpdMovP1), v7, st6⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v8, hmv2⟩ := reaches_revMove (by decide : K.kPerm ≠ K.kArrT) .ecUpdMovP1 v7 st6
    let st7 := Function.update (Function.update st6 .kPerm []) .kArrT ((st6 .kPerm).reverse ++ st6 .kArrT)
    have hst9 : Reaches ⟨some (.ret .ecUpdMovP1), v8, st7⟩ ⟨some (.revMove .kArrT .kBestPerm .ecUpdMovP2), v8, st7⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v9, hmv3⟩ := reaches_revMove (by decide : K.kArrT ≠ K.kBestPerm) .ecUpdMovP2 v8 st7
    let st8 := Function.update (Function.update st7 .kArrT []) .kBestPerm ((st7 .kArrT).reverse ++ st7 .kBestPerm)
    have hseq : st8 = p3State δ input SList gList (List.ofFn fun v => (nextP v).val) nextC := by
      funext k; cases k <;> simp [st8, st7, st6, st5, st4, st3, st2, st1, st0, p3State, nextP, nextC, hlt, uList, PList]
    have hst10 : Reaches ⟨some (.ret .ecUpdMovP2), v9, st8⟩
        ⟨some (.incOdomLoop .kG .kB .p3AfterIncG), v9,
          p3State δ input SList gList (List.ofFn fun v => (nextP v).val) nextC⟩ 1 := by
      rw [← hseq]; apply reaches_step; rfl
    have hl1 : (st3 .kBestCost).length ≤ input.1 * input.1 := by simp [st3, st2, st1, st0, p3State, uList]; exact hbc
    have hl2 : (st4 .kCurCost).length ≤ input.1 * input.1 := by simp [st4, st3, uList]; exact hc_le
    have hl3 : (st5 .kBestPerm).length ≤ input.1 * (input.1 + 1) := by simp [st5, st4, st3, st2, st1, st0, p3State]; exact hBPenc
    have hl4 : (st6 .kPerm).length ≤ input.1 * (input.1 + 1) := by simp [st6, st5, st4, st3, st2]; exact hPenc
    have hl5 : (st7 .kArrT).length ≤ input.1 * (input.1 + 1) := by simp [st7, st6, st5, st4, st3, st2, st1, st0, p3State]; exact hPenc
    have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
      (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
        (reaches_trans hpre hst5) hcl1) hst6) hmv1) hst7) hcl2) hst8) hmv2) hst9) hmv3) hst10
    exact ⟨v9, reaches_mono htot (by
      have hM : 2 ≤ B + s + 1 := by omega
      have hM4 : 16 ≤ (B + s + 1) ^ 4 := calc 16 = 2 ^ 4 := by decide
        _ ≤ (B + s + 1) ^ 4 := Nat.pow_le_pow_left hM 4
      have hN1 : 1 ≤ (input.1 + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      have hN2 : input.1 * (input.1 + 1) ≤ (input.1 + 1) ^ 4 := by
        have h1 : input.1 * (input.1 + 1) ≤ (input.1 + 1) ^ 2 := by
          calc input.1 * (input.1 + 1) ≤ (input.1 + 1) * (input.1 + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = (input.1 + 1) ^ 2 := (sq _).symm
        have h2 : (input.1 + 1) ^ 2 ≤ (input.1 + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      have hNsq : input.1 * input.1 ≤ input.1 * (input.1 + 1) := Nat.mul_le_mul_left _ (by omega)
      have hMN : 16 * (input.1 + 1) ^ 4 ≤ (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 := Nat.mul_le_mul_right _ hM4
      have hadd : 150 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 + 50 * ((B + s + 1) ^ 4 * (input.1 + 1) ^ 4) =
          200 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 := by ring
      omega)⟩
  · have hcmp_nlt : (v4.cmp == .lt) = false := by
      have hge : bestC ≤ c := Nat.le_of_not_lt hlt
      by_cases heq : c = bestC
      · rw [hcmp, heq, Nat.compare_eq_eq.mpr rfl]; rfl
      · rw [hcmp, Nat.compare_eq_gt.mpr (by omega)]; rfl
    have hst5 : Reaches ⟨some (.ret .ecCmpCost), v4, st3⟩ ⟨some (.clear .kCurCost .ecSkipClrC), v4, st3⟩ 1 := by
      apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hcmp_nlt]; rfl
    obtain ⟨v5, hcl1⟩ := reaches_clear .kCurCost .ecSkipClrC v4 st3
    let st4 := Function.update st3 .kCurCost []
    have hst6 : Reaches ⟨some (.ret .ecSkipClrC), v5, st4⟩ ⟨some (.clear .kPerm .ecSkipClrP), v5, st4⟩ 1 := by
      apply reaches_step; rfl
    obtain ⟨v6, hcl2⟩ := reaches_clear .kPerm .ecSkipClrP v5 st4
    let st5 := Function.update st4 .kPerm []
    have hseq : st5 = p3State δ input SList gList (List.ofFn fun v => (nextP v).val) nextC := by
      funext k; cases k <;> simp [st5, st4, st3, st2, st1, st0, p3State, nextP, nextC, hlt, bestPList]
    have hst7 : Reaches ⟨some (.ret .ecSkipClrP), v6, st5⟩
        ⟨some (.incOdomLoop .kG .kB .p3AfterIncG), v6,
          p3State δ input SList gList (List.ofFn fun v => (nextP v).val) nextC⟩ 1 := by
      rw [← hseq]; apply reaches_step; rfl
    have hl1 : (st3 .kCurCost).length ≤ input.1 * input.1 := by simp [st3, uList]; exact hc_le
    have hl2 : (st4 .kPerm).length ≤ input.1 * (input.1 + 1) := by simp [st4, st3, st2]; exact hPenc
    have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans hpre hst5) hcl1) hst6) hcl2) hst7
    exact ⟨v6, reaches_mono htot (by
      have hM : 2 ≤ B + s + 1 := by omega
      have hM4 : 16 ≤ (B + s + 1) ^ 4 := calc 16 = 2 ^ 4 := by decide
        _ ≤ (B + s + 1) ^ 4 := Nat.pow_le_pow_left hM 4
      have hN1 : 1 ≤ (input.1 + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      have hN2 : input.1 * (input.1 + 1) ≤ (input.1 + 1) ^ 4 := by
        have h1 : input.1 * (input.1 + 1) ≤ (input.1 + 1) ^ 2 := by
          calc input.1 * (input.1 + 1) ≤ (input.1 + 1) * (input.1 + 1) := Nat.mul_le_mul_right _ (by omega)
            _ = (input.1 + 1) ^ 2 := (sq _).symm
        have h2 : (input.1 + 1) ^ 2 ≤ (input.1 + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      have hNsq : input.1 * input.1 ≤ input.1 * (input.1 + 1) := Nat.mul_le_mul_left _ (by omega)
      have hMN : 16 * (input.1 + 1) ^ 4 ≤ (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 := Nat.mul_le_mul_right _ hM4
      have hadd : 150 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 + 50 * ((B + s + 1) ^ 4 * (input.1 + 1) ^ 4) =
          200 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 := by ring
      omega)⟩

private lemma odomG_time_bound (B s n Llen : ℕ) (hB : 0 < B) (hL : Llen ≤ s * (B + 1)) :
    3 * Llen + 4 * s * (B + 2) + 2 * B + 10 + 1 ≤ 50 * (B + s + 1) ^ 4 * (n + 1) ^ 4 := by
  let M := B + s + 1
  have hM2 : 2 ≤ M := by omega
  have hM4 : 16 ≤ M ^ 4 := calc 16 = 2 ^ 4 := by decide
    _ ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
  have hN4 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have h1 : s * (B + 1) ≤ M ^ 2 := by
    calc s * (B + 1) ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      _ = M ^ 2 := (sq M).symm
  have h2 : 4 * s * (B + 2) ≤ 8 * M ^ 2 := by
    calc 4 * s * (B + 2) = 4 * (s * (B + 2)) := by ring
      _ ≤ 4 * (M * (2 * M)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))
      _ = 8 * M ^ 2 := by ring
  have h3 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : M ≤ M ^ 4 := Nat.le_self_pow (by decide) M
  have h5 : M ^ 4 ≤ M ^ 4 * (n + 1) ^ 4 := Nat.le_mul_of_pos_right _ hN4
  have hrhs : 50 * (B + s + 1) ^ 4 * (n + 1) ^ 4 = 50 * (M ^ 4 * (n + 1) ^ 4) := by dsimp only [M]; ring
  rw [hrhs]; omega

private lemma odomS_time_bound (B s n Llen : ℕ) (hB : 0 < B) (hL : Llen ≤ s * (n + 1)) :
    3 * Llen + 4 * s * (n + 2) + 2 * n + 10 + 1 ≤ 30 * B ^ s * (B + s + 1) ^ 4 * (n + 1) ^ 4 := by
  let M := B + s + 1
  let N := n + 1
  have hBs : 1 ≤ B ^ s := pow_pos hB s
  have hM2 : 2 ≤ M := by omega
  have hM4 : 16 ≤ M ^ 4 := calc 16 = 2 ^ 4 := by decide
    _ ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
  have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have h1 : s * (n + 1) ≤ M * N := Nat.mul_le_mul_right (n + 1) (by omega)
  have h2 : 4 * s * (n + 2) ≤ 8 * (M * N) := by
    calc 4 * s * (n + 2) = 4 * (s * (n + 2)) := by ring
      _ ≤ 4 * (M * (2 * N)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))
      _ = 8 * (M * N) := by ring
  have h3 : M ≤ M ^ 4 := Nat.le_self_pow (by decide) M
  have h4 : N ≤ N ^ 4 := Nat.le_self_pow (by decide) N
  have h5 : M * N ≤ B ^ s * (M ^ 4 * N ^ 4) := by
    calc M * N ≤ M ^ 4 * N ^ 4 := Nat.mul_le_mul h3 h4
      _ ≤ B ^ s * (M ^ 4 * N ^ 4) := Nat.le_mul_of_pos_left _ hBs
  have h6 : 16 ≤ B ^ s * (M ^ 4 * N ^ 4) := by
    calc 16 ≤ M ^ 4 := hM4
      _ ≤ M ^ 4 * N ^ 4 := Nat.le_mul_of_pos_right _ hN4
      _ ≤ B ^ s * (M ^ 4 * N ^ 4) := Nat.le_mul_of_pos_left _ hBs
  have h7 : n ≤ M * N := le_trans (by omega : n ≤ N) (Nat.le_mul_of_pos_left N (by omega))
  have hrhs : 30 * B ^ s * (B + s + 1) ^ 4 * (n + 1) ^ 4 = 30 * (B ^ s * (M ^ 4 * N ^ 4)) := by
    dsimp only [M, N]; ring
  rw [hrhs]; omega

private lemma reaches_phase3 (δ : Tolerance) (input : Input) (hn : 0 < input.1) (v0 : Reg) :
    let B := paramB δ.val.num.natAbs δ.val.den
    let s := paramS B
    ∃ v', Reaches
      ⟨some .p3Loop, v0, p3State δ input (List.replicate s 0) (List.replicate s 0)
        (List.ofFn fun v : Fin input.1 => v.val) (cost input.2 1)⟩
      ⟨some .p4Next, v', fun k => match k with
        | .kN => uList input.1
        | .kAdj => adjList input.2
        | .kBestPerm => encList (denseRank δ input)
        | _ => []⟩
      (300 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) + 100) := by
  intro B s
  have hB : 0 < B := paramB_pos _ _
  let gStep := 250 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4
  have hLoopG : ∀ (S : Fin s → Fin input.1) (d idxG : ℕ) (bestP : Perm (Fin input.1)) (bestC : ℕ) (v : Reg),
      idxG + (d + 1) = B ^ s → bestC ≤ input.1 * input.1 →
      let res := bestOverG B s input.2 S (d + 1) idxG bestP bestC
      ∃ v', res.2 ≤ input.1 * input.1 ∧
        Reaches
          ⟨some .p3Loop, v, p3State δ input (List.ofFn fun i => (S i).val) (tupleList B s idxG)
            (List.ofFn fun x => (bestP x).val) bestC⟩
          ⟨some (.incOdomLoop .kS .kN .p3AfterIncS), v',
            p3State δ input (List.ofFn fun i => (S i).val) (List.replicate s 0)
              (List.ofFn fun x => (res.1 x).val) res.2⟩
          ((d + 1) * gStep) := by
    intro S d
    induction d with
    | zero =>
      intro idxG bestP bestC v hidx hbc
      have hidx_lt : idxG < B ^ s := by omega
      let g := tupleOfNat B s idxG
      let π := permOfBuckets (greedyBuckets B input.2 S g)
      let c := cost input.2 π
      let nextP := if c < bestC then π else bestP
      let nextC := if c < bestC then c else bestC
      have hnextC_le : nextC ≤ input.1 * input.1 := by
        dsimp only [nextC]; split_ifs
        · exact cost_le_sq input.2 π
        · exact hbc
      obtain ⟨v1, hev⟩ := reaches_evalCand δ input S g (fun j => tupleOfNat_lt hB j) bestP bestC hbc v
      let st1 := p3State δ input (List.ofFn fun i => (S i).val) (tupleList B s idxG)
        (List.ofFn fun x => (nextP x).val) nextC
      obtain ⟨v2, hvf, hinc⟩ := reaches_incOdom (arr := .kG) (base := .kB)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        .p3AfterIncG v1 st1 (tupleList B s idxG) B
        (by simp [st1, p3State]) (by simp [st1, p3State, B])
        (by simp [st1, p3State]) (by simp [st1, p3State]) (by simp [st1, p3State])
      have hodom : odomNext B (tupleList B s idxG) = (List.replicate s 0, true) := by
        rw [odomNext_tupleList hB idxG hidx_lt, if_neg (by omega)]
      rw [hodom] at hvf hinc
      have hseq : Function.update st1 .kG (encList (List.replicate s 0)) =
          p3State δ input (List.ofFn fun i => (S i).val) (List.replicate s 0)
            (List.ofFn fun x => (nextP x).val) nextC := by
        funext k; cases k <;> simp [st1, p3State]
      rw [hseq] at hinc
      have hst_br : Reaches ⟨some (.ret .p3AfterIncG), v2,
            p3State δ input (List.ofFn fun i => (S i).val) (List.replicate s 0)
              (List.ofFn fun x => (nextP x).val) nextC⟩
          ⟨some (.incOdomLoop .kS .kN .p3AfterIncS), v2,
            p3State δ input (List.ofFn fun i => (S i).val) (List.replicate s 0)
              (List.ofFn fun x => (nextP x).val) nextC⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hvf]; rfl
      have hres : bestOverG B s input.2 S 1 idxG bestP bestC = (nextP, nextC) := by
        simp only [bestOverG, nextP, nextC, π, c, g]; split_ifs <;> rfl
      have hGenc : (encList (tupleList B s idxG)).length ≤ s * (B + 1) := by
        have h1 := encList_length_le (L := tupleList B s idxG) (M := B) (fun x hx => by
          simp only [tupleList, List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact le_of_lt (tupleOfNat_lt hB j))
        have hlen : (tupleList B s idxG).length = s := by simp [tupleList]
        simpa [hlen] using h1
      have hGlen : (tupleList B s idxG).length = s := by simp [tupleList]
      have hodom_le : 3 * (encList (tupleList B s idxG)).length + 4 * (tupleList B s idxG).length * (B + 2) + 2 * B + 10 + 1 ≤
          50 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 := by
        rw [hGlen]; exact odomG_time_bound B s input.1 _ hB hGenc
      rw [hres]
      exact ⟨v2, hnextC_le, reaches_mono (reaches_trans (reaches_trans hev hinc) hst_br) (by
        have hsum : 200 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 + 50 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 = gStep := by
          dsimp only [gStep]; ring
        dsimp only [B, s] at hsum hodom_le ⊢
        simp only [Nat.zero_add, one_mul]; omega)⟩
    | succ d ih =>
      intro idxG bestP bestC v hidx hbc
      have hidx_lt : idxG < B ^ s := by omega
      let g := tupleOfNat B s idxG
      let π := permOfBuckets (greedyBuckets B input.2 S g)
      let c := cost input.2 π
      let nextP := if c < bestC then π else bestP
      let nextC := if c < bestC then c else bestC
      have hnextC_le : nextC ≤ input.1 * input.1 := by
        dsimp only [nextC]; split_ifs
        · exact cost_le_sq input.2 π
        · exact hbc
      obtain ⟨v1, hev⟩ := reaches_evalCand δ input S g (fun j => tupleOfNat_lt hB j) bestP bestC hbc v
      let st1 := p3State δ input (List.ofFn fun i => (S i).val) (tupleList B s idxG)
        (List.ofFn fun x => (nextP x).val) nextC
      obtain ⟨v2, hvf, hinc⟩ := reaches_incOdom (arr := .kG) (base := .kB)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        .p3AfterIncG v1 st1 (tupleList B s idxG) B
        (by simp [st1, p3State]) (by simp [st1, p3State, B])
        (by simp [st1, p3State]) (by simp [st1, p3State]) (by simp [st1, p3State])
      have hodom : odomNext B (tupleList B s idxG) = (tupleList B s (idxG + 1), false) := by
        rw [odomNext_tupleList hB idxG hidx_lt, if_pos (by omega)]
      rw [hodom] at hvf hinc
      have hseq : Function.update st1 .kG (encList (tupleList B s (idxG + 1))) =
          p3State δ input (List.ofFn fun i => (S i).val) (tupleList B s (idxG + 1))
            (List.ofFn fun x => (nextP x).val) nextC := by
        funext k; cases k <;> simp [st1, p3State]
      rw [hseq] at hinc
      have hst_br : Reaches ⟨some (.ret .p3AfterIncG), v2,
            p3State δ input (List.ofFn fun i => (S i).val) (tupleList B s (idxG + 1))
              (List.ofFn fun x => (nextP x).val) nextC⟩
          ⟨some .p3Loop, v2,
            p3State δ input (List.ofFn fun i => (S i).val) (tupleList B s (idxG + 1))
              (List.ofFn fun x => (nextP x).val) nextC⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hvf]; rfl
      obtain ⟨v3, hrec_le, hrec⟩ := ih (idxG + 1) nextP nextC v2 (by omega) hnextC_le
      have hres : bestOverG B s input.2 S (d + 2) idxG bestP bestC =
          bestOverG B s input.2 S (d + 1) (idxG + 1) nextP nextC := by
        simp only [bestOverG, nextP, nextC, π, c, g]; split_ifs <;> rfl
      have hGenc : (encList (tupleList B s idxG)).length ≤ s * (B + 1) := by
        have h1 := encList_length_le (L := tupleList B s idxG) (M := B) (fun x hx => by
          simp only [tupleList, List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact le_of_lt (tupleOfNat_lt hB j))
        have hlen : (tupleList B s idxG).length = s := by simp [tupleList]
        simpa [hlen] using h1
      have hGlen : (tupleList B s idxG).length = s := by simp [tupleList]
      have hodom_le : 3 * (encList (tupleList B s idxG)).length + 4 * (tupleList B s idxG).length * (B + 2) + 2 * B + 10 + 1 ≤
          50 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 := by
        rw [hGlen]; exact odomG_time_bound B s input.1 _ hB hGenc
      rw [hres]
      exact ⟨v3, hrec_le, reaches_mono (reaches_trans (reaches_trans (reaches_trans hev hinc) hst_br) hrec) (by
        have hsum : 200 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 + 50 * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 = gStep := by
          dsimp only [gStep]; ring
        have : (d + 1 + 1) * gStep = gStep + (d + 1) * gStep := by ring
        dsimp only [B, s] at hsum hodom_le ⊢; omega)⟩
  let sStep := 280 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4
  have hBs_pos : 0 < B ^ s := pow_pos hB s
  have hLoopS : ∀ (d idxS : ℕ) (bestP : Perm (Fin input.1)) (bestC : ℕ) (v : Reg),
      idxS + (d + 1) = input.1 ^ s → bestC ≤ input.1 * input.1 →
      let res := bestOverSG hn B s input.2 (d + 1) idxS bestP bestC
      ∃ v', res.2 ≤ input.1 * input.1 ∧
        Reaches
          ⟨some .p3Loop, v, p3State δ input (tupleList input.1 s idxS) (List.replicate s 0)
            (List.ofFn fun x => (bestP x).val) bestC⟩
          ⟨some (.clear .kS .p3ClrS), v',
            p3State δ input (List.replicate s 0) (List.replicate s 0)
              (List.ofFn fun x => (res.1 x).val) res.2⟩
          ((d + 1) * sStep) := by
    intro d
    induction d with
    | zero =>
      intro idxS bestP bestC v hidx hbc
      have hidx_lt : idxS < input.1 ^ s := by omega
      let S : Fin s → Fin input.1 := fun j => ⟨tupleOfNat input.1 s idxS j, tupleOfNat_lt hn j⟩
      have hSlist : (List.ofFn fun i => (S i).val) = tupleList input.1 s idxS := rfl
      have hG0 : List.replicate s 0 = tupleList B s 0 := (tupleList_zero hB).symm
      obtain ⟨v1, hresG_le, hG⟩ := hLoopG S (B ^ s - 1) 0 bestP bestC v (by omega) hbc
      have hBs_eq : B ^ s - 1 + 1 = B ^ s := by omega
      rw [hBs_eq] at hresG_le hG
      rw [hSlist, ← hG0] at hG
      let resG := bestOverG B s input.2 S (B ^ s) 0 bestP bestC
      let st1 := p3State δ input (tupleList input.1 s idxS) (List.replicate s 0)
        (List.ofFn fun x => (resG.1 x).val) resG.2
      obtain ⟨v2, hvf, hinc⟩ := reaches_incOdom (arr := .kS) (base := .kN)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        .p3AfterIncS v1 st1 (tupleList input.1 s idxS) input.1
        (by simp [st1, p3State]) (by simp [st1, p3State])
        (by simp [st1, p3State]) (by simp [st1, p3State]) (by simp [st1, p3State])
      have hodom : odomNext input.1 (tupleList input.1 s idxS) = (List.replicate s 0, true) := by
        rw [odomNext_tupleList hn idxS hidx_lt, if_neg (by omega)]
      rw [hodom] at hvf hinc
      have hseq : Function.update st1 .kS (encList (List.replicate s 0)) =
          p3State δ input (List.replicate s 0) (List.replicate s 0)
            (List.ofFn fun x => (resG.1 x).val) resG.2 := by
        funext k; cases k <;> simp [st1, p3State]
      rw [hseq] at hinc
      have hst_br : Reaches ⟨some (.ret .p3AfterIncS), v2,
            p3State δ input (List.replicate s 0) (List.replicate s 0)
              (List.ofFn fun x => (resG.1 x).val) resG.2⟩
          ⟨some (.clear .kS .p3ClrS), v2,
            p3State δ input (List.replicate s 0) (List.replicate s 0)
              (List.ofFn fun x => (resG.1 x).val) resG.2⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hvf]; rfl
      have hSenc : (encList (tupleList input.1 s idxS)).length ≤ s * (input.1 + 1) := by
        have h1 := encList_length_le (L := tupleList input.1 s idxS) (M := input.1) (fun x hx => by
          simp only [tupleList, List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact le_of_lt (tupleOfNat_lt hn j))
        have hlen : (tupleList input.1 s idxS).length = s := by simp [tupleList]
        simpa [hlen] using h1
      have hSlen : (tupleList input.1 s idxS).length = s := by simp [tupleList]
      have hodom_le : 3 * (encList (tupleList input.1 s idxS)).length + 4 * (tupleList input.1 s idxS).length * (input.1 + 2) + 2 * input.1 + 10 + 1 ≤
          30 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 := by
        rw [hSlen]; exact odomS_time_bound B s input.1 _ hB hSenc
      have hres : bestOverSG hn B s input.2 1 idxS bestP bestC = resG := rfl
      rw [hres]
      exact ⟨v2, hresG_le, reaches_mono (reaches_trans (reaches_trans hG hinc) hst_br) (by
        have hsum : B ^ s * gStep + 30 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 = sStep := by
          dsimp only [sStep, gStep]; ring
        omega)⟩
    | succ d ih =>
      intro idxS bestP bestC v hidx hbc
      have hidx_lt : idxS < input.1 ^ s := by omega
      let S : Fin s → Fin input.1 := fun j => ⟨tupleOfNat input.1 s idxS j, tupleOfNat_lt hn j⟩
      have hSlist : (List.ofFn fun i => (S i).val) = tupleList input.1 s idxS := rfl
      have hG0 : List.replicate s 0 = tupleList B s 0 := (tupleList_zero hB).symm
      obtain ⟨v1, hresG_le, hG⟩ := hLoopG S (B ^ s - 1) 0 bestP bestC v (by omega) hbc
      have hBs_eq : B ^ s - 1 + 1 = B ^ s := by omega
      rw [hBs_eq] at hresG_le hG
      rw [hSlist, ← hG0] at hG
      let resG := bestOverG B s input.2 S (B ^ s) 0 bestP bestC
      let st1 := p3State δ input (tupleList input.1 s idxS) (List.replicate s 0)
        (List.ofFn fun x => (resG.1 x).val) resG.2
      obtain ⟨v2, hvf, hinc⟩ := reaches_incOdom (arr := .kS) (base := .kN)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        .p3AfterIncS v1 st1 (tupleList input.1 s idxS) input.1
        (by simp [st1, p3State]) (by simp [st1, p3State])
        (by simp [st1, p3State]) (by simp [st1, p3State]) (by simp [st1, p3State])
      have hodom : odomNext input.1 (tupleList input.1 s idxS) = (tupleList input.1 s (idxS + 1), false) := by
        rw [odomNext_tupleList hn idxS hidx_lt, if_pos (by omega)]
      rw [hodom] at hvf hinc
      have hseq : Function.update st1 .kS (encList (tupleList input.1 s (idxS + 1))) =
          p3State δ input (tupleList input.1 s (idxS + 1)) (List.replicate s 0)
            (List.ofFn fun x => (resG.1 x).val) resG.2 := by
        funext k; cases k <;> simp [st1, p3State]
      rw [hseq] at hinc
      have hst_br : Reaches ⟨some (.ret .p3AfterIncS), v2,
            p3State δ input (tupleList input.1 s (idxS + 1)) (List.replicate s 0)
              (List.ofFn fun x => (resG.1 x).val) resG.2⟩
          ⟨some .p3Loop, v2,
            p3State δ input (tupleList input.1 s (idxS + 1)) (List.replicate s 0)
              (List.ofFn fun x => (resG.1 x).val) resG.2⟩ 1 := by
        apply reaches_step; rw [step_some, denseProg, retStmt, stepAux_branch, hvf]; rfl
      obtain ⟨v3, hrec_le, hrec⟩ := ih (idxS + 1) resG.1 resG.2 v2 (by omega) hresG_le
      have hSenc : (encList (tupleList input.1 s idxS)).length ≤ s * (input.1 + 1) := by
        have h1 := encList_length_le (L := tupleList input.1 s idxS) (M := input.1) (fun x hx => by
          simp only [tupleList, List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact le_of_lt (tupleOfNat_lt hn j))
        have hlen : (tupleList input.1 s idxS).length = s := by simp [tupleList]
        simpa [hlen] using h1
      have hSlen : (tupleList input.1 s idxS).length = s := by simp [tupleList]
      have hodom_le : 3 * (encList (tupleList input.1 s idxS)).length + 4 * (tupleList input.1 s idxS).length * (input.1 + 2) + 2 * input.1 + 10 + 1 ≤
          30 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 := by
        rw [hSlen]; exact odomS_time_bound B s input.1 _ hB hSenc
      have hres : bestOverSG hn B s input.2 (d + 2) idxS bestP bestC =
          bestOverSG hn B s input.2 (d + 1) (idxS + 1) resG.1 resG.2 := rfl
      rw [hres]
      exact ⟨v3, hrec_le, reaches_mono (reaches_trans (reaches_trans (reaches_trans hG hinc) hst_br) hrec) (by
        have hsum : B ^ s * gStep + 30 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4 = sStep := by
          dsimp only [sStep, gStep]; ring
        have : (d + 1 + 1) * sStep = sStep + (d + 1) * sStep := by ring
        omega)⟩
  -- Run hLoopS from idxS = 0 for input.1 ^ s iterations
  have hns_pos : 0 < input.1 ^ s := pow_pos hn s
  have hS0 : List.replicate s 0 = tupleList input.1 s 0 := (tupleList_zero hn).symm
  obtain ⟨v1, hres_le, hSrun⟩ := hLoopS (input.1 ^ s - 1) 0 1 (cost input.2 1) v0 (by omega) (cost_le_sq input.2 1)
  have hns_eq : input.1 ^ s - 1 + 1 = input.1 ^ s := by omega
  rw [hns_eq] at hres_le hSrun
  rw [← hS0] at hSrun
  let res := bestOverSG hn B s input.2 (input.1 ^ s) 0 1 (cost input.2 1)
  have hres_rank : (List.ofFn fun x : Fin input.1 => (res.1 x).val) = denseRank δ input := by
    unfold denseRank densePerm; rw [dif_pos hn]
  have h1_list : (List.ofFn fun v : Fin input.1 => ((1 : Perm (Fin input.1)) v).val) =
      (List.ofFn fun v : Fin input.1 => v.val) := rfl
  rw [h1_list, hres_rank] at hSrun
  -- Cleanup: .p3ClrS -> .p3ClrG -> .p3ClrB -> .p3ClrSlen -> .p3ClrBC -> .p4Next
  let st0 := p3State δ input (List.replicate s 0) (List.replicate s 0) (denseRank δ input) res.2
  obtain ⟨v2, hclS⟩ := reaches_clear .kS .p3ClrS v1 st0
  let st1 := Function.update st0 .kS []
  have hst1 : Reaches ⟨some (.ret .p3ClrS), v2, st1⟩ ⟨some (.clear .kG .p3ClrG), v2, st1⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v3, hclG⟩ := reaches_clear .kG .p3ClrG v2 st1
  let st2 := Function.update st1 .kG []
  have hst2 : Reaches ⟨some (.ret .p3ClrG), v3, st2⟩ ⟨some (.clear .kB .p3ClrB), v3, st2⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v4, hclB⟩ := reaches_clear .kB .p3ClrB v3 st2
  let st3 := Function.update st2 .kB []
  have hst3 : Reaches ⟨some (.ret .p3ClrB), v4, st3⟩ ⟨some (.clear .kSlen .p3ClrSlen), v4, st3⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v5, hclSL⟩ := reaches_clear .kSlen .p3ClrSlen v4 st3
  let st4 := Function.update st3 .kSlen []
  have hst4 : Reaches ⟨some (.ret .p3ClrSlen), v5, st4⟩ ⟨some (.clear .kBestCost .p3ClrBC), v5, st4⟩ 1 := by
    apply reaches_step; rfl
  obtain ⟨v6, hclBC⟩ := reaches_clear .kBestCost .p3ClrBC v5 st4
  let st5 := Function.update st4 .kBestCost []
  have hst5_eq : st5 = fun k => match k with
      | .kN => uList input.1
      | .kAdj => adjList input.2
      | .kBestPerm => encList (denseRank δ input)
      | _ => [] := by
    funext k; cases k <;> simp [st5, st4, st3, st2, st1, st0, p3State]
  have hst5 : Reaches ⟨some (.ret .p3ClrBC), v6, st5⟩
      ⟨some .p4Next, v6, fun k => match k with
        | .kN => uList input.1
        | .kAdj => adjList input.2
        | .kBestPerm => encList (denseRank δ input)
        | _ => []⟩ 1 := by
    rw [← hst5_eq]; apply reaches_step; rfl
  have hlS : (st0 .kS).length = s := by
    have : encList (List.replicate s 0) = List.replicate s .comma := by
      clear * -; induction s with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, encList, uList]; exact ih
    simp [st0, p3State, this]
  have hlG : (st1 .kG).length = s := by
    have : encList (List.replicate s 0) = List.replicate s .comma := by
      clear * -; induction s with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, encList, uList]; exact ih
    simp [st1, st0, p3State, this]
  have hlB : (st2 .kB).length = B := by simp [st2, st1, st0, p3State, B, uList]
  have hlSL : (st3 .kSlen).length = s := by simp [st3, st2, st1, st0, p3State, B, s, uList]
  have hlBC : (st4 .kBestCost).length ≤ input.1 * input.1 := by simp [st4, st3, st2, st1, st0, p3State, uList]; exact hres_le
  have hpow_ns : input.1 ^ s ≤ (input.1 + 1) ^ s := Nat.pow_le_pow_left (by omega) s
  have hpow_split : (input.1 + 1) ^ (s + 4) = (input.1 + 1) ^ s * (input.1 + 1) ^ 4 := pow_add _ s 4
  have hloop_le : input.1 ^ s * sStep ≤ 280 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) := by
    dsimp only [sStep]
    rw [hpow_split]
    calc input.1 ^ s * (280 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4)
        ≤ (input.1 + 1) ^ s * (280 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ 4) :=
          Nat.mul_le_mul_right _ hpow_ns
      _ = 280 * B ^ s * (B + s + 1) ^ 4 * ((input.1 + 1) ^ s * (input.1 + 1) ^ 4) := by ring
  have hclr_le : (st0 .kS).length + 1 + 1 + ((st1 .kG).length + 1) + 1 + ((st2 .kB).length + 1) + 1 +
      ((st3 .kSlen).length + 1) + 1 + ((st4 .kBestCost).length + 1) + 1 ≤
      20 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) + 100 := by
    rw [hlS, hlG, hlB, hlSL]
    have h1 : B + 3 * s ≤ 3 * (B + s + 1) := by omega
    have h2 : (B + s + 1) ≤ (B + s + 1) ^ 4 := Nat.le_self_pow (by decide) _
    have h3 : input.1 * input.1 ≤ (input.1 + 1) ^ (s + 4) := by
      have ha : input.1 * input.1 ≤ (input.1 + 1) ^ 2 := by nlinarith
      have hb : (input.1 + 1) ^ 2 ≤ (input.1 + 1) ^ (s + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h4 : 1 ≤ B ^ s := hBs_pos
    have h5 : 1 ≤ (input.1 + 1) ^ (s + 4) := Nat.one_le_pow _ _ (by omega)
    have h6 : 1 ≤ (B + s + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h7 : (B + s + 1) ^ 4 ≤ B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) := by
      calc (B + s + 1) ^ 4
          ≤ B ^ s * (B + s + 1) ^ 4 := Nat.le_mul_of_pos_left _ hBs_pos
        _ ≤ B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) := Nat.le_mul_of_pos_right _ h5
    have h8 : (input.1 + 1) ^ (s + 4) ≤ B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) := by
      have : 1 ≤ B ^ s * (B + s + 1) ^ 4 := Nat.mul_pos hBs_pos h6
      exact Nat.le_mul_of_pos_left _ this
    have h20 : 20 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) =
        20 * (B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4)) := by ring
    rw [h20]; omega
  have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
    (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans hSrun hclS) hst1) hclG) hst2)
      hclB) hst3) hclSL) hst4) hclBC) hst5
  exact ⟨v6, reaches_mono htot (by
    have h300 : 280 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) +
        20 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) =
        300 * B ^ s * (B + s + 1) ^ 4 * (input.1 + 1) ^ (s + 4) := by ring
    omega)⟩

private lemma initList_eq_initStacks (w : List Γ') :
    initList denseTM w = ⟨some denseTM.main, initReg, initStacks w⟩ := by
  dsimp only [initList, denseTM]
  exact congrArg (TM2.Cfg.mk _ _) (funext fun k : K => by
    by_cases hk : k = .kIn
    · subst k; rfl
    · simp only [hk, ↓reduceDIte, initStacks, ↓reduceIte])

private lemma haltList_eq (r : List Γ') :
    haltList denseTM r = ⟨none, initReg, fun k : K => if k = .kOut then r else []⟩ := by
  dsimp only [haltList, denseTM]
  exact congrArg (TM2.Cfg.mk _ _) (funext fun k : K => by
    by_cases hk : k = .kOut
    · subst k; rfl
    · simp only [hk, ↓reduceDIte, ↓reduceIte])

private noncomputable def densePoly (δ : Tolerance) : Polynomial ℕ :=
  let B := paramB δ.val.num.natAbs δ.val.den
  let s := paramS B
  let C := 500 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + 1) ^ 4 * B ^ s * (B + s + 1) ^ 4 + 1000
  Polynomial.C C * (Polynomial.X + 1) ^ (s + 4)

private lemma dense_total_bound_pos (num den B s n wlen : ℕ) (hB : 0 < B) (hnw : n + 1 ≤ wlen + 1) :
    (70 * (num + den + B ^ 4 + n + 1) ^ 4 + 200) +
    (300 * B ^ s * (B + s + 1) ^ 4 * (n + 1) ^ (s + 4) + 100) +
    (14 * (n + 1) * (n + 1) + 4 * n * n + 20) ≤
    (500 * (num + den + B ^ 4 + 1) ^ 4 * B ^ s * (B + s + 1) ^ 4 + 1000) * (wlen + 1) ^ (s + 4) := by
  let D := num + den + B ^ 4 + 1
  let P := D ^ 4
  let Q := B ^ s
  let R := (B + s + 1) ^ 4
  let W := (wlen + 1) ^ (s + 4)
  let K := P * Q * R * W
  have hBs : 1 ≤ Q := pow_pos hB s
  have hM1 : 1 ≤ P := Nat.one_le_pow 4 D (by dsimp only [D]; omega)
  have hM2 : 1 ≤ R := Nat.one_le_pow 4 _ (by omega)
  have hpow_le : (n + 1) ^ (s + 4) ≤ W := Nat.pow_le_pow_left hnw (s + 4)
  have hpow_pos : 1 ≤ W := Nat.one_le_pow _ _ (by omega)
  have hN4_le : (n + 1) ^ 4 ≤ (n + 1) ^ (s + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hD_add : num + den + B ^ 4 + n + 1 ≤ D * (n + 1) := by
    have hD1 : 1 ≤ D := by dsimp only [D]; omega
    calc num + den + B ^ 4 + n + 1 = D + n := by dsimp only [D]; omega
      _ ≤ D + n * D := Nat.add_le_add_left (Nat.le_mul_of_pos_right n hD1) D
      _ = D * (n + 1) := by ring
  have h1 : (num + den + B ^ 4 + n + 1) ^ 4 ≤ K := by
    have hBsM : 1 ≤ Q * R := Nat.mul_pos hBs hM2
    calc (num + den + B ^ 4 + n + 1) ^ 4
        ≤ (D * (n + 1)) ^ 4 := Nat.pow_le_pow_left hD_add 4
      _ = P * (n + 1) ^ 4 := mul_pow D (n + 1) 4
      _ ≤ P * W := Nat.mul_le_mul_left P (le_trans hN4_le hpow_le)
      _ ≤ (P * W) * (Q * R) := Nat.le_mul_of_pos_right _ hBsM
      _ = K := by dsimp only [K]; ac_rfl
  have h3 : Q * R * (n + 1) ^ (s + 4) ≤ K := by
    calc Q * R * (n + 1) ^ (s + 4)
        ≤ Q * R * W := Nat.mul_le_mul_left _ hpow_le
      _ ≤ P * (Q * R * W) := Nat.le_mul_of_pos_left _ hM1
      _ = K := by dsimp only [K]; ac_rfl
  have h4 : 14 * (n + 1) * (n + 1) + 4 * n * n ≤ 20 * K := by
    have hsq : (n + 1) * (n + 1) = (n + 1) ^ 2 := by ring
    have hnn : n * n ≤ (n + 1) ^ 2 := by
      calc n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (n + 1) ^ 2 := (sq _).symm
    have h24 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hmul : 1 ≤ P * Q * R := Nat.mul_pos (Nat.mul_pos hM1 hBs) hM2
    have hN4K : (n + 1) ^ 4 ≤ K := by
      calc (n + 1) ^ 4 ≤ W := le_trans hN4_le hpow_le
        _ ≤ (P * Q * R) * W := Nat.le_mul_of_pos_left W hmul
    calc 14 * (n + 1) * (n + 1) + 4 * n * n
        = 14 * (n + 1) ^ 2 + 4 * (n * n) := by rw [mul_assoc 14, hsq, mul_assoc 4]
      _ ≤ 14 * K + 4 * K := Nat.add_le_add (Nat.mul_le_mul_left 14 (le_trans h24 hN4K))
          (Nat.mul_le_mul_left 4 (le_trans hnn (le_trans h24 hN4K)))
      _ ≤ 20 * K := by omega
  have h1000 : 320 ≤ 1000 * W := by
    have : 1000 ≤ 1000 * W := Nat.le_mul_of_pos_right 1000 hpow_pos
    omega
  have hrhs : (500 * P * Q * R + 1000) * W = 500 * K + 1000 * W := by
    rw [add_mul]; congr 1; dsimp only [K]; ac_rfl
  calc (70 * (num + den + B ^ 4 + n + 1) ^ 4 + 200) +
       (300 * Q * R * (n + 1) ^ (s + 4) + 100) +
       (14 * (n + 1) * (n + 1) + 4 * n * n + 20)
      = 70 * (num + den + B ^ 4 + n + 1) ^ 4 +
        300 * (Q * R * (n + 1) ^ (s + 4)) +
        (14 * (n + 1) * (n + 1) + 4 * n * n) + 320 := by
          have h300 : 300 * Q * R * (n + 1) ^ (s + 4) = 300 * (Q * R * (n + 1) ^ (s + 4)) := by ac_rfl
          rw [h300]; omega
    _ ≤ 70 * K + 300 * K + 20 * K + 1000 * W :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h1) (Nat.mul_le_mul_left 300 h3)) h4) h1000
    _ ≤ 500 * K + 1000 * W := by omega
    _ = (500 * P * Q * R + 1000) * W := hrhs.symm

private lemma dense_total_bound_zero (num den B s wlen : ℕ) (hB : 0 < B) :
    (24 * (num + den + 1) ^ 2 + 100) + (14 * (0 + 1) * (0 + 1) + 4 * 0 * 0 + 20) ≤
    (500 * (num + den + B ^ 4 + 1) ^ 4 * B ^ s * (B + s + 1) ^ 4 + 1000) * (wlen + 1) ^ (s + 4) := by
  let D := num + den + B ^ 4 + 1
  let P := D ^ 4
  let Q := B ^ s
  let R := (B + s + 1) ^ 4
  let W := (wlen + 1) ^ (s + 4)
  let K := P * Q * R * W
  have hBs : 1 ≤ Q := pow_pos hB s
  have hM2 : 1 ≤ R := Nat.one_le_pow 4 _ (by omega)
  have hpow_pos : 1 ≤ W := Nat.one_le_pow _ _ (by omega)
  have hsq : (num + den + 1) ^ 2 ≤ P := by
    have h2 : (num + den + 1) ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (by dsimp only [D]; omega) 2
    have h3 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right (by dsimp only [D]; omega) (by decide)
    exact le_trans h2 h3
  have hD4K : P ≤ K := by
    have hmul : 1 ≤ Q * R * W := Nat.mul_pos (Nat.mul_pos hBs hM2) hpow_pos
    calc P ≤ P * (Q * R * W) := Nat.le_mul_of_pos_right P hmul
      _ = K := by dsimp only [K]; ac_rfl
  have h1000 : 134 ≤ 1000 * W := by
    have : 1000 ≤ 1000 * W := Nat.le_mul_of_pos_right 1000 hpow_pos
    omega
  have hrhs : (500 * P * Q * R + 1000) * W = 500 * K + 1000 * W := by
    rw [add_mul]; congr 1; dsimp only [K]; ac_rfl
  calc (24 * (num + den + 1) ^ 2 + 100) + (14 * (0 + 1) * (0 + 1) + 4 * 0 * 0 + 20)
      = 24 * (num + den + 1) ^ 2 + 134 := by omega
    _ ≤ 24 * K + 1000 * W := Nat.add_le_add (Nat.mul_le_mul_left 24 (le_trans hsq hD4K)) h1000
    _ ≤ 500 * K + 1000 * W := by omega
    _ = (500 * P * Q * R + 1000) * W := hrhs.symm

lemma denseTM_outputs_in_time (δ : Tolerance) (input : Input) :
    let w := encodeInput δ input
    let r := (denseRank δ input).flatMap encodeNatural
    Nonempty (TM2OutputsInTime denseAux.tm
      (w.map denseAux.inputAlphabet.symm) (some (r.map denseAux.outputAlphabet.symm))
      ((densePoly δ).eval w.length)) := by
  intro w r
  have hmap_w : w.map denseAux.inputAlphabet.symm = w := List.map_id w
  have hmap_r : r.map denseAux.outputAlphabet.symm = r := List.map_id r
  rw [hmap_w, hmap_r]
  let B := paramB δ.val.num.natAbs δ.val.den
  let s := paramS B
  let C := 500 * (δ.val.num.natAbs + δ.val.den + B ^ 4 + 1) ^ 4 * B ^ s * (B + s + 1) ^ 4 + 1000
  have hpoly : (densePoly δ).eval w.length = C * (w.length + 1) ^ (s + 4) := by
    simp [densePoly, C, B, s, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add]
  rw [hpoly]
  have hB : 0 < B := paramB_pos _ _
  have hBs : 1 ≤ B ^ s := pow_pos hB s
  have hM1 : 1 ≤ (δ.val.num.natAbs + δ.val.den + B ^ 4 + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hM2 : 1 ≤ (B + s + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hw_ge : input.1 ^ 2 + 3 ≤ w.length := encodeInput_length_ge δ input
  have hn_le_w : input.1 + 1 ≤ w.length + 1 := by nlinarith
  have hpow_le : (input.1 + 1) ^ (s + 4) ≤ (w.length + 1) ^ (s + 4) := Nat.pow_le_pow_left hn_le_w (s + 4)
  have hpow_pos : 1 ≤ (w.length + 1) ^ (s + 4) := Nat.one_le_pow _ _ (by omega)
  have hrank_le : ∀ x ∈ denseRank δ input, x ≤ input.1 := by
    intro x hx; simp only [denseRank, List.mem_ofFn] at hx
    obtain ⟨v, rfl⟩ := hx; exact le_of_lt (densePerm δ input v).isLt
  have hrank_len : (denseRank δ input).length = input.1 := by simp [denseRank]
  change Reaches (initList denseTM w) (haltList denseTM r) (C * (w.length + 1) ^ (s + 4))
  rw [initList_eq_initStacks, haltList_eq]
  by_cases hn : 0 < input.1
  · obtain ⟨v1, hp1⟩ := reaches_phase1_pos δ input hn
    obtain ⟨v2, hp3⟩ := reaches_phase3 δ input hn v1
    have hp4 := reaches_phase4 input.1 input.2 (denseRank δ input) v2 _ rfl hrank_le
    have htot := reaches_trans (reaches_trans hp1 hp3) hp4
    rw [hrank_len] at htot
    exact reaches_mono htot (dense_total_bound_pos δ.val.num.natAbs δ.val.den B s input.1 w.length hB hn_le_w)
  · have h0 : input.1 = 0 := by omega
    obtain ⟨v1, hp1⟩ := reaches_phase1_zero δ input h0
    have hrank0 : denseRank δ input = [] := by
      rw [← List.length_eq_zero_iff, hrank_len, h0]
    have hp4 := reaches_phase4 input.1 input.2 (denseRank δ input) v1 _ (by rw [hrank0]) hrank_le
    have htot := reaches_trans hp1 hp4
    have hlen0 : (denseRank δ input).length = 0 := by rw [hrank_len, h0]
    rw [hlen0, h0] at htot
    exact reaches_mono htot (dense_total_bound_zero δ.val.num.natAbs δ.val.den B s w.length hB)

end OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H2

theorem OMA.solution : OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1.H2 := by
  refine ⟨OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H2.denseAux,
    OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H2.denseRank,
    fun δ => ⟨OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H2.densePoly δ, fun input => ?_⟩⟩
  exact ⟨OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H2.denseTM_outputs_in_time δ input,
    fun _ => OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H2.densePerm_spec δ input⟩
