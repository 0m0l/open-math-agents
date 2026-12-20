import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1

/-! Universal directional rank-hitting, bowtie, and interior/hull halving
certificates for the Erdős–Szekeres induction step (n ≥ 7).

For any generic integer direction (dx, dy) on a realizable (2^(n-2)+1)-point
configuration satisfying the (n-1)-gon induction hypothesis:
1. Every rank k < n - 1 occurs in at least 2^(n-3) + 1 distinct vertices as the
   k-th vertex (in directional order) of some convex (n-1)-gon.
2. Consequently, by Pigeonhole on rank 0 (minima) and rank n - 2 (maxima),
   every generic direction admits a directional bowtie vertex that is
   simultaneously the directional minimum of one convex (n-1)-gon and the
   directional maximum of another convex (n-1)-gon.
3. For every point t (interior as well as hull) and every generic direction,
   at least one closed half-plane through t contains a convex (n-1)-gon, and
   both closed half-planes do whenever t is the directional median. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R4

open Finset

private lemma pow_two_split (n : ℕ) (hn : 7 ≤ n) :
    2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
  have h : n - 2 = (n - 3) + 1 := by omega
  rw [h, pow_succ, mul_comm]

private lemma exists_rank_elem {N : ℕ} (T : Finset (Fin N)) (f : Fin N → ℤ)
    (hinj : ∀ i j : Fin N, i ≠ j → f i ≠ f j)
    (k : ℕ) (hk : k < T.card) :
    ∃ p ∈ T, (T.filter (fun q => f q < f p)).card = k := by
  classical
  have hinjOn : Set.InjOn f (T : Set (Fin N)) := by
    intro a _ b _ hab
    by_contra hne
    exact hinj a b hne hab
  let imgs : Finset ℤ := T.image f
  have hcard : imgs.card = T.card := Finset.card_image_of_injOn hinjOn
  let emb : Fin T.card ↪o ℤ := imgs.orderEmbOfFin hcard
  let y : ℤ := emb ⟨k, hk⟩
  have hy_mem : y ∈ imgs := Finset.orderEmbOfFin_mem imgs hcard ⟨k, hk⟩
  rcases Finset.mem_image.mp hy_mem with ⟨p, hpT, hfp⟩
  refine ⟨p, hpT, ?_⟩
  have hfilt : (T.filter (fun q => f q < f p)).image f = imgs.filter (fun z => z < y) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, imgs, hfp]
    constructor
    · rintro ⟨q, ⟨hqT, hfq⟩, rfl⟩
      exact ⟨⟨q, hqT, rfl⟩, hfq⟩
    · rintro ⟨⟨q, hqT, rfl⟩, hfq⟩
      exact ⟨q, ⟨hqT, hfq⟩, rfl⟩
  have hinjFilt : Set.InjOn f ((T.filter (fun q => f q < f p)) : Set (Fin N)) :=
    hinjOn.mono (by intro q hq; exact (Finset.mem_filter.mp hq).1)
  rw [← Finset.card_image_of_injOn hinjFilt, hfilt]
  have himg_lt :
      imgs.filter (fun z => z < y) =
        (Finset.univ.filter (fun i : Fin T.card => i < ⟨k, hk⟩)).image emb := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz, hzlt⟩
      have hrange : z ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hz
      rcases hrange with ⟨i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      exact emb.lt_iff_lt.mp hzlt
    · rintro ⟨i, hilt, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem imgs hcard i, emb.lt_iff_lt.mpr hilt⟩
  rw [himg_lt, Finset.card_image_of_injective _ emb.injective]
  have hfin : (Finset.univ.filter (fun i : Fin T.card => i < ⟨k, hk⟩)).card = k := by
    have hbij :
        (Finset.univ.filter (fun i : Fin T.card => i < ⟨k, hk⟩)) =
          (Finset.range k).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hk⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hi
        exact ⟨i.1, Finset.mem_range.mpr hi, Fin.ext rfl⟩
      · rintro ⟨m, hm, hmi⟩
        have : i.1 = m := congrArg Fin.val hmi.symm
        rw [Fin.lt_def, this]
        exact Finset.mem_range.mp hm
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  exact hfin

private noncomputable def rankSet
    (n : ℕ)
    (col : Fin (2 ^ (n - 2) + 1) → Fin (2 ^ (n - 2) + 1) → Fin (2 ^ (n - 2) + 1) → Bool)
    (x y : Fin (2 ^ (n - 2) + 1) → ℤ)
    (dx dy : ℤ) (k : ℕ) : Finset (Fin (2 ^ (n - 2) + 1)) := by
  classical
  exact Finset.univ.filter (fun p : Fin (2 ^ (n - 2) + 1) =>
    ∃ T : Finset (Fin (2 ^ (n - 2) + 1)),
      T.card = n - 1 ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
        col a b c = col a b d ∧ col a c d = col b c d) ∧
      p ∈ T ∧
      (T.filter (fun q => dx * x q + dy * y q < dx * x p + dy * y p)).card = k)

private lemma rank_hitting_bound
    (n : ℕ) (hn : 7 ≤ n)
    (col : Fin (2 ^ (n - 2) + 1) → Fin (2 ^ (n - 2) + 1) → Fin (2 ^ (n - 2) + 1) → Bool)
    (x y : Fin (2 ^ (n - 2) + 1) → ℤ)
    (near : ∀ S : Finset (Fin (2 ^ (n - 2) + 1)), S.card = 2 ^ (n - 3) + 1 →
      ∃ T ⊆ S, T.card = n - 1 ∧
        ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
          col a b c = col a b d ∧ col a c d = col b c d)
    (dx dy : ℤ)
    (hgen : ∀ i j : Fin (2 ^ (n - 2) + 1), i ≠ j →
      dx * x i + dy * y i ≠ dx * x j + dy * y j)
    (k : ℕ) (hk : k < n - 1) :
    2 ^ (n - 3) + 1 ≤ (rankSet n col x y dx dy k).card := by
  let V := rankSet n col x y dx dy k
  change 2 ^ (n - 3) + 1 ≤ V.card
  by_contra hlt
  have hVlt : V.card ≤ 2 ^ (n - 3) := by omega
  have hcomp_card : 2 ^ (n - 3) + 1 ≤ (Finset.univ \ V).card := by
    have hsplit : (Finset.univ \ V).card + V.card = 2 ^ (n - 2) + 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : V.card ≤ 2 ^ (n - 2) + 1 := by
        calc V.card ≤ (Finset.univ : Finset (Fin (2 ^ (n - 2) + 1))).card :=
              Finset.card_le_card (Finset.subset_univ V)
        _ = 2 ^ (n - 2) + 1 := by simp
      omega
    have hpow := pow_two_split n hn
    omega
  rcases Finset.exists_subset_card_eq hcomp_card with ⟨S, hSsub, hScard⟩
  rcases near S hScard with ⟨T, hTsub, hTcard, hTpoly⟩
  have hkT : k < T.card := by omega
  rcases exists_rank_elem T (fun q => dx * x q + dy * y q) hgen k hkT with ⟨p, hpT, hprank⟩
  have hpV : p ∈ V := by
    simp only [V, rankSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨T, hTcard, hTpoly, hpT, hprank⟩
  have hpNotV : p ∉ V := (Finset.mem_sdiff.mp (hSsub (hTsub hpT))).2
  exact hpNotV hpV

private lemma bowtie_of_rank_hitting
    (n : ℕ) (hn : 7 ≤ n)
    (col : Fin (2 ^ (n - 2) + 1) → Fin (2 ^ (n - 2) + 1) → Fin (2 ^ (n - 2) + 1) → Bool)
    (x y : Fin (2 ^ (n - 2) + 1) → ℤ)
    (near : ∀ S : Finset (Fin (2 ^ (n - 2) + 1)), S.card = 2 ^ (n - 3) + 1 →
      ∃ T ⊆ S, T.card = n - 1 ∧
        ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
          col a b c = col a b d ∧ col a c d = col b c d)
    (dx dy : ℤ)
    (hgen : ∀ i j : Fin (2 ^ (n - 2) + 1), i ≠ j →
      dx * x i + dy * y i ≠ dx * x j + dy * y j) :
    ∃ b : Fin (2 ^ (n - 2) + 1),
      (∃ T₁ : Finset (Fin (2 ^ (n - 2) + 1)),
        T₁.card = n - 1 ∧
        (∀ a ∈ T₁, ∀ b' ∈ T₁, ∀ c ∈ T₁, ∀ d ∈ T₁, a < b' → b' < c → c < d →
          col a b' c = col a b' d ∧ col a c d = col b' c d) ∧
        b ∈ T₁ ∧ ∀ q ∈ T₁, dx * x b + dy * y b ≤ dx * x q + dy * y q) ∧
      (∃ T₂ : Finset (Fin (2 ^ (n - 2) + 1)),
        T₂.card = n - 1 ∧
        (∀ a ∈ T₂, ∀ b' ∈ T₂, ∀ c ∈ T₂, ∀ d ∈ T₂, a < b' → b' < c → c < d →
          col a b' c = col a b' d ∧ col a c d = col b' c d) ∧
        b ∈ T₂ ∧ ∀ q ∈ T₂, dx * x q + dy * y q ≤ dx * x b + dy * y b) := by
  classical
  let L := rankSet n col x y dx dy 0
  let R := rankSet n col x y dx dy (n - 2)
  have hL : 2 ^ (n - 3) + 1 ≤ L.card :=
    rank_hitting_bound n hn col x y near dx dy hgen 0 (by omega)
  have hR : 2 ^ (n - 3) + 1 ≤ R.card :=
    rank_hitting_bound n hn col x y near dx dy hgen (n - 2) (by omega)
  have hunion : (L ∪ R).card ≤ 2 ^ (n - 2) + 1 := by
    calc (L ∪ R).card ≤ (Finset.univ : Finset (Fin (2 ^ (n - 2) + 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ (n - 2) + 1 := by simp
  have hadd := Finset.card_union_add_card_inter L R
  have hpow := pow_two_split n hn
  have hinter_pos : 1 ≤ (L ∩ R).card := by omega
  rcases Finset.card_pos.mp (by omega : 0 < (L ∩ R).card) with ⟨b, hb⟩
  rcases Finset.mem_inter.mp hb with ⟨hbL, hbR⟩
  rcases (Finset.mem_filter.mp hbL).2 with ⟨T₁, hT₁card, hT₁poly, hbT₁, hT₁rank⟩
  rcases (Finset.mem_filter.mp hbR).2 with ⟨T₂, hT₂card, hT₂poly, hbT₂, hT₂rank⟩
  refine ⟨b, ⟨T₁, hT₁card, hT₁poly, hbT₁, ?_⟩, ⟨T₂, hT₂card, hT₂poly, hbT₂, ?_⟩⟩
  · intro q hqT₁
    by_contra hlt
    push Not at hlt
    have hmem : q ∈ T₁.filter (fun q' => dx * x q' + dy * y q' < dx * x b + dy * y b) :=
      Finset.mem_filter.mpr ⟨hqT₁, hlt⟩
    have hpos : 0 < (T₁.filter (fun q' => dx * x q' + dy * y q' < dx * x b + dy * y b)).card :=
      Finset.card_pos.mpr ⟨q, hmem⟩
    omega
  · intro q hqT₂
    by_cases hqb : q = b
    · subst hqb; exact le_rfl
    · by_contra hgt
      push Not at hgt
      have hsub : T₂.filter (fun q' => dx * x q' + dy * y q' < dx * x b + dy * y b) ⊆
          (T₂.erase b).erase q := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzT₂, hzlt⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hzT₂⟩⟩
        · intro hzq; subst hzq; omega
        · intro hzb; subst hzb; omega
      have hle := Finset.card_le_card hsub
      have hcard_er : ((T₂.erase b).erase q).card = n - 3 := by
        have hq_er : q ∈ T₂.erase b := Finset.mem_erase.mpr ⟨hqb, hqT₂⟩
        rw [Finset.card_erase_of_mem hq_er, Finset.card_erase_of_mem hbT₂, hT₂card]
        omega
      omega

private lemma universal_halving_bound
    (n : ℕ) (hn : 7 ≤ n)
    (col : Fin (2 ^ (n - 2) + 1) → Fin (2 ^ (n - 2) + 1) → Fin (2 ^ (n - 2) + 1) → Bool)
    (x y : Fin (2 ^ (n - 2) + 1) → ℤ)
    (near : ∀ S : Finset (Fin (2 ^ (n - 2) + 1)), S.card = 2 ^ (n - 3) + 1 →
      ∃ T ⊆ S, T.card = n - 1 ∧
        ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
          col a b c = col a b d ∧ col a c d = col b c d)
    (t : Fin (2 ^ (n - 2) + 1)) (dx dy : ℤ)
    (hgen : ∀ i j : Fin (2 ^ (n - 2) + 1), i ≠ j →
      dx * x i + dy * y i ≠ dx * x j + dy * y j) :
    (∃ T : Finset (Fin (2 ^ (n - 2) + 1)),
      T.card = n - 1 ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
        col a b c = col a b d ∧ col a c d = col b c d) ∧
      ∀ p ∈ T, dx * x t + dy * y t ≤ dx * x p + dy * y p) ∨
    (∃ T : Finset (Fin (2 ^ (n - 2) + 1)),
      T.card = n - 1 ∧
      (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
        col a b c = col a b d ∧ col a c d = col b c d) ∧
      ∀ p ∈ T, dx * x p + dy * y p ≤ dx * x t + dy * y t) := by
  classical
  let Hpos : Finset (Fin (2 ^ (n - 2) + 1)) :=
    Finset.univ.filter (fun p : Fin (2 ^ (n - 2) + 1) => dx * x t + dy * y t ≤ dx * x p + dy * y p)
  let Hneg : Finset (Fin (2 ^ (n - 2) + 1)) :=
    Finset.univ.filter (fun p : Fin (2 ^ (n - 2) + 1) => dx * x p + dy * y p ≤ dx * x t + dy * y t)
  have hunion : Hpos ∪ Hneg = Finset.univ := by
    ext p
    simp only [Hpos, Hneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total _ _
  have hinter : Hpos ∩ Hneg = {t} := by
    ext p
    simp only [Hpos, Hneg, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact hgen p t hne (le_antisymm h2 h1)
    · rintro rfl
      exact ⟨le_rfl, le_rfl⟩
  have hsum : Hpos.card + Hneg.card = (2 ^ (n - 2) + 1) + 1 := by
    have hadd := Finset.card_union_add_card_inter Hpos Hneg
    rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hadd
    omega
  have hpow := pow_two_split n hn
  by_cases hge : 2 ^ (n - 3) + 1 ≤ Hpos.card
  · left
    rcases Finset.exists_subset_card_eq hge with ⟨S, hSsub, hScard⟩
    rcases near S hScard with ⟨T, hTsub, hTcard, hTpoly⟩
    exact ⟨T, hTcard, hTpoly, fun p hp => (Finset.mem_filter.mp (hSsub (hTsub hp))).2⟩
  · right
    have hge2 : 2 ^ (n - 3) + 1 ≤ Hneg.card := by omega
    rcases Finset.exists_subset_card_eq hge2 with ⟨S, hSsub, hScard⟩
    rcases near S hScard with ⟨T, hTsub, hTcard, hTpoly⟩
    exact ⟨T, hTcard, hTpoly, fun p hp => (Finset.mem_filter.mp (hSsub (hTsub hp))).2⟩

/-- The heptagon case (n = 7, N = 33) equipped with universal directional
rank-hitting, bowtie, and interior/hull halving certificates. -/
def H1 : Prop :=
  let N := 33
  ∀ col : Fin N → Fin N → Fin N → Bool,
  let polygon (T : Finset (Fin N)) : Prop :=
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
      col a b c = col a b d ∧ col a c d = col b c d
  (∀ a b c d, a < b → b < c → c < d →
    ((col a b c = col a b d ∧ col a b d = col a c d) ∨
     (col a b c = col a b d ∧ col a c d = col b c d) ∨
     (col a b d = col a c d ∧ col a c d = col b c d))) →
  ∀ x y : Fin N → ℤ, StrictMono x →
  (∀ i j k, i < j → j < k →
    let det := (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
    det ≠ 0 ∧ col i j k = decide (0 < det)) →
  (∀ S : Finset (Fin N), S.card = 17 →
    ∃ T ⊆ S, T.card = 6 ∧ polygon T) →
  (∀ dx dy : ℤ,
    (∀ i j : Fin N, i ≠ j → dx * x i + dy * y i ≠ dx * x j + dy * y j) →
    ∃ b : Fin N,
      (∃ T₁ : Finset (Fin N), T₁.card = 6 ∧ polygon T₁ ∧ b ∈ T₁ ∧
        ∀ q ∈ T₁, dx * x b + dy * y b ≤ dx * x q + dy * y q) ∧
      (∃ T₂ : Finset (Fin N), T₂.card = 6 ∧ polygon T₂ ∧ b ∈ T₂ ∧
        ∀ q ∈ T₂, dx * x q + dy * y q ≤ dx * x b + dy * y b)) →
  (∀ t : Fin N, ∀ dx dy : ℤ,
    (∀ i j : Fin N, i ≠ j → dx * x i + dy * y i ≠ dx * x j + dy * y j) →
    (∃ T : Finset (Fin N), T.card = 6 ∧ polygon T ∧
      ∀ p ∈ T, dx * x t + dy * y t ≤ dx * x p + dy * y p) ∨
    (∃ T : Finset (Fin N), T.card = 6 ∧ polygon T ∧
      ∀ p ∈ T, dx * x p + dy * y p ≤ dx * x t + dy * y t)) →
  ∃ T : Finset (Fin N), T.card = 7 ∧ polygon T

/-- The general case (n ≥ 8, N = 2^(n-2)+1) equipped with universal directional
rank-hitting, bowtie, and interior/hull halving certificates. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
  let N := 2 ^ (n - 2) + 1
  ∀ col : Fin N → Fin N → Fin N → Bool,
  let polygon (T : Finset (Fin N)) : Prop :=
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
      col a b c = col a b d ∧ col a c d = col b c d
  (∀ a b c d, a < b → b < c → c < d →
    ((col a b c = col a b d ∧ col a b d = col a c d) ∨
     (col a b c = col a b d ∧ col a c d = col b c d) ∨
     (col a b d = col a c d ∧ col a c d = col b c d))) →
  ∀ x y : Fin N → ℤ, StrictMono x →
  (∀ i j k, i < j → j < k →
    let det := (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
    det ≠ 0 ∧ col i j k = decide (0 < det)) →
  (∀ S : Finset (Fin N), S.card = 2 ^ (n - 3) + 1 →
    ∃ T ⊆ S, T.card = n - 1 ∧ polygon T) →
  (∀ dx dy : ℤ,
    (∀ i j : Fin N, i ≠ j → dx * x i + dy * y i ≠ dx * x j + dy * y j) →
    ∃ b : Fin N,
      (∃ T₁ : Finset (Fin N), T₁.card = n - 1 ∧ polygon T₁ ∧ b ∈ T₁ ∧
        ∀ q ∈ T₁, dx * x b + dy * y b ≤ dx * x q + dy * y q) ∧
      (∃ T₂ : Finset (Fin N), T₂.card = n - 1 ∧ polygon T₂ ∧ b ∈ T₂ ∧
        ∀ q ∈ T₂, dx * x q + dy * y q ≤ dx * x b + dy * y b)) →
  (∀ t : Fin N, ∀ dx dy : ℤ,
    (∀ i j : Fin N, i ≠ j → dx * x i + dy * y i ≠ dx * x j + dy * y j) →
    (∃ T : Finset (Fin N), T.card = n - 1 ∧ polygon T ∧
      ∀ p ∈ T, dx * x t + dy * y t ≤ dx * x p + dy * y p) ∨
    (∃ T : Finset (Fin N), T.card = n - 1 ∧ polygon T ∧
      ∀ p ∈ T, dx * x p + dy * y p ≤ dx * x t + dy * y t)) →
  ∃ T : Finset (Fin N), T.card = n ∧ polygon T

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1.H3 := by
  intro h7 hge8 n hn N col polygon hpack hreal near
  dsimp only [N, polygon] at hpack hreal near ⊢
  rcases hreal with ⟨x, y, hxmono, hdet⟩
  have hbowtie := bowtie_of_rank_hitting n hn col x y near
  have hhalve := universal_halving_bound n hn col x y near
  by_cases hn7 : n = 7
  · subst hn7
    exact h7 col hpack x y hxmono hdet near hbowtie hhalve
  · have hn8 : 8 ≤ n := by omega
    exact hge8 n hn8 col hpack x y hxmono hdet near hbowtie hhalve

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R4
