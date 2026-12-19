import OMAStatements.S_arxiv_2608_04760

/-!
# Reduction arxiv-2608.04760.R2

Proves the complete small- and boundary-diameter regimes of the Freiman-Lev conjecture
(l <= 2k - 3), covering both Lev (2000, J. London Math. Soc. 62) for l <= 2k - 5
and Wang-Tang (2025, Contrib. Discrete Math. 20) for 2k - 4 <= l <= 2k - 3, via a
self-contained ZMod l reflection and coset argument. This reduces the conjecture to
the two large-diameter (l >= 2k - 2) regimes:

* H1: l >= 2k - 2 and second largest element _{k-2} < 2k - 4;
* H2: l >= 2k - 2 and second largest element _{k-2} >= 2k - 4.
-/

namespace OMA.R_arxiv_2608_04760_R2

/-- Large diameter l >= 2k - 2 with second largest element _{k-2} < 2k - 4. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

/-- Large diameter l >= 2k - 2 with second largest element _{k-2} >= 2k - 4. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

lemma add_mem_restrictedSumset {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    x + y ∈ OMA.S_arxiv_2608_04760.restrictedSumset A := by
  unfold OMA.S_arxiv_2608_04760.restrictedSumset
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩

/-- Master residue partition identity:
`S.card + W.card = l + A.card - 2 + D.card` for `0, l ∈ A ⊆ [0, l]` with `l ≥ 1`. -/
lemma master_residue_identity (A : Finset ℕ) (l : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hle : ∀ a ∈ A, a ≤ l) :
    (OMA.S_arxiv_2608_04760.restrictedSumset A).card +
      (((Finset.Ioo 0 l) \ A).filter (fun w => w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A ∧ w + l ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)).card =
      l + A.card - 2 +
      (((Finset.Ioo 0 l) \ A).filter (fun r => r ∈ OMA.S_arxiv_2608_04760.restrictedSumset A ∧ r + l ∈ OMA.S_arxiv_2608_04760.restrictedSumset A)).card := by
  set S := OMA.S_arxiv_2608_04760.restrictedSumset A
  set W := ((Finset.Ioo 0 l) \ A).filter (fun w => w ∉ S ∧ w + l ∉ S)
  set D := ((Finset.Ioo 0 l) \ A).filter (fun r => r ∈ S ∧ r + l ∈ S)
  have h0l : (0 : ℕ) ≠ l := by omega
  have hlS : l ∈ S := by
    have := add_mem_restrictedSumset h0 hl h0l
    simpa using this
  have hS_bounds : ∀ s ∈ S, 0 < s ∧ s < 2 * l := by
    intro s hs
    unfold S OMA.S_arxiv_2608_04760.restrictedSumset at hs
    rcases Finset.mem_image.mp hs with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_filter] at hxy
    rcases Finset.mem_product.mp hxy.1 with ⟨hxA, hyA⟩
    have hx := hle x hxA
    have hy := hle y hyA
    have hne := hxy.2
    omega
  set Slo := S.filter (fun s => s < l)
  set Shi := S.filter (fun s => l < s)
  set Shi' := Shi.image (fun s => s - l)
  have hS_part : S.card = 1 + Slo.card + Shi.card := by
    have h1 : S = insert l (Slo ∪ Shi) := by
      ext s
      simp only [Finset.mem_insert, Finset.mem_union, Slo, Shi, Finset.mem_filter]
      constructor
      · intro hs
        rcases lt_trichotomy s l with hlt | rfl | hgt
        · right; left; exact ⟨hs, hlt⟩
        · left; rfl
        · right; right; exact ⟨hs, hgt⟩
      · rintro (rfl | ⟨hs, _⟩ | ⟨hs, _⟩)
        · exact hlS
        · exact hs
        · exact hs
    have hnotmem : l ∉ Slo ∪ Shi := by
      simp only [Finset.mem_union, Slo, Shi, Finset.mem_filter]
      omega
    have hdisj : Disjoint Slo Shi := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Slo, Shi, Finset.mem_filter] at hs1 hs2
      omega
    rw [h1, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj]
    omega
  have hShi'_card : Shi'.card = Shi.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    simp only [Finset.mem_coe, Shi, Finset.mem_filter] at ha hb
    dsimp only at hab
    omega
  have hmem_Shi' : ∀ r, r ∈ Shi' ↔ 0 < r ∧ r < l ∧ r + l ∈ S := by
    intro r
    constructor
    · intro hr
      rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
      simp only [Shi, Finset.mem_filter] at hs
      have := hS_bounds s hs.1
      refine ⟨by omega, by omega, ?_⟩
      have : s - l + l = s := by omega
      rw [this]; exact hs.1
    · rintro ⟨hr0, hrl, hrS⟩
      exact Finset.mem_image.mpr ⟨r + l, Finset.mem_filter.mpr ⟨hrS, by omega⟩, by omega⟩
  set Amid := (A.erase l).erase 0
  have hAmid_card : Amid.card = A.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0l, h0⟩), Finset.card_erase_of_mem hl]
    omega
  have hAmid_eq : Amid = A ∩ Finset.Ioo 0 l := by
    ext a
    simp only [Amid, Finset.mem_erase, Finset.mem_inter, Finset.mem_Ioo]
    constructor
    · rintro ⟨ha0, hal, haA⟩
      have := hle a haA
      exact ⟨haA, by omega, by omega⟩
    · rintro ⟨haA, ha0, hal⟩
      exact ⟨by omega, by omega, haA⟩
  have hUnion : Slo ∪ Shi' = (Finset.Ioo 0 l) \ W := by
    ext r
    simp only [Finset.mem_union, Finset.mem_sdiff, W, Finset.mem_filter, Slo, hmem_Shi',
      Finset.mem_Ioo]
    constructor
    · rintro (⟨hrS, hrl⟩ | ⟨hr0, hrl, hrlS⟩)
      · have := hS_bounds r hrS
        refine ⟨⟨this.1, hrl⟩, ?_⟩
        intro h; exact h.2.1 hrS
      · refine ⟨⟨hr0, hrl⟩, ?_⟩
        intro h; exact h.2.2 hrlS
    · rintro ⟨⟨hr0, hrl⟩, hnotW⟩
      by_cases hrA : r ∈ A
      · left
        have h := add_mem_restrictedSumset h0 hrA (by omega)
        exact ⟨by simpa using h, hrl⟩
      · by_cases h1 : r ∈ S
        · left; exact ⟨h1, hrl⟩
        · by_cases h2 : r + l ∈ S
          · right; exact ⟨hr0, hrl, h2⟩
          · exfalso; exact hnotW ⟨⟨⟨hr0, hrl⟩, hrA⟩, h1, h2⟩
  have hInter : Slo ∩ Shi' = Amid ∪ D := by
    ext r
    simp only [Finset.mem_inter, Finset.mem_union, Slo, Finset.mem_filter, hmem_Shi',
      hAmid_eq, D, Finset.mem_sdiff, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hrS, hrl⟩, ⟨hr0, _, hrlS⟩⟩
      by_cases hrA : r ∈ A
      · left; exact ⟨hrA, hr0, hrl⟩
      · right; exact ⟨⟨⟨hr0, hrl⟩, hrA⟩, hrS, hrlS⟩
    · rintro (⟨hrA, hr0, hrl⟩ | ⟨⟨⟨hr0, hrl⟩, _⟩, hrS, hrlS⟩)
      · refine ⟨⟨?_, hrl⟩, hr0, hrl, add_mem_restrictedSumset hrA hl (by omega)⟩
        have h := add_mem_restrictedSumset h0 hrA (by omega)
        simpa using h
      · exact ⟨⟨hrS, hrl⟩, hr0, hrl, hrlS⟩
  have hAD_disj : Disjoint Amid D := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [hAmid_eq, Finset.mem_inter] at hr1
    simp only [D, Finset.mem_filter, Finset.mem_sdiff] at hr2
    exact hr2.1.2 hr1.1
  have hW_sub : W ⊆ Finset.Ioo 0 l := fun w hw => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
  have hUI := Finset.card_union_add_card_inter Slo Shi'
  rw [hUnion, hInter, Finset.card_sdiff_of_subset hW_sub, Finset.card_union_of_disjoint hAD_disj,
    hShi'_card, hAmid_card] at hUI
  have hIoo : (Finset.Ioo 0 l).card = l - 1 := by simp
  have hW_le : W.card ≤ l - 1 := by
    calc W.card ≤ (Finset.Ioo 0 l).card := Finset.card_le_card hW_sub
    _ = l - 1 := hIoo
  have hA2 : 2 ≤ A.card := by
    have : ({0, l} : Finset ℕ) ⊆ A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({0, l} : Finset ℕ).card = 2 := Finset.card_pair h0l
    exact h2 ▸ Finset.card_le_card this
  omega

/-- Number of solutions to `2 * x = g` in `ZMod l` is `≤ 2` (and `≤ 1` if `l` is odd). -/
lemma card_two_mul_eq_le (l : ℕ) [NeZero l] (g : ZMod l) :
    (Finset.univ.filter (fun x : ZMod l => 2 * x = g)).card ≤ if l % 2 = 0 then 2 else 1 := by
  have hl : 0 < l := NeZero.pos l
  set F := Finset.univ.filter (fun x : ZMod l => 2 * x = g)
  by_cases hev : l % 2 = 0
  · rw [if_pos hev]
    have hsub : F ⊆ {((g.val / 2 : ℕ) : ZMod l), (((g.val + l) / 2 : ℕ) : ZMod l)} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h2x : (2 * x.val) % l = g.val := by
        have h := congr_arg ZMod.val hx.2
        rw [ZMod.val_mul] at h
        have h2v : (2 : ZMod l).val = 2 % l := by simpa using (ZMod.val_natCast (n := l) 2)
        rw [h2v] at h
        simpa [Nat.mod_mul_mod] using h
      have hxl : x.val < l := x.val_lt
      have hgl : g.val < l := g.val_lt
      have hcases : 2 * x.val = g.val ∨ 2 * x.val = g.val + l := by
        by_cases hlt : 2 * x.val < l
        · left; rw [Nat.mod_eq_of_lt hlt] at h2x; exact h2x
        · right
          have hlt2 : 2 * x.val - l < l := by omega
          have hmod : (2 * x.val) % l = 2 * x.val - l := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
          omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with h1 | h2
      · left; have : x.val = g.val / 2 := by omega
        rw [← this, ZMod.natCast_zmod_val]
      · right; have : x.val = (g.val + l) / 2 := by omega
        rw [← this, ZMod.natCast_zmod_val]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [if_neg hev]
    have hcard : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      have hdiff : (2 : ZMod l) * (x - y) = 0 := by rw [mul_sub, hx.2, hy.2, sub_self]
      have hcop : Nat.Coprime 2 l := by
        rw [Nat.coprime_two_left]
        exact Nat.odd_iff.mpr (by omega)
      have hunit : IsUnit (2 : ZMod l) := (ZMod.isUnit_iff_coprime 2 l).mpr hcop
      have := hunit.mul_left_cancel (show (2 : ZMod l) * (x - y) = (2 : ZMod l) * 0 by rw [hdiff, mul_zero])
      exact sub_eq_zero.mp this
    exact hcard

/-- Pigeonhole on `B ∩ (g - B)` in `ZMod l`. -/
lemma card_inter_sub_ge (l : ℕ) [NeZero l] (B : Finset (ZMod l)) (g : ZMod l) :
    2 * B.card ≤ (B ∩ B.image (fun y => g - y)).card + l := by
  have h1 := Finset.card_union_add_card_inter B (B.image (fun y => g - y))
  have himg : (B.image (fun y => g - y)).card = B.card := by
    apply Finset.card_image_of_injective
    intro a b hab; exact sub_right_inj.mp hab
  have hle : (B ∪ B.image (fun y => g - y)).card ≤ l := by
    calc (B ∪ B.image (fun y => g - y)).card ≤ (Finset.univ : Finset (ZMod l)).card :=
          Finset.card_le_univ _
    _ = l := ZMod.card l
  omega

/-- Exact reflection properties for any `g` missed by `2^B` when `2 * |B| = l + d`. -/
lemma uncovered_props (l : ℕ) [NeZero l] (B : Finset (ZMod l))
    (hcard : 2 * B.card = l + if l % 2 = 0 then 2 else 1) (g : ZMod l)
    (hg : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ g) :
    (Finset.univ.filter (fun x : ZMod l => 2 * x = g)).card = (if l % 2 = 0 then 2 else 1) ∧
    (∀ x, 2 * x = g → x ∈ B) ∧
    (∀ z ∈ B, 2 * z ≠ g → g - z ∉ B) ∧
    (∀ z, z ∉ B → g - z ∈ B) := by
  set Fg := Finset.univ.filter (fun x : ZMod l => 2 * x = g)
  set d := if l % 2 = 0 then 2 else 1
  have hI_sub_Fg : B ∩ B.image (fun y => g - y) ⊆ Fg := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rcases Finset.mem_image.mp hx.2 with ⟨y, hyB, hy_eq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    by_contra hne
    have hxy : x ≠ y := by
      intro h; subst h; apply hne
      rw [two_mul]; have := congr_arg (fun z => z + x) hy_eq; simpa using this.symm
    exact hg x hx.1 y hyB hxy (by have := congr_arg (fun z => z + y) hy_eq; simpa using this.symm)
  have hI_ge := card_inter_sub_ge l B g
  have hFg_le : Fg.card ≤ d := card_two_mul_eq_le l g
  have hI_le_Fg : (B ∩ B.image (fun y => g - y)).card ≤ Fg.card := Finset.card_le_card hI_sub_Fg
  have hFg_eq : Fg.card = d := by omega
  have hI_eq_Fg : B ∩ B.image (fun y => g - y) = Fg :=
    Finset.eq_of_subset_of_card_le hI_sub_Fg (by omega)
  have hU_eq : B ∪ B.image (fun y => g - y) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have hu := Finset.card_union_add_card_inter B (B.image (fun y => g - y))
    have himg : (B.image (fun y => g - y)).card = B.card :=
      Finset.card_image_of_injective _ (fun a b hab => sub_right_inj.mp hab)
    rw [himg, hI_eq_Fg, hFg_eq] at hu
    have hc : (Finset.univ : Finset (ZMod l)).card = l := ZMod.card l
    omega
  refine ⟨hFg_eq, ?_, ?_, ?_⟩
  · intro x hx
    have : x ∈ B ∩ B.image (fun y => g - y) := hI_eq_Fg.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    exact (Finset.mem_inter.mp this).1
  · intro z hzB hz2 hgz
    have hzI : z ∈ B ∩ B.image (fun y => g - y) := by
      rw [Finset.mem_inter]
      exact ⟨hzB, Finset.mem_image.mpr ⟨g - z, hgz, sub_sub_cancel g z⟩⟩
    rw [hI_eq_Fg, Finset.mem_filter] at hzI
    exact hz2 hzI.2
  · intro z hznotB
    have hzU : z ∈ B ∪ B.image (fun y => g - y) := hU_eq.symm ▸ Finset.mem_univ z
    rw [Finset.mem_union] at hzU
    rcases hzU with hzB | hgz
    · exact absurd hzB hznotB
    · rcases Finset.mem_image.mp hgz with ⟨y, hyB, hy_eq⟩
      have : g - z = y := by rw [← hy_eq, sub_sub_cancel]
      rw [this]; exact hyB

/-- If `g1 ≠ g2` are both missed by `2^B`, then `2 * (g2 - g1) ≠ 0`. -/
lemma two_mul_sub_ne_zero_of_uncovered (l : ℕ) [NeZero l] (B : Finset (ZMod l))
    (hcard : 2 * B.card = l + if l % 2 = 0 then 2 else 1) {g1 g2 : ZMod l} (h12 : g1 ≠ g2)
    (hg1 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ g1)
    (hg2 : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ g2) :
    2 * (g2 - g1) ≠ 0 := by
  obtain ⟨hF1_card, hF1_sub, _, _⟩ := uncovered_props l B hcard g1 hg1
  obtain ⟨_, _, h2_out, _⟩ := uncovered_props l B hcard g2 hg2
  set t := g2 - g1
  intro h2t0
  have hd_pos : 0 < (if l % 2 = 0 then 2 else 1) := by split_ifs <;> omega
  have hF1_ne : (Finset.univ.filter (fun x : ZMod l => 2 * x = g1)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨x1, hx1⟩ := hF1_ne
  have hx1_eq : 2 * x1 = g1 := (Finset.mem_filter.mp hx1).2
  have hx1_B : x1 ∈ B := hF1_sub x1 hx1_eq
  have hx1t_eq : 2 * (x1 + t) = g1 := by rw [mul_add, hx1_eq, h2t0, add_zero]
  have hx1t_B : x1 + t ∈ B := hF1_sub (x1 + t) hx1t_eq
  have hx1_ne2 : 2 * x1 ≠ g2 := by rw [hx1_eq]; exact h12
  have hnotB : g2 - x1 ∉ B := h2_out x1 hx1_B hx1_ne2
  have heq : g2 - x1 = x1 + t := by dsimp [t]; rw [← hx1_eq]; ring
  exact hnotB (heq ▸ hx1t_B)

/-- Unified 10-line reflection lemma: in `ZMod l`, if `2 * B.card = l + (if l % 2 = 0 then 2 else 1)`,
then at most 2 elements of `ZMod l` are missed by `2^B`. -/
lemma card_uncovered_le_two (l : ℕ) [NeZero l] (B : Finset (ZMod l))
    (hcard : 2 * B.card = l + if l % 2 = 0 then 2 else 1) :
    (Finset.univ.filter (fun g : ZMod l => ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ g)).card ≤ 2 := by
  set C := Finset.univ.filter (fun g : ZMod l => ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ g)
  by_contra hgt
  push Not at hgt
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hgt
  rcases Finset.card_eq_three.mp hS3_card with ⟨g1, g2, g3, h12, h13, h23, rfl⟩
  have hg1C : g1 ∈ C := hS3_sub (by simp)
  have hg2C : g2 ∈ C := hS3_sub (by simp)
  have hg3C : g3 ∈ C := hS3_sub (by simp)
  have hg1 := (Finset.mem_filter.mp hg1C).2
  have hg2 := (Finset.mem_filter.mp hg2C).2
  have hg3 := (Finset.mem_filter.mp hg3C).2
  obtain ⟨_, _, h1_out, h1_in⟩ := uncovered_props l B hcard g1 hg1
  obtain ⟨_, _, h2_out, h2_in⟩ := uncovered_props l B hcard g2 hg2
  obtain ⟨hF3_card, hF3_sub, _, _⟩ := uncovered_props l B hcard g3 hg3
  have h2t := two_mul_sub_ne_zero_of_uncovered l B hcard h12 hg1 hg2
  set t := g2 - g1
  have hd_pos : 0 < (if l % 2 = 0 then 2 else 1) := by split_ifs <;> omega
  have hF3_ne : (Finset.univ.filter (fun x : ZMod l => 2 * x = g3)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨x3, hx3⟩ := hF3_ne
  have hx3_eq : 2 * x3 = g3 := (Finset.mem_filter.mp hx3).2
  have hx3_B : x3 ∈ B := hF3_sub x3 hx3_eq
  have hx3_add : x3 + t ∈ B := by
    have hnot : g1 - x3 ∉ B := h1_out x3 hx3_B (by rw [hx3_eq]; exact h13.symm)
    have hin : g2 - (g1 - x3) ∈ B := h2_in (g1 - x3) hnot
    have : g2 - (g1 - x3) = x3 + t := by dsimp [t]; ring
    exact this ▸ hin
  have hx3_sub : x3 - t ∈ B := by
    have hnot : g2 - x3 ∉ B := h2_out x3 hx3_B (by rw [hx3_eq]; exact h23.symm)
    have hin : g1 - (g2 - x3) ∈ B := h1_in (g2 - x3) hnot
    have : g1 - (g2 - x3) = x3 - t := by dsimp [t]; ring
    exact this ▸ hin
  have hne : x3 + t ≠ x3 - t := by
    intro h; apply h2t
    have : (x3 + t) - (x3 - t) = 0 := sub_eq_zero.mpr h
    have h2 : (x3 + t) - (x3 - t) = 2 * t := by ring
    exact h2 ▸ this
  exact hg3 (x3 + t) hx3_add (x3 - t) hx3_sub hne (by rw [← hx3_eq]; ring)

/-- Proof of H1 (`l ≤ 2k - 5` ⇒ `|2^A| ≥ l + k - 2`). -/
theorem proof_H1 (A : Finset ℕ) (l : ℕ) (hk : 7 < A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (hsmall : l + 5 ≤ 2 * A.card) :
    l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  have hkl : A.card ≤ l + 1 := by
    have hsub : A ⊆ Finset.range (l + 1) := fun a ha => Finset.mem_range.mpr (by have := hle a ha; omega)
    simpa using Finset.card_le_card hsub
  have hlpos : 0 < l := by omega
  have : NeZero l := ⟨by omega⟩
  have hmaster := master_residue_identity A l hlpos h0 hl hle
  set S := OMA.S_arxiv_2608_04760.restrictedSumset A
  set W := ((Finset.Ioo 0 l) \ A).filter (fun w => w ∉ S ∧ w + l ∉ S)
  suffices hW : W = ∅ by
    rw [hW, Finset.card_empty] at hmaster
    omega
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  simp only [W, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioo] at hr
  set A0 := A.erase l
  set B : Finset (ZMod l) := A0.image (Nat.cast)
  have hB_card : B.card = A.card - 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_erase_of_mem hl
    · intro a ha b hb hab
      have ha' := Finset.mem_erase.mp ha
      have hb' := Finset.mem_erase.mp hb
      have hal : a < l := by have := hle a ha'.2; omega
      have hbl : b < l := by have := hle b hb'.2; omega
      have := congr_arg ZMod.val hab
      rw [ZMod.val_natCast_of_lt hal, ZMod.val_natCast_of_lt hbl] at this
      exact this
  set g : ZMod l := (r : ZMod l)
  have hpig := card_inter_sub_ge l B g
  set F := Finset.univ.filter (fun x : ZMod l => 2 * x = g)
  have hF : F.card ≤ 2 := by
    have h0 := card_two_mul_eq_le l g
    change F.card ≤ _ at h0
    split_ifs at h0 <;> omega
  have hlt : F.card < (B ∩ B.image (fun y => g - y)).card := by omega
  obtain ⟨x, hxI, hxnotF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_inter] at hxI
  have hx2 : 2 * x ≠ g := by
    intro h; exact hxnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
  rcases Finset.mem_image.mp hxI.1 with ⟨a, haA0, rfl⟩
  rcases Finset.mem_image.mp hxI.2 with ⟨y, hyB, hy_eq⟩
  rcases Finset.mem_image.mp hyB with ⟨b, hbA0, rfl⟩
  have hab_ne : a ≠ b := by
    intro h; subst h; apply hx2
    have : (a : ZMod l) + (a : ZMod l) = g := by
      have := congr_arg (fun z => z + (a : ZMod l)) hy_eq
      simpa [sub_add_cancel] using this.symm
    rw [two_mul]; exact this
  have hsum_mod : ((a + b : ℕ) : ZMod l) = g := by
    push_cast
    have := congr_arg (fun z => z + (b : ZMod l)) hy_eq
    simpa [sub_add_cancel] using this.symm
  have ha' := Finset.mem_erase.mp haA0
  have hb' := Finset.mem_erase.mp hbA0
  have hal : a < l := by have := hle a ha'.2; omega
  have hbl : b < l := by have := hle b hb'.2; omega
  have hab_S : a + b ∈ S := add_mem_restrictedSumset ha'.2 hb'.2 hab_ne
  have hval := congr_arg ZMod.val hsum_mod
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr.1.1.2] at hval
  have hcases : a + b = r ∨ a + b = r + l := by
    by_cases hlt1 : a + b < l
    · left; rw [Nat.mod_eq_of_lt hlt1] at hval; exact hval
    · right
      have hlt2 : a + b - l < l := by omega
      have hmod : (a + b) % l = a + b - l := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      omega
  rcases hcases with h1 | h2
  · exact hr.2.1 (h1 ▸ hab_S)
  · exact hr.2.2 (h2 ▸ hab_S)

/-- Every `w ∈ W` casts into the uncovered set `C` of `B = A₀ mod l`. -/
lemma image_W_subset_C (A : Finset ℕ) (l : ℕ) [NeZero l] (hle : ∀ a ∈ A, a ≤ l) :
    (((Finset.Ioo 0 l) \ A).filter (fun w => w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A ∧ w + l ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)).image
      (Nat.cast : ℕ → ZMod l) ⊆
      Finset.univ.filter (fun g : ZMod l =>
        ∀ x ∈ (A.erase l).image (Nat.cast : ℕ → ZMod l),
        ∀ y ∈ (A.erase l).image (Nat.cast : ℕ → ZMod l), x ≠ y → x + y ≠ g) := by
  intro g hg
  rcases Finset.mem_image.mp hg with ⟨r, hr, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioo] at hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro x hx y hy hxy hsum
  rcases Finset.mem_image.mp hx with ⟨a, haA0, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, hbA0, rfl⟩
  have hab_ne : a ≠ b := fun h => hxy (by rw [h])
  have ha' := Finset.mem_erase.mp haA0
  have hb' := Finset.mem_erase.mp hbA0
  have hal : a < l := by have := hle a ha'.2; omega
  have hbl : b < l := by have := hle b hb'.2; omega
  have hab_S : a + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A := add_mem_restrictedSumset ha'.2 hb'.2 hab_ne
  have hsum' : ((a + b : ℕ) : ZMod l) = (r : ZMod l) := by push_cast; exact hsum
  have hval := congr_arg ZMod.val hsum'
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr.1.1.2] at hval
  have hcases : a + b = r ∨ a + b = r + l := by
    by_cases hlt1 : a + b < l
    · left; rw [Nat.mod_eq_of_lt hlt1] at hval; exact hval
    · right
      have hlt2 : a + b - l < l := by omega
      have hmod : (a + b) % l = a + b - l := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      omega
  rcases hcases with h1 | h2
  · exact hr.2.1 (h1 ▸ hab_S)
  · exact hr.2.2 (h2 ▸ hab_S)

/-- Proof of H2a (`l = 2k - 3` ⇒ `|2^A| ≥ 3k - 7`). -/
theorem proof_H2a (A : Finset ℕ) (l : ℕ) (hk : 7 < A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (h_eq : l + 3 = 2 * A.card) :
    3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  have hlpos : 0 < l := by omega
  have : NeZero l := ⟨by omega⟩
  have hmaster := master_residue_identity A l hlpos h0 hl hle
  set S := OMA.S_arxiv_2608_04760.restrictedSumset A
  set W := ((Finset.Ioo 0 l) \ A).filter (fun w => w ∉ S ∧ w + l ∉ S)
  set A0 := A.erase l
  set B : Finset (ZMod l) := A0.image (Nat.cast)
  have hB_card : B.card = A.card - 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_erase_of_mem hl
    · intro a ha b hb hab
      have ha' := Finset.mem_erase.mp ha
      have hb' := Finset.mem_erase.mp hb
      have hal : a < l := by have := hle a ha'.2; omega
      have hbl : b < l := by have := hle b hb'.2; omega
      have := congr_arg ZMod.val hab
      rw [ZMod.val_natCast_of_lt hal, ZMod.val_natCast_of_lt hbl] at this
      exact this
  have hl_odd : l % 2 ≠ 0 := by omega
  have hC := card_uncovered_le_two l B (by rw [if_neg hl_odd]; omega)
  have hsub := image_W_subset_C A l hle
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod l) W := by
    intro a ha b hb hab
    have hal : a < l := (Finset.mem_Ioo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).2
    have hbl : b < l := (Finset.mem_Ioo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1).2
    have := congr_arg ZMod.val hab
    rw [ZMod.val_natCast_of_lt hal, ZMod.val_natCast_of_lt hbl] at this
    exact this
  have hW_card : W.card ≤ 2 := by
    calc W.card = (W.image (Nat.cast : ℕ → ZMod l)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ 2 := hC
  omega

/-- Helper: `a < l` lies in `A.erase l` iff `(a : ZMod l) ∈ B`. -/
lemma mem_B_iff_mem_A0 (A : Finset ℕ) (l : ℕ) [NeZero l] (hle : ∀ a ∈ A, a ≤ l)
    {a : ℕ} (hal : a < l) :
    (a : ZMod l) ∈ (A.erase l).image (Nat.cast) ↔ a ∈ A.erase l := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨b, hb, hba⟩
    have hb' := Finset.mem_erase.mp hb
    have hbl : b < l := by have := hle b hb'.2; omega
    have hv := congr_arg ZMod.val hba
    rw [ZMod.val_natCast_of_lt hbl, ZMod.val_natCast_of_lt hal] at hv
    exact hv ▸ hb
  · intro h; exact Finset.mem_image.mpr ⟨a, h, rfl⟩

/-- Helper: same residue mod `gcd(l, t.val)` implies difference is an `ℕ`-multiple of `t`. -/
lemma eq_add_nsmul_of_mod_eq (l : ℕ) [NeZero l] (t : ZMod l) {a b : ℕ}
    (hmod : a % Nat.gcd l t.val = b % Nat.gcd l t.val) :
    ∃ j : ℕ, (b : ZMod l) = (a : ZMod l) + j • t := by
  set d := Nat.gcd l t.val
  have hdiv_d : (d : ℤ) ∣ ((b : ℤ) - (a : ℤ)) := by
    have h1 : ((a : ℤ) % (d : ℤ)) = ((b : ℤ) % (d : ℤ)) := by exact_mod_cast hmod
    refine ⟨(b : ℤ) / d - (a : ℤ) / d, ?_⟩
    have ha : (d : ℤ) * ((a : ℤ) / d) + (a : ℤ) % d = a := Int.mul_ediv_add_emod a d
    have hb : (d : ℤ) * ((b : ℤ) / d) + (b : ℤ) % d = b := Int.mul_ediv_add_emod b d
    linarith
  rcases hdiv_d with ⟨k, hk⟩
  have hbez := Nat.gcd_eq_gcd_ab l t.val
  have hrel : ((b : ZMod l) - (a : ZMod l)) = ((k * Nat.gcdB l t.val : ℤ) : ZMod l) * t := by
    have h1 : ((b : ℤ) - (a : ℤ) : ℤ) = (l : ℤ) * (k * Nat.gcdA l t.val) + (t.val : ℤ) * (k * Nat.gcdB l t.val) := by
      calc (b : ℤ) - (a : ℤ) = (d : ℤ) * k := hk
      _ = ((l : ℤ) * Nat.gcdA l t.val + (t.val : ℤ) * Nat.gcdB l t.val) * k := by rw [← hbez]
      _ = _ := by ring
    have h2 := congr_arg (Int.cast : ℤ → ZMod l) h1
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add, ZMod.natCast_zmod_val] at h2
    rw [h2]; push_cast; ring
  set m_int : ℤ := k * Nat.gcdB l t.val
  set j : ℕ := ((m_int % (l : ℤ) + l) % l).toNat
  refine ⟨j, ?_⟩
  have hlpos : (0 : ℤ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hj_cast : ((j : ℕ) : ZMod l) = (m_int : ZMod l) := by
    have hnonneg : 0 ≤ (m_int % (l : ℤ) + l) % l := Int.emod_nonneg _ (ne_of_gt hlpos)
    have hto : ((j : ℕ) : ℤ) = (m_int % (l : ℤ) + l) % l := Int.toNat_of_nonneg hnonneg
    have hmod_eq : ((j : ℕ) : ℤ) % (l : ℤ) = m_int % (l : ℤ) := by
      rw [hto, Int.emod_emod, Int.add_emod_right, Int.emod_emod]
    have hdvd : (l : ℤ) ∣ (m_int - ((j : ℕ) : ℤ)) := by
      refine ⟨m_int / l - ((j : ℕ) : ℤ) / l, ?_⟩
      have h1 : (l : ℤ) * (m_int / l) + m_int % l = m_int := Int.mul_ediv_add_emod m_int l
      have h2 : (l : ℤ) * (((j : ℕ) : ℤ) / l) + ((j : ℕ) : ℤ) % l = ((j : ℕ) : ℤ) := Int.mul_ediv_add_emod _ l
      linarith
    have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub ((j : ℕ) : ℤ) m_int l).mpr hdvd
    simpa using hcast
  rw [nsmul_eq_mul, hj_cast, ← hrel]
  ring

/-- Helper: `j • t = (j % q) • t` when `q • t = 0`. -/
lemma nsmul_mod_of_eq_zero {M : Type*} [AddCommMonoid M] {t : M} {q : ℕ} (hqt : q • t = 0) (j : ℕ) :
    j • t = (j % q) • t := by
  have hdiv := Nat.div_add_mod j q
  calc j • t = (q * (j / q) + j % q) • t := by rw [hdiv]
  _ = (q * (j / q)) • t + (j % q) • t := add_nsmul _ _ _
  _ = (j / q) • (q • t) + (j % q) • t := by rw [mul_comm, mul_nsmul']
  _ = (j % q) • t := by rw [hqt, smul_zero, zero_add]

/-- Case A of H2b: if `B = A₀ mod (2*m)` is invariant under `+ m` (and `m ≥ 6`), then `D.Nonempty`. -/
lemma proof_H2b_sym (A : Finset ℕ) (m : ℕ) (hm6 : 6 ≤ m) (hl : 2 * m ∈ A)
    (hle : ∀ a ∈ A, a ≤ 2 * m) (hcard : A.card = m + 2)
    (hsym : ∀ z ∈ (A.erase (2 * m)).image (Nat.cast : ℕ → ZMod (2 * m)),
      z + (m : ZMod (2 * m)) ∈ (A.erase (2 * m)).image (Nat.cast : ℕ → ZMod (2 * m))) :
    (((Finset.Ioo 0 (2 * m)) \ A).filter (fun r => r ∈ OMA.S_arxiv_2608_04760.restrictedSumset A ∧ r + 2 * m ∈ OMA.S_arxiv_2608_04760.restrictedSumset A)).Nonempty := by
  set l := 2 * m
  have : NeZero l := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  set A0 := A.erase l
  set B : Finset (ZMod l) := A0.image (Nat.cast)
  have hA0_card : A0.card = m + 1 := by rw [Finset.card_erase_of_mem hl]; omega
  set P := A0.filter (fun a => a < m)
  have hP_add_m : ∀ a ∈ P, a + m ∈ A0 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have haB : (a : ZMod l) ∈ B := (mem_B_iff_mem_A0 A l hle (by omega)).mpr ha.1
    have hamB : ((a + m : ℕ) : ZMod l) ∈ B := by push_cast; exact hsym (a : ZMod l) haB
    exact (mem_B_iff_mem_A0 A l hle (by omega)).mp hamB
  have hA0_part : A0 = P ∪ P.image (fun a => a + m) := by
    ext a
    simp only [Finset.mem_union, P, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro haA0
      have hal : a < l := by have := hle a (Finset.mem_of_mem_erase haA0); have := Finset.ne_of_mem_erase haA0; omega
      by_cases ham : a < m
      · left; exact ⟨haA0, ham⟩
      · right
        refine ⟨a - m, ⟨?_, by omega⟩, by omega⟩
        have haB : (a : ZMod l) ∈ B := (mem_B_iff_mem_A0 A l hle hal).mpr haA0
        have hsubB : ((a - m : ℕ) : ZMod l) ∈ B := by
          have h1 : ((a - m : ℕ) : ZMod l) = (a : ZMod l) + (m : ZMod l) := by
            have heq : (a - m) + l = a + m := by omega
            have hcast := congr_arg (Nat.cast : ℕ → ZMod l) heq
            simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at hcast
            exact hcast
          rw [h1]; exact hsym _ haB
        exact (mem_B_iff_mem_A0 A l hle (by omega)).mp hsubB
    · rintro (⟨ha, _⟩ | ⟨b, ⟨hb, hbm⟩, rfl⟩)
      · exact ha
      · exact hP_add_m b (Finset.mem_filter.mpr ⟨hb, hbm⟩)
  have hP_disj : Disjoint P (P.image (fun a => a + m)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rw [Finset.mem_filter] at ha1
    rcases Finset.mem_image.mp ha2 with ⟨b, _, rfl⟩
    omega
  have hP_card2 : 2 * P.card = m + 1 := by
    have h1 := congr_arg Finset.card hA0_part
    rw [hA0_card, Finset.card_union_of_disjoint hP_disj,
      Finset.card_image_of_injective _ (add_left_injective m)] at h1
    omega
  have hm_odd : m % 2 ≠ 0 := by omega
  set Pm : Finset (ZMod m) := P.image (Nat.cast)
  have hPm_card : Pm.card = P.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    simp only [Finset.mem_coe, P, Finset.mem_filter] at ha hb
    have := congr_arg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] at this
    exact this
  have hCm_le := card_uncovered_le_two m Pm (by rw [if_neg hm_odd, hPm_card]; omega)
  set Cm := Finset.univ.filter (fun g : ZMod m => ∀ x ∈ Pm, ∀ y ∈ Pm, x ≠ y → x + y ≠ g)
  have hcomp_card : (Finset.univ \ Pm).card ≥ 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card m, hPm_card]
    omega
  have hlt : Cm.card < (Finset.univ \ Pm).card := by omega
  obtain ⟨rm, hrm_notP, hrm_notC⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_sdiff] at hrm_notP
  have hhit : ∃ x ∈ Pm, ∃ y ∈ Pm, x ≠ y ∧ x + y = rm := by
    by_contra hno
    push Not at hno
    exact hrm_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ rm, hno⟩)
  rcases hhit with ⟨x, hxPm, y, hyPm, hxy, hsum_m⟩
  rcases Finset.mem_image.mp hxPm with ⟨u, huP, rfl⟩
  rcases Finset.mem_image.mp hyPm with ⟨v, hvP, rfl⟩
  have huv_ne : u ≠ v := fun h => hxy (by rw [h])
  have hu_lt : u < m := (Finset.mem_filter.mp huP).2
  have hv_lt : v < m := (Finset.mem_filter.mp hvP).2
  have huA : u ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp huP).1
  have hvA : v ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp hvP).1
  have humA : u + m ∈ A := Finset.mem_of_mem_erase (hP_add_m u huP)
  have hvmA : v + m ∈ A := Finset.mem_of_mem_erase (hP_add_m v hvP)
  refine ⟨u + v, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩,
    add_mem_restrictedSumset huA hvA huv_ne, ?_⟩⟩
  · intro huvA
    have huvA0 : u + v ∈ A0 := Finset.mem_erase.mpr ⟨by omega, huvA⟩
    rw [hA0_part, Finset.mem_union] at huvA0
    apply hrm_notP.2
    rw [← hsum_m]
    rcases huvA0 with h1 | h2
    · exact Finset.mem_image.mpr ⟨u + v, h1, by push_cast; rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨w, hwP, hw_eq⟩
      refine Finset.mem_image.mpr ⟨w, hwP, ?_⟩
      have hcast := congr_arg (Nat.cast : ℕ → ZMod m) hw_eq
      simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at hcast
      exact hcast
  · have : u + v + l = (u + m) + (v + m) := by omega
    rw [this]
    exact add_mem_restrictedSumset humA hvmA (by omega)

/-- Subcase B2 of H2b: given `H ⊆ A0` (full coset 0) and exact properties of partial cosets
`r1, r2 = r1 + c`, produce a double-hit `r ∈ D`. -/
lemma proof_H2b_subcaseB2 (A : Finset ℕ) (m c s g1 : ℕ)
    (hc2 : 2 ≤ c) (hs1 : 1 ≤ s) (hm_eq : m = c * (2 * s + 1))
    (hg1_lt : g1 < 2 * m) (hg1_notA : g1 ∉ A) (hg1_ev : g1 % 2 = 0)
    (k1 k2 : ℕ) (hk1_eq : k1 = (g1 / 2) % (2 * c))
    (hk12_rel : (k1 + c) % (2 * c) = k2 ∧ (k2 + c) % (2 * c) = k1)
    (h0_notk : 0 ≠ k1 ∧ 0 ≠ k2)
    (hH_in_A0 : ∀ j < 2 * s + 1, j * (2 * c) ∈ A.erase (2 * m))
    (hcoset_const : ∀ a b : ℕ, a < 2 * m → b < 2 * m → a % (2 * c) = b % (2 * c) →
      a % (2 * c) ≠ k1 → a % (2 * c) ≠ k2 → (a ∈ A.erase (2 * m) ↔ b ∈ A.erase (2 * m)))
    (r1 : ℕ) (hr1_lt_c : r1 < c) (hr1_pos : 0 < r1) (hr1_in : r1 = k1 ∨ r1 = k2)
    (hS1_card : ((Finset.range (2 * s + 1)).filter (fun j => r1 + j * (2 * c) ∈ A.erase (2 * m))).card = s + 1)
    (hS1_iff_S2 : ∀ j < 2 * s + 1,
      j ∈ (Finset.range (2 * s + 1)).filter (fun j => r1 + j * (2 * c) ∈ A.erase (2 * m)) ↔
      (j + s) % (2 * s + 1) ∈ (Finset.range (2 * s + 1)).filter (fun j => (r1 + c) + j * (2 * c) ∈ A.erase (2 * m))) :
    (((Finset.Ioo 0 (2 * m)) \ A).filter (fun r => r ∈ OMA.S_arxiv_2608_04760.restrictedSumset A ∧ r + 2 * m ∈ OMA.S_arxiv_2608_04760.restrictedSumset A)).Nonempty := by
  set l := 2 * m
  set step := 2 * c
  set q := 2 * s + 1
  set r2 := r1 + c
  set A0 := A.erase l
  have hstep_pos : 0 < step := by omega
  have hq_mul : q * step = l := by
    calc q * step = (2 * s + 1) * (2 * c) := rfl
    _ = 2 * (c * (2 * s + 1)) := by ring
    _ = l := by rw [← hm_eq]
  have hq_ge3 : 3 ≤ q := by omega
  set S1 := (Finset.range q).filter (fun j => r1 + j * step ∈ A0)
  set S2 := (Finset.range q).filter (fun j => r2 + j * step ∈ A0)
  have hS1_lt : ∀ j < q, r1 + j * step < l := by
    intro j hjq
    have h1 : (j + 1) * step ≤ q * step := Nat.mul_le_mul_right step (by omega)
    have h2 : (j + 1) * step = j * step + step := by ring
    omega
  have hS2_lt : ∀ j < q, r2 + j * step < l := by
    intro j hjq
    have h1 : (j + 1) * step ≤ q * step := Nat.mul_le_mul_right step (by omega)
    have h2 : (j + 1) * step = j * step + step := by ring
    omega
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  set a := S1.min' hS1_ne
  set b := S1.max' hS1_ne
  have haS1 : a ∈ S1 := S1.min'_mem hS1_ne
  have hbS1 : b ∈ S1 := S1.max'_mem hS1_ne
  have hb_lt_q : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hbS1).1
  have ha_le_b : a ≤ b := S1.min'_le b hbS1
  -- Gap in S1
  by_cases hgap1 : ∃ j, a < j ∧ j < b ∧ j ∉ S1
  · rcases hgap1 with ⟨j, haj, hjb, hj_not⟩
    have hjq : j < q := by omega
    have hr_lt := hS1_lt j hjq
    have hr_notA : r1 + j * step ∉ A := by
      intro hmem; exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjq, Finset.mem_erase.mpr ⟨by omega, hmem⟩⟩)
    have h1A : r1 + a * step ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp haS1).2
    have h2A : r1 + b * step ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp hbS1).2
    have hd1A : (j - a) * step ∈ A := Finset.mem_of_mem_erase (hH_in_A0 (j - a) (by omega))
    have hd2A : (q + j - b) * step ∈ A := Finset.mem_of_mem_erase (hH_in_A0 (q + j - b) (by omega))
    have hne1 : r1 + a * step ≠ (j - a) * step := by
      intro h; have := congr_arg (· % step) h
      rw [Nat.add_mul_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega
    have hne2 : r1 + b * step ≠ (q + j - b) * step := by
      intro h; have := congr_arg (· % step) h
      rw [Nat.add_mul_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega
    refine ⟨r1 + j * step, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega, hr_lt⟩, hr_notA⟩, ?_, ?_⟩⟩
    · have heq : r1 + j * step = (r1 + a * step) + (j - a) * step := by
        have : j = a + (j - a) := by omega
        calc r1 + j * step = r1 + (a + (j - a)) * step := by rw [← this]
        _ = _ := by ring
      rw [heq]; exact add_mem_restrictedSumset h1A hd1A hne1
    · have heq : r1 + j * step + l = (r1 + b * step) + (q + j - b) * step := by
        have h1 : j + q = b + (q + j - b) := by omega
        calc r1 + j * step + l = r1 + j * step + q * step := by rw [hq_mul]
        _ = r1 + (j + q) * step := by ring
        _ = r1 + (b + (q + j - b)) * step := by rw [h1]
        _ = _ := by ring
      rw [heq]; exact add_mem_restrictedSumset h2A hd2A hne2
  push Not at hgap1
  have hS1_eq_Icc : S1 = Finset.Icc a b := by
    ext j
    simp only [Finset.mem_Icc]
    constructor
    · intro hj; exact ⟨S1.min'_le j hj, S1.le_max' j hj⟩
    · rintro ⟨haj, hjb⟩
      by_cases hja : j = a
      · exact hja ▸ haS1
      · by_cases hjb' : j = b
        · exact hjb' ▸ hbS1
        · exact hgap1 j (by omega) (by omega)
  have hb_eq : b = a + s := by
    have := congr_arg Finset.card hS1_eq_Icc
    rw [hS1_card, Nat.card_Icc] at this
    omega
  have ha_le_s : a ≤ s := by omega
  -- Gap in S2 if a > 0
  by_cases ha_pos : 0 < a
  · have h0_S2 : 0 ∈ S2 := by
      have hs1_in : s + 1 ∈ S1 := by rw [hS1_eq_Icc, Finset.mem_Icc]; omega
      have h := (hS1_iff_S2 (s + 1) (by omega)).mp hs1_in
      have hmod : (s + 1 + s) % q = 0 := by rw [show s + 1 + s = q by omega, Nat.mod_self]
      rwa [hmod] at h
    have has_S2 : a + s ∈ S2 := by
      have h := (hS1_iff_S2 a (by omega)).mp haS1
      have hmod : (a + s) % q = a + s := Nat.mod_eq_of_lt (by omega)
      rwa [hmod] at h
    have ha_notS2 : a ∉ S2 := by
      intro haS2
      set j := (a + s + 1) % q
      have hjq : j < q := Nat.mod_lt _ (by omega)
      have hj_img : (j + s) % q = a := by
        dsimp [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a + s + 1 + s = a + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hjS1 : j ∈ S1 := (hS1_iff_S2 j hjq).mpr (hj_img.symm ▸ haS2)
      rw [hS1_eq_Icc, Finset.mem_Icc] at hjS1
      by_cases has : a < s
      · have hjval : j = a + s + 1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have hjval : j = 0 := by dsimp [j]; rw [show a + s + 1 = q by omega, Nat.mod_self]
        omega
    have ha_lt_q : a < q := by omega
    have hr_lt := hS2_lt a ha_lt_q
    have hr_notA : r2 + a * step ∉ A := by
      intro hmem; exact ha_notS2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt_q, Finset.mem_erase.mpr ⟨by omega, hmem⟩⟩)
    have h1A : r2 + 0 * step ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp h0_S2).2
    have h2A : r2 + (a + s) * step ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp has_S2).2
    have hd1A : a * step ∈ A := Finset.mem_of_mem_erase (hH_in_A0 a ha_lt_q)
    have hd2A : (q - s) * step ∈ A := Finset.mem_of_mem_erase (hH_in_A0 (q - s) (by omega))
    have hne1 : r2 + 0 * step ≠ a * step := by
      intro h; have := congr_arg (· % step) h
      rw [Nat.add_mul_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega
    have hne2 : r2 + (a + s) * step ≠ (q - s) * step := by
      intro h; have := congr_arg (· % step) h
      rw [Nat.add_mul_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega
    refine ⟨r2 + a * step, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega, hr_lt⟩, hr_notA⟩, ?_, ?_⟩⟩
    · have heq : r2 + a * step = (r2 + 0 * step) + a * step := by ring
      rw [heq]; exact add_mem_restrictedSumset h1A hd1A hne1
    · have heq : r2 + a * step + l = (r2 + (a + s) * step) + (q - s) * step := by
        have h1 : a + q = (a + s) + (q - s) := by omega
        calc r2 + a * step + l = r2 + a * step + q * step := by rw [hq_mul]
        _ = r2 + (a + q) * step := by ring
        _ = r2 + ((a + s) + (q - s)) * step := by rw [h1]
        _ = _ := by ring
      rw [heq]; exact add_mem_restrictedSumset h2A hd2A hne2
  -- Contiguous: a = 0 ⇒ witness rw_ = 2*r1 + step!
  have ha0 : a = 0 := by omega
  have h0_S1 : 0 ∈ S1 := ha0 ▸ haS1
  have h1_S1 : 1 ∈ S1 := by rw [hS1_eq_Icc, Finset.mem_Icc]; omega
  have hs_S2 : s ∈ S2 := by
    have h := (hS1_iff_S2 0 (by omega)).mp h0_S1
    rwa [zero_add, Nat.mod_eq_of_lt (by omega)] at h
  have hs1_S2 : s + 1 ∈ S2 := by
    have h := (hS1_iff_S2 1 (by omega)).mp h1_S1
    have : (1 + s) % q = s + 1 := by rw [add_comm]; exact Nat.mod_eq_of_lt (by omega)
    rwa [this] at h
  have hr1_A : r1 ∈ A := by
    have := Finset.mem_of_mem_erase (Finset.mem_filter.mp h0_S1).2; simpa using this
  have hr1s_A : r1 + step ∈ A := by
    have := Finset.mem_of_mem_erase (Finset.mem_filter.mp h1_S1).2; simpa using this
  have hr2s_A : r2 + s * step ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp hs_S2).2
  have hr2s1_A : r2 + (s + 1) * step ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp hs1_S2).2
  set rw_ := 2 * r1 + step
  have hrw_lt : rw_ < l := by
    have : 3 * step ≤ q * step := Nat.mul_le_mul_right step hq_ge3
    omega
  have h2_mod_step : 2 % step = 2 := Nat.mod_eq_of_lt (by omega)
  have hg1_mod_eq : g1 % step = (2 * k1) % step := by
    have : g1 = 2 * (g1 / 2) := by omega
    rw [this, Nat.mul_mod, ← hk1_eq, h2_mod_step]
  have hrw_mod_g1 : rw_ % step = g1 % step := by
    have h2r1 : (2 * r1) % step = (2 * k1) % step := by
      rcases hr1_in with h | h
      · rw [h]
      · have h1 : (2 * r1) % step = (2 * (k1 + c)) % step := by
          rw [h, ← hk12_rel.1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [h1, show 2 * (k1 + c) = 2 * k1 + step by omega, Nat.add_mod_right]
    dsimp [rw_]
    rw [Nat.add_mod_right, h2r1, ← hg1_mod_eq]
  have hk1_lt : k1 < step := by rw [hk1_eq]; exact Nat.mod_lt _ hstep_pos
  have hg1_nk1 : g1 % step ≠ k1 := by
    intro h
    have h1 : (2 * k1) % step = k1 := hg1_mod_eq.symm.trans h
    by_cases hlt : 2 * k1 < step
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hg1_nk2 : g1 % step ≠ k2 := by
    intro h
    have h1 : (2 * k1) % step = k2 := hg1_mod_eq.symm.trans h
    have hk2_eq' : (k1 + c) % step = k2 := hk12_rel.1
    have hk1_c : k1 = c := by
      by_cases hlt : 2 * k1 < step
      · rw [Nat.mod_eq_of_lt hlt] at h1
        by_cases hlt2 : k1 + c < step
        · rw [Nat.mod_eq_of_lt hlt2] at hk2_eq'; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hk2_eq'; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        by_cases hlt2 : k1 + c < step
        · rw [Nat.mod_eq_of_lt hlt2] at hk2_eq'; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hk2_eq'; omega
    rw [hk1_c, show c + c = step by omega, Nat.mod_self] at hk2_eq'
    exact h0_notk.2 hk2_eq'
  have hrw_notA : rw_ ∉ A := by
    intro hmem
    have hmem0 : rw_ ∈ A0 := Finset.mem_erase.mpr ⟨by omega, hmem⟩
    have hg1A0 : g1 ∈ A0 := (hcoset_const rw_ g1 hrw_lt hg1_lt hrw_mod_g1
      (by rw [hrw_mod_g1]; exact hg1_nk1) (by rw [hrw_mod_g1]; exact hg1_nk2)).mp hmem0
    exact hg1_notA (Finset.mem_of_mem_erase hg1A0)
  refine ⟨rw_, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hrw_lt⟩, hrw_notA⟩, ?_, ?_⟩⟩
  · have heq : rw_ = r1 + (r1 + step) := by omega
    rw [heq]; exact add_mem_restrictedSumset hr1_A hr1s_A (by omega)
  · have hm_cs : m = c + s * step := by
      calc m = c * (2 * s + 1) := hm_eq
      _ = c + s * (2 * c) := by ring
    have heq : rw_ + l = (r2 + s * step) + (r2 + (s + 1) * step) := by
      calc rw_ + l = 2 * r1 + step + 2 * (c + s * step) := by rw [← hm_cs]
      _ = (r1 + c + s * step) + (r1 + c + (s + 1) * step) := by ring
    rw [heq]; exact add_mem_restrictedSumset hr2s_A hr2s1_A (by omega)

set_option maxHeartbeats 800000 in
/-- Proof of H2b (`l = 2k - 4`, `k ≥ 8` ⇒ `|2^A| ≥ 3k - 7`). -/
theorem proof_H2b (A : Finset ℕ) (l : ℕ) (hk : 7 < A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (h_eq : l + 4 = 2 * A.card) :
    3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  set m := A.card - 2
  have hm6 : 6 ≤ m := by omega
  have hl2m : l = 2 * m := by omega
  have hlpos : 0 < l := by omega
  have : NeZero l := ⟨by omega⟩
  have hmaster := master_residue_identity A l hlpos h0 hl hle
  set S := OMA.S_arxiv_2608_04760.restrictedSumset A
  set W := ((Finset.Ioo 0 l) \ A).filter (fun w => w ∉ S ∧ w + l ∉ S)
  set D := ((Finset.Ioo 0 l) \ A).filter (fun r => r ∈ S ∧ r + l ∈ S)
  set A0 := A.erase l
  set B : Finset (ZMod l) := A0.image (Nat.cast)
  have hA0_card : A0.card = m + 1 := by rw [Finset.card_erase_of_mem hl]; omega
  have hB_card : B.card = m + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact hA0_card
    · intro a ha b hb hab
      have ha' := Finset.mem_erase.mp ha
      have hb' := Finset.mem_erase.mp hb
      have hal : a < l := by have := hle a ha'.2; omega
      have hbl : b < l := by have := hle b hb'.2; omega
      have := congr_arg ZMod.val hab
      rw [ZMod.val_natCast_of_lt hal, ZMod.val_natCast_of_lt hbl] at this
      exact this
  have hlev : l % 2 = 0 := by omega
  have h2B : 2 * B.card = l + if l % 2 = 0 then 2 else 1 := by rw [if_pos hlev]; omega
  have hC_le := card_uncovered_le_two l B h2B
  have hW_sub_C := image_W_subset_C A l hle
  have hinjW : Set.InjOn (Nat.cast : ℕ → ZMod l) W := by
    intro a ha b hb hab
    have hal : a < l := (Finset.mem_Ioo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).2
    have hbl : b < l := (Finset.mem_Ioo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1).2
    have := congr_arg ZMod.val hab
    rw [ZMod.val_natCast_of_lt hal, ZMod.val_natCast_of_lt hbl] at this
    exact this
  have hW_le : W.card ≤ 2 := by
    calc W.card = (W.image (Nat.cast : ℕ → ZMod l)).card := (Finset.card_image_of_injOn hinjW).symm
    _ ≤ _ := Finset.card_le_card hW_sub_C
    _ ≤ 2 := hC_le
  by_cases hW1 : W.card ≤ 1
  · omega
  have hW2 : W.card = 2 := by omega
  suffices hD : D.Nonempty by
    have hD1 : 1 ≤ D.card := Finset.card_pos.mpr hD
    omega
  -- Case A: symmetric under + m
  by_cases hsym : ∀ z ∈ B, z + (m : ZMod l) ∈ B
  · subst hl2m
    exact proof_H2b_sym A m hm6 hl hle (by omega) hsym
  -- Case B: asymmetric
  push Not at hsym
  obtain ⟨z_asym, hz_asym_B, hz_asym_not⟩ := hsym
  rcases Finset.card_eq_two.mp hW2 with ⟨g1, g2, hg12_ne, hW_eq⟩
  have hg1W : g1 ∈ W := hW_eq.symm ▸ by simp
  have hg2W : g2 ∈ W := hW_eq.symm ▸ by simp
  have hg1_Ioo : 0 < g1 ∧ g1 < l := Finset.mem_Ioo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg1W).1).1
  have hg2_Ioo : 0 < g2 ∧ g2 < l := Finset.mem_Ioo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg2W).1).1
  have hg1_notA : g1 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg1W).1).2
  set g1z : ZMod l := (g1 : ZMod l)
  set g2z : ZMod l := (g2 : ZMod l)
  have hg1z_ne_g2z : g1z ≠ g2z := by
    intro h; apply hg12_ne
    have := congr_arg ZMod.val h
    rw [ZMod.val_natCast_of_lt hg1_Ioo.2, ZMod.val_natCast_of_lt hg2_Ioo.2] at this
    exact this
  have hg1C : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ g1z :=
    (Finset.mem_filter.mp (hW_sub_C (Finset.mem_image.mpr ⟨g1, hg1W, rfl⟩))).2
  have hg2C : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≠ g2z :=
    (Finset.mem_filter.mp (hW_sub_C (Finset.mem_image.mpr ⟨g2, hg2W, rfl⟩))).2
  obtain ⟨hF1_card, hF1_sub, h1_out, h1_in⟩ := uncovered_props l B h2B g1z hg1C
  obtain ⟨hF2_card, hF2_sub, h2_out, h2_in⟩ := uncovered_props l B h2B g2z hg2C
  have h2t : 2 * (g2z - g1z) ≠ 0 := two_mul_sub_ne_zero_of_uncovered l B h2B hg1z_ne_g2z hg1C hg2C
  set t : ZMod l := g2z - g1z
  have ht_ne0 : t ≠ 0 := fun h => h2t (by rw [h, mul_zero])
  have h_even_of_F : ∀ g : ℕ, 0 < g → g < l →
      (Finset.univ.filter (fun x : ZMod l => 2 * x = (g : ZMod l))).card = 2 → g % 2 = 0 := by
    intro g hg0 hgl hcard2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun x : ZMod l => 2 * x = (g : ZMod l))).card by omega)
    have h2x := congr_arg ZMod.val (Finset.mem_filter.mp hx).2
    rw [ZMod.val_mul, ZMod.val_natCast_of_lt hgl] at h2x
    have h2v : (2 : ZMod l).val = 2 % l := by simpa using (ZMod.val_natCast (n := l) 2)
    rw [h2v, Nat.mod_mul_mod] at h2x
    have hxl := x.val_lt
    by_cases hlt : 2 * x.val < l
    · rw [Nat.mod_eq_of_lt hlt] at h2x; omega
    · have hmod : (2 * x.val) % l = 2 * x.val - l := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hg1_ev : g1 % 2 = 0 := h_even_of_F g1 hg1_Ioo.1 hg1_Ioo.2 (by rw [if_pos hlev] at hF1_card; exact hF1_card)
  have hg2_ev : g2 % 2 = 0 := h_even_of_F g2 hg2_Ioo.1 hg2_Ioo.2 (by rw [if_pos hlev] at hF2_card; exact hF2_card)
  set x1 := g1 / 2
  set x2 := g2 / 2
  have hx1_eq : (2 : ZMod l) * (x1 : ZMod l) = g1z := by
    have h := congr_arg (Nat.cast : ℕ → ZMod l) (show 2 * x1 = g1 by omega)
    simpa [g1z] using h
  have hx2_eq : (2 : ZMod l) * (x2 : ZMod l) = g2z := by
    have h := congr_arg (Nat.cast : ℕ → ZMod l) (show 2 * x2 = g2 by omega)
    simpa [g2z] using h
  have h2m_zero : (2 : ZMod l) * (m : ZMod l) = 0 := by
    have hcast : ((2 * m : ℕ) : ZMod l) = 0 := by rw [← hl2m, ZMod.natCast_self]
    simpa using hcast
  have hshift_fwd : ∀ z ∈ B, 2 * z ≠ g1z → z + t ∈ B := by
    intro z hzB hz2
    have hin := h2_in (g1z - z) (h1_out z hzB hz2)
    have : g2z - (g1z - z) = z + t := by dsimp [t]; ring
    exact this ▸ hin
  have hshift_fwd_stop : ∀ z, 2 * z = g1z → z + t ∉ B := by
    intro z hz2 hztB
    exact hg2C z (hF1_sub z hz2) (z + t) hztB (fun h => ht_ne0 (by linear_combination -h))
      (by dsimp [t]; rw [← hz2]; ring)
  have hshift_bwd_stop : ∀ z, 2 * z = g2z → z - t ∉ B := by
    intro z hz2 hztB
    exact hg1C z (hF2_sub z hz2) (z - t) hztB (fun h => ht_ne0 (by linear_combination h))
      (by dsimp [t]; rw [← hz2]; ring)
  have ht_val_ev : t.val % 2 = 0 := by
    have h1 : (g1 + t.val) % l = g2 := by
      have h := congr_arg ZMod.val (show g1z + t = g2z by dsimp [t]; ring)
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hg1_Ioo.2, ZMod.val_natCast_of_lt hg2_Ioo.2] at h
      exact h
    have h2 : (g1 + t.val) % 2 = g2 % 2 := by
      rw [← Nat.mod_mod_of_dvd (g1 + t.val) (show 2 ∣ l by omega), h1]
    omega
  set step := Nat.gcd l t.val
  have hstep_dvd_l : step ∣ l := Nat.gcd_dvd_left l t.val
  have hstep_dvd_t : step ∣ t.val := Nat.gcd_dvd_right l t.val
  have h2_dvd_step : 2 ∣ step := Nat.dvd_gcd (by omega) (by omega)
  set c := step / 2
  have hstep_eq : step = 2 * c := by omega
  have hstep_pos : 0 < step := Nat.gcd_pos_of_pos_left t.val hlpos
  set q := l / step
  have hq_mul : q * step = l := Nat.div_mul_cancel hstep_dvd_l
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hlpos hstep_dvd_l) hstep_pos
  have hcm_eq : c * q = m := by
    have : 2 * (c * q) = 2 * m := by
      calc 2 * (c * q) = q * (2 * c) := by ring
      _ = q * step := by rw [← hstep_eq]
      _ = l := hq_mul
      _ = 2 * m := hl2m
    omega
  have hord_t : addOrderOf t = q := by
    have h := ZMod.addOrderOf_coe t.val (n := l)
    rw [ZMod.natCast_zmod_val] at h
    simpa [q, step, Nat.gcd_comm, NeZero.ne l] using h
  have hqt : q • t = 0 := hord_t ▸ addOrderOf_nsmul_eq_zero t
  have hq_ge3 : 3 ≤ q := by
    by_contra hqlt
    have hq_cases : q = 1 ∨ q = 2 := by omega
    rcases hq_cases with hq1 | hq2
    · exact ht_ne0 (by rw [hq1, one_nsmul] at hqt; exact hqt)
    · exact h2t (by rw [hq2, two_nsmul] at hqt; rw [two_mul]; exact hqt)
  have hnot_all_B : ¬ ∀ j < q, (x2 : ZMod l) + j • t ∈ B := by
    intro hall
    have hq1_in := hall (q - 1) (by omega)
    have hsplit : (q - 1) • t + t = 0 := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega), hqt]
    have h_eq_sub : (x2 : ZMod l) + (q - 1) • t = (x2 : ZMod l) - t := by
      rw [eq_neg_of_add_eq_zero_left hsplit, sub_eq_add_neg]
    exact hshift_bwd_stop (x2 : ZMod l) hx2_eq (h_eq_sub ▸ hq1_in)
  have hex_stop : ∃ j : ℕ, (x2 : ZMod l) + j • t ∉ B := by
    rcases (not_forall.mp hnot_all_B) with ⟨j, hj⟩
    exact ⟨j, fun hin => hj (fun _ => hin)⟩
  have hex_lt : ∃ j : ℕ, j < q ∧ (x2 : ZMod l) + j • t ∉ B := by
    rcases (not_forall.mp hnot_all_B) with ⟨j, hj⟩
    exact ⟨j, by by_contra hge; exact hj (fun h => absurd h hge), fun hin => hj (fun _ => hin)⟩
  set j0 := Nat.find hex_stop
  have hj0_notB : (x2 : ZMod l) + j0 • t ∉ B := Nat.find_spec hex_stop
  have hj0_pos : 0 < j0 := by
    by_contra h0j
    have : j0 = 0 := by omega
    rw [this, zero_nsmul, add_zero] at hj0_notB
    exact hj0_notB (hF2_sub _ hx2_eq)
  have hj0_lt_q : j0 < q := by
    obtain ⟨j, hjq, hjnot⟩ := hex_lt
    exact lt_of_le_of_lt (Nat.find_min' hex_stop hjnot) hjq
  set s := j0 - 1
  have hs_inB : (x2 : ZMod l) + s • t ∈ B := not_not.mp (Nat.find_min hex_stop (by omega : s < j0))
  have hs_hit : 2 * ((x2 : ZMod l) + s • t) = g1z := by
    by_contra hne
    have hstep1 : (x2 : ZMod l) + s • t + t = (x2 : ZMod l) + j0 • t := by
      rw [add_assoc, ← succ_nsmul, show s + 1 = j0 by omega]
    exact hj0_notB (hstep1 ▸ hshift_fwd _ hs_inB hne)
  have h2s1_t : (2 * s + 1) • t = 0 := by
    have h1 : 2 * ((x2 : ZMod l) + s • t) = g2z + (2 * s) • t := by
      rw [mul_add, hx2_eq, nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
    rw [h1] at hs_hit
    rw [add_nsmul, one_nsmul, nsmul_eq_mul]
    have h2 : g2z + (2 * s : ℕ) * t = g1z := by simpa [nsmul_eq_mul] using hs_hit
    dsimp [t] at *
    linear_combination h2
  have hq_dvd_2s1 : q ∣ 2 * s + 1 := hord_t ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2s1_t
  have hq_eq_2s1 : q = 2 * s + 1 := by
    rcases hq_dvd_2s1 with ⟨u, hu⟩
    have hu1 : u = 1 := by
      by_contra h
      have hu_pos : 0 < u := by
        by_contra hu0
        have : u = 0 := by omega
        rw [this, mul_zero] at hu; omega
      have hu2 : 2 ≤ u := by omega
      have hmul : q * 2 ≤ q * u := Nat.mul_le_mul_left q hu2
      omega
    rw [hu1, mul_one] at hu; exact hu.symm
  have hs_pos : 1 ≤ s := by omega
  have hm_cs : m = c + s * step := by
    calc m = c * q := hcm_eq.symm
    _ = c * (2 * s + 1) := by rw [hq_eq_2s1]
    _ = c + s * (2 * c) := by ring
    _ = c + s * step := by rw [← hstep_eq]
  set k1 := x1 % step
  set k2 := (x1 + m) % step
  have hm_mod_step : m % step = c := by
    rw [hm_cs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hk12_rel : (k1 + c) % step = k2 ∧ (k2 + c) % step = k1 := by
    constructor
    · dsimp [k1, k2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hm_mod_step, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · dsimp [k1, k2]
      have h1 : (x1 + m) + c = x1 + (s + 1) * step := by
        calc (x1 + m) + c = x1 + (c + s * step) + c := by rw [hm_cs]
        _ = x1 + (2 * c) + s * step := by ring
        _ = x1 + step + s * step := by rw [← hstep_eq]
        _ = x1 + (s + 1) * step := by ring
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mul_mod_self_right]
  have hk1_lt : k1 < step := Nat.mod_lt _ hstep_pos
  have hk2_lt : k2 < step := Nat.mod_lt _ hstep_pos
  have hk1_ne_k2 : k1 ≠ k2 := by
    intro h
    have h1 := hk12_rel.1; rw [h] at h1
    by_cases hlt : k2 + c < step
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have h_not_Fg1 : ∀ z : ZMod l, z.val % step ≠ k1 → z.val % step ≠ k2 → 2 * z ≠ g1z := by
    intro z h1 h2 h2z
    have h2v : (2 * z.val) % l = g1 := by
      have h := congr_arg ZMod.val h2z
      rw [ZMod.val_mul, ZMod.val_natCast_of_lt hg1_Ioo.2] at h
      have h2l : (2 : ZMod l).val = 2 % l := by simpa using (ZMod.val_natCast (n := l) 2)
      rw [h2l, Nat.mod_mul_mod] at h
      exact h
    have hzl := z.val_lt
    have hcases : z.val = x1 ∨ z.val = x1 + m := by
      by_cases hlt : 2 * z.val < l
      · left; rw [Nat.mod_eq_of_lt hlt] at h2v; omega
      · right
        have hmod : (2 * z.val) % l = 2 * z.val - l := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    rcases hcases with hv | hv
    · exact h1 (by rw [hv])
    · exact h2 (by rw [hv])
  have hx2_mod : x2 % step = k1 ∨ x2 % step = k2 := by
    by_contra hneither
    push Not at hneither
    have hval_mod : ((x2 : ZMod l) + s • t).val % step = x2 % step := by
      have hcast : ((x2 + s * t.val : ℕ) : ZMod l) = (x2 : ZMod l) + s • t := by simp [nsmul_eq_mul]
      rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hstep_dvd_l]
      rcases hstep_dvd_t with ⟨v, hv⟩
      rw [hv, show s * (step * v) = (s * v) * step by ring, Nat.add_mul_mod_self_right]
    exact h_not_Fg1 _ (by rw [hval_mod]; exact hneither.1) (by rw [hval_mod]; exact hneither.2) hs_hit
  have hcoset_const : ∀ a b : ℕ, a < l → b < l → a % step = b % step →
      a % step ≠ k1 → a % step ≠ k2 → (a ∈ A0 ↔ b ∈ A0) := by
    have hadd_t : ∀ a : ℕ, a < l → a % step ≠ k1 → a % step ≠ k2 →
        ∀ j : ℕ, (a : ZMod l) ∈ B → (a : ZMod l) + j • t ∈ B := by
      intro a hal h1 h2 j haB
      induction j with
      | zero => simpa using haB
      | succ j ih =>
        have hmodj : ((a : ZMod l) + j • t).val % step = a % step := by
          have hcast : ((a + j * t.val : ℕ) : ZMod l) = (a : ZMod l) + j • t := by simp [nsmul_eq_mul]
          rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hstep_dvd_l]
          rcases hstep_dvd_t with ⟨v, hv⟩
          rw [hv, show j * (step * v) = (j * v) * step by ring, Nat.add_mul_mod_self_right]
        have hnext := hshift_fwd _ ih (h_not_Fg1 _ (by rw [hmodj]; exact h1) (by rw [hmodj]; exact h2))
        rwa [add_assoc, ← succ_nsmul] at hnext
    intro a b hal hbl hab h1 h2
    rw [← mem_B_iff_mem_A0 A l hle hal, ← mem_B_iff_mem_A0 A l hle hbl]
    constructor
    · intro haB; obtain ⟨j, hj⟩ := eq_add_nsmul_of_mod_eq l t hab; rw [hj]; exact hadd_t a hal h1 h2 j haB
    · intro hbB; obtain ⟨j, hj⟩ := eq_add_nsmul_of_mod_eq l t hab.symm; rw [hj]; exact hadd_t b hbl (hab ▸ h1) (hab ▸ h2) j hbB
  have hpart_in : ∀ j ≤ s, (x2 : ZMod l) + j • t ∈ B ∧ (x2 : ZMod l) + (m : ZMod l) + j • t ∈ B := by
    intro j hj
    have h1 : (x2 : ZMod l) + j • t ∈ B := not_not.mp (Nat.find_min hex_stop (by omega : j < j0))
    have h2 : (x2 : ZMod l) + (m : ZMod l) + j • t ∈ B := by
      induction j with
      | zero =>
        simp only [zero_nsmul, add_zero]
        exact hF2_sub _ (by rw [mul_add, hx2_eq, h2m_zero, add_zero])
      | succ j ih =>
        have hprev : (x2 : ZMod l) + (m : ZMod l) + j • t ∈ B :=
          ih (by omega) (not_not.mp (Nat.find_min hex_stop (by omega : j < j0)))
        have hnotF : 2 * ((x2 : ZMod l) + (m : ZMod l) + j • t) ≠ g1z := by
          intro heq
          have hsub : 2 * ((x2 : ZMod l) + j • t) = g1z := by
            have : 2 * ((x2 : ZMod l) + (m : ZMod l) + j • t) =
                2 * ((x2 : ZMod l) + j • t) + 2 * (m : ZMod l) := by ring
            rw [this, h2m_zero, add_zero] at heq; exact heq
          have hnext_in : (x2 : ZMod l) + (j + 1) • t ∈ B :=
            not_not.mp (Nat.find_min hex_stop (by omega : j + 1 < j0))
          rw [succ_nsmul, ← add_assoc] at hnext_in
          exact hshift_fwd_stop _ hsub hnext_in
        have hstep1 := hshift_fwd _ hprev hnotF
        rwa [add_assoc, ← succ_nsmul] at hstep1
    exact ⟨h1, h2⟩
  have hpart_out : ∀ j, s < j → j < q → (x2 : ZMod l) + j • t ∉ B ∧ (x2 : ZMod l) + (m : ZMod l) + j • t ∉ B := by
    have hback : ∀ d < s, (x2 : ZMod l) - (d + 1) • t ∉ B ∧ (x2 : ZMod l) + (m : ZMod l) - (d + 1) • t ∉ B := by
      intro d hd
      induction d with
      | zero =>
        simp only [zero_add, one_nsmul]
        exact ⟨hshift_bwd_stop _ hx2_eq, hshift_bwd_stop _ (by rw [mul_add, hx2_eq, h2m_zero, add_zero])⟩
      | succ d ih =>
        have hprev := ih (by omega)
        have hnot_g1 : ∀ off : ZMod l, 2 * off = 0 → 2 * ((x2 : ZMod l) + off - (d + 1 + 1) • t) ≠ g1z := by
          intro off hoff h2z
          have : (2 * (d + 1) + 1) • t = 0 := by
            have h1 : 2 * ((x2 : ZMod l) + off - (d + 1 + 1) • t) = g2z + 2 * off - (2 * (d + 2)) • t := by
              rw [mul_sub, mul_add, hx2_eq, nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
            rw [h1, hoff, add_zero] at h2z
            have h2z' : g2z - (2 * (d + 2) : ℕ) * t = g1z := by simpa [nsmul_eq_mul] using h2z
            rw [nsmul_eq_mul]; push_cast at h2z' ⊢
            dsimp [t] at *
            linear_combination -h2z'
          have hle1 := Nat.le_of_dvd (by omega) (hord_t ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr this)
          omega
        constructor
        · intro hin
          have hfwd := hshift_fwd _ hin (by simpa using hnot_g1 0 (mul_zero 2))
          have heq : (x2 : ZMod l) - (d + 1 + 1) • t + t = (x2 : ZMod l) - (d + 1) • t := by
            rw [succ_nsmul]; abel
          exact hprev.1 (heq ▸ hfwd)
        · intro hin
          have hfwd := hshift_fwd _ hin (hnot_g1 (m : ZMod l) h2m_zero)
          have heq : (x2 : ZMod l) + (m : ZMod l) - (d + 1 + 1) • t + t =
              (x2 : ZMod l) + (m : ZMod l) - (d + 1) • t := by
            rw [succ_nsmul]; abel
          exact hprev.2 (heq ▸ hfwd)
    intro j hsj hjq
    set d := q - 1 - j
    have h1 : j • t + (d + 1) • t = 0 := by rw [← add_nsmul, show j + (d + 1) = q by omega, hqt]
    have hjeq : j • t = -((d + 1) • t) := eq_neg_of_add_eq_zero_left h1
    rw [hjeq, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hback d (by omega)
  have hpart_sym : ∀ z : ZMod l, (z.val % step = k1 ∨ z.val % step = k2) →
      (z ∈ B ↔ z + (m : ZMod l) ∈ B) := by
    intro z hz
    have hex_j : ∃ j < q, z = (x2 : ZMod l) + j • t ∨ z = (x2 : ZMod l) + (m : ZMod l) + j • t := by
      have hbase : z.val % step = x2 % step ∨ z.val % step = (x2 + m) % step := by
        rcases hx2_mod with hx2k1 | hx2k2
        · have hx2m : (x2 + m) % step = k2 := by rw [Nat.add_mod, hx2k1, hm_mod_step]; exact hk12_rel.1
          rcases hz with h | h <;> [left; right] <;> omega
        · have hx2m : (x2 + m) % step = k1 := by rw [Nat.add_mod, hx2k2, hm_mod_step]; exact hk12_rel.2
          rcases hz with h | h <;> [right; left] <;> omega
      rcases hbase with hsame | hshift
      · obtain ⟨j, hj⟩ := eq_add_nsmul_of_mod_eq l t hsame.symm
        rw [ZMod.natCast_zmod_val, nsmul_mod_of_eq_zero hqt j] at hj
        exact ⟨j % q, Nat.mod_lt j hq_pos, Or.inl hj⟩
      · obtain ⟨j, hj⟩ := eq_add_nsmul_of_mod_eq l t hshift.symm
        rw [ZMod.natCast_zmod_val, nsmul_mod_of_eq_zero hqt j] at hj
        push_cast at hj
        exact ⟨j % q, Nat.mod_lt j hq_pos, Or.inr hj⟩
    rcases hex_j with ⟨j, hjq, rfl | rfl⟩
    · by_cases hjs : j ≤ s
      · have h := hpart_in j hjs
        have heq : (x2 : ZMod l) + j • t + (m : ZMod l) = (x2 : ZMod l) + (m : ZMod l) + j • t := by abel
        rw [heq]; exact ⟨fun _ => h.2, fun _ => h.1⟩
      · have h := hpart_out j (by omega) hjq
        have heq : (x2 : ZMod l) + j • t + (m : ZMod l) = (x2 : ZMod l) + (m : ZMod l) + j • t := by abel
        rw [heq]; exact ⟨fun hp => absurd hp h.1, fun hp => absurd hp h.2⟩
    · by_cases hjs : j ≤ s
      · have h := hpart_in j hjs
        have heq : (x2 : ZMod l) + (m : ZMod l) + j • t + (m : ZMod l) = (x2 : ZMod l) + j • t := by
          have h2m : (m : ZMod l) + (m : ZMod l) = 0 := by rw [← two_mul]; exact h2m_zero
          linear_combination h2m
        rw [heq]; exact ⟨fun _ => h.1, fun _ => h.2⟩
      · have h := hpart_out j (by omega) hjq
        have heq : (x2 : ZMod l) + (m : ZMod l) + j • t + (m : ZMod l) = (x2 : ZMod l) + j • t := by
          have h2m : (m : ZMod l) + (m : ZMod l) = 0 := by rw [← two_mul]; exact h2m_zero
          linear_combination h2m
        rw [heq]; exact ⟨fun hp => absurd hp h.2, fun hp => absurd hp h.1⟩
  have hz_asym_notk : z_asym.val % step ≠ k1 ∧ z_asym.val % step ≠ k2 := by
    constructor <;> intro h <;> exact hz_asym_not ((hpart_sym z_asym (by tauto)).mp hz_asym_B)
  have hc_ge2 : 2 ≤ c := by
    by_contra hlt
    have hc1 : c = 1 := by omega
    have hstep2 : step = 2 := by omega
    have hmod_lt : z_asym.val % step < step := Nat.mod_lt _ hstep_pos
    omega
  have hpart_two : ∀ k, (k = k1 ∨ k = k2) →
      ∃ u1 u2 : ℕ, u1 ∈ A0 ∧ u2 ∈ A0 ∧ u1 < u2 ∧ u1 % step = k ∧ u2 % step = k := by
    intro k hk_in
    have h0in := hpart_in 0 (by omega)
    have h1in := hpart_in 1 (by omega)
    have ht_step : t.val % step = 0 := Nat.mod_eq_zero_of_dvd hstep_dvd_t
    have hpair_of : ∀ base : ZMod l, base ∈ B → base + t ∈ B → base.val % step = k →
        ∃ u1 u2 : ℕ, u1 ∈ A0 ∧ u2 ∈ A0 ∧ u1 < u2 ∧ u1 % step = k ∧ u2 % step = k := by
      intro base hb1 hb2 hbmod
      have hne : base.val ≠ (base + t).val := fun h => ht_ne0 (by
        have := ZMod.val_injective l h; linear_combination -this)
      have hb1A : base.val ∈ A0 := (mem_B_iff_mem_A0 A l hle base.val_lt).mp (by rwa [ZMod.natCast_zmod_val])
      have hb2A : (base + t).val ∈ A0 := (mem_B_iff_mem_A0 A l hle (base + t).val_lt).mp (by rwa [ZMod.natCast_zmod_val])
      have hb2mod : (base + t).val % step = k := by
        rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hstep_dvd_l, Nat.add_mod, hbmod, ht_step, add_zero]
        exact Nat.mod_eq_of_lt (by rcases hk_in with rfl | rfl <;> [exact hk1_lt; exact hk2_lt])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨base.val, (base + t).val, hb1A, hb2A, hlt, hbmod, hb2mod⟩
      · exact ⟨(base + t).val, base.val, hb2A, hb1A, hgt, hb2mod, hbmod⟩
    have hx2_lt_l : x2 < l := by omega
    have hx2m_lt_l : x2 + m < l := by omega
    rcases hx2_mod with hx2k1 | hx2k2
    · rcases hk_in with rfl | rfl
      · exact hpair_of (x2 : ZMod l) (by simpa using h0in.1) (by simpa using h1in.1)
          (by rw [ZMod.val_natCast_of_lt hx2_lt_l]; exact hx2k1)
      · exact hpair_of ((x2 + m : ℕ) : ZMod l) (by push_cast; simpa using h0in.2)
          (by push_cast; simpa using h1in.2)
          (by rw [ZMod.val_natCast_of_lt hx2m_lt_l, Nat.add_mod, hx2k1, hm_mod_step]; exact hk12_rel.1)
    · rcases hk_in with rfl | rfl
      · exact hpair_of ((x2 + m : ℕ) : ZMod l) (by push_cast; simpa using h0in.2)
          (by push_cast; simpa using h1in.2)
          (by rw [ZMod.val_natCast_of_lt hx2m_lt_l, Nat.add_mod, hx2k2, hm_mod_step]; exact hk12_rel.2)
      · exact hpair_of (x2 : ZMod l) (by simpa using h0in.1) (by simpa using h1in.1)
          (by rw [ZMod.val_natCast_of_lt hx2_lt_l]; exact hx2k2)
  -- Subcase B1
  by_cases hB1 : ∃ f < step, f ≠ k1 ∧ f ≠ k2 ∧ f ∈ A0 ∧
      ∃ k, (k = k1 ∨ k = k2) ∧ (f + k) % step ≠ k1 ∧ (f + k) % step ≠ k2 ∧ (f + k) % step ∉ A0
  · rcases hB1 with ⟨f, hf_lt, hfk1, hfk2, hfA0, k, hk_in, hfk_nk1, hfk_nk2, hfk_notA0⟩
    obtain ⟨u1, u2, hu1A0, hu2A0, hu12, hu1_mod, hu2_mod⟩ := hpart_two k hk_in
    have hu1_lt : u1 < l := by have := hle u1 (Finset.mem_of_mem_erase hu1A0); have := Finset.ne_of_mem_erase hu1A0; omega
    have hu2_lt : u2 < l := by have := hle u2 (Finset.mem_of_mem_erase hu2A0); have := Finset.ne_of_mem_erase hu2A0; omega
    have hdiff_step : step ∣ u2 - u1 := (Nat.modEq_iff_dvd' (le_of_lt hu12)).mp (by omega : u1 % step = u2 % step)
    have hdiff_ge : step ≤ u2 - u1 := Nat.le_of_dvd (by omega) hdiff_step
    have hr_lt : u1 + f < l := by omega
    have hr_pos : 0 < u1 + f := by
      by_contra h0r
      have hu10 : u1 = 0 := by omega
      have hf0 : f = 0 := by omega
      have hk0 : k = 0 := by rw [← hu1_mod, hu10]; simp
      rcases hk_in with rfl | rfl <;> omega
    have hr_mod : (u1 + f) % step = (f + k) % step := by
      rw [Nat.add_mod, hu1_mod, Nat.mod_eq_of_lt hf_lt, add_comm]
    have hr_notA : u1 + f ∉ A := by
      intro hmem
      have hmem0 : u1 + f ∈ A0 := Finset.mem_erase.mpr ⟨by omega, hmem⟩
      have hmod_eq : (u1 + f) % step = ((f + k) % step) % step := by rw [hr_mod, Nat.mod_mod]
      have hfk_lt_l : (f + k) % step < l := lt_of_lt_of_le (Nat.mod_lt _ hstep_pos) (by
        have : step ≤ q * step := Nat.le_mul_of_pos_left step hq_pos; omega)
      exact hfk_notA0 ((hcoset_const (u1 + f) ((f + k) % step) hr_lt hfk_lt_l
        hmod_eq (by rw [hr_mod]; exact hfk_nk1) (by rw [hr_mod]; exact hfk_nk2)).mp hmem0)
    have hf_ne_u1 : u1 ≠ f := by
      intro h; subst h
      rw [Nat.mod_eq_of_lt hf_lt] at hu1_mod
      rcases hk_in with rfl | rfl <;> [exact hfk1 hu1_mod; exact hfk2 hu1_mod]
    set f2 := f + l - (u2 - u1)
    have hf2_lt : f2 < l := by omega
    have hf2_mod : f2 % step = f % step := by
      rcases Nat.dvd_sub hstep_dvd_l hdiff_step with ⟨v, hv⟩
      have hf2_eq : f2 = f + v * step := by
        have h1 : l - (u2 - u1) = v * step := by rw [hv, mul_comm]
        dsimp [f2]; omega
      rw [hf2_eq, Nat.add_mul_mod_self_right]
    have hf_lt_l : f < l := lt_of_lt_of_le hf_lt (by
      have : step ≤ q * step := Nat.le_mul_of_pos_left step hq_pos; omega)
    have hf2A0 : f2 ∈ A0 := (hcoset_const f f2 hf_lt_l hf2_lt hf2_mod.symm
      (by rw [Nat.mod_eq_of_lt hf_lt]; exact hfk1) (by rw [Nat.mod_eq_of_lt hf_lt]; exact hfk2)).mp hfA0
    have hf2_ne_u2 : u2 ≠ f2 := by
      intro h
      rw [h] at hu2_mod
      rw [Nat.mod_eq_of_lt hf_lt] at hf2_mod
      rcases hk_in with rfl | rfl <;> [exact hfk1 (hf2_mod.symm.trans hu2_mod); exact hfk2 (hf2_mod.symm.trans hu2_mod)]
    refine ⟨u1 + f, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Ioo.mpr ⟨hr_pos, hr_lt⟩, hr_notA⟩,
      add_mem_restrictedSumset (Finset.mem_of_mem_erase hu1A0) (Finset.mem_of_mem_erase hfA0) hf_ne_u1, ?_⟩⟩
    have : u1 + f + l = u2 + f2 := by omega
    rw [this]
    exact add_mem_restrictedSumset (Finset.mem_of_mem_erase hu2A0) (Finset.mem_of_mem_erase hf2A0) hf2_ne_u2
  -- Subcase B2: delegate to proof_H2b_subcaseB2
  push Not at hB1
  have hstep_le_l : step ≤ l := by
    have : step ≤ q * step := Nat.le_mul_of_pos_left step hq_pos; omega
  have h0_notk : 0 ≠ k1 ∧ 0 ≠ k2 := by
    by_contra h0in
    have hk_0c : (k1 = 0 ∧ k2 = c) ∨ (k1 = c ∧ k2 = 0) := by
      have : 0 = k1 ∨ 0 = k2 := by tauto
      rcases this with h | h
      · left; refine ⟨h.symm, ?_⟩; have := hk12_rel.1; rw [← h, zero_add, Nat.mod_eq_of_lt (by omega)] at this; exact this.symm
      · right; refine ⟨?_, h.symm⟩; have := hk12_rel.2; rw [← h, zero_add, Nat.mod_eq_of_lt (by omega)] at this; exact this.symm
    set f := z_asym.val % step
    have hf_lt : f < step := Nat.mod_lt _ hstep_pos
    have hfA0 : f ∈ A0 := by
      have hzA0 : z_asym.val ∈ A0 := (mem_B_iff_mem_A0 A l hle z_asym.val_lt).mp (by rwa [ZMod.natCast_zmod_val])
      exact (hcoset_const z_asym.val f z_asym.val_lt (by omega) (by simp [f]) hz_asym_notk.1 hz_asym_notk.2).mp hzA0
    have hc_in : c = k1 ∨ c = k2 := by rcases hk_0c with ⟨_, h⟩ | ⟨h, _⟩ <;> [right; left] <;> exact h.symm
    have hfc_nk1 : (f + c) % step ≠ k1 := by
      intro heq
      rcases hk_0c with ⟨hk10, hk2c⟩ | ⟨hk1c, hk20⟩
      · rw [hk10] at heq
        have : f = c := by
          by_cases hlt : f + c < step
          · rw [Nat.mod_eq_of_lt hlt] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        exact hz_asym_notk.2 (by omega)
      · rw [hk1c] at heq
        have : f = 0 := by
          by_cases hlt : f + c < step
          · rw [Nat.mod_eq_of_lt hlt] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        exact hz_asym_notk.2 (by omega)
    have hfc_nk2 : (f + c) % step ≠ k2 := by
      intro heq
      rcases hk_0c with ⟨hk10, hk2c⟩ | ⟨hk1c, hk20⟩
      · rw [hk2c] at heq
        have : f = 0 := by
          by_cases hlt : f + c < step
          · rw [Nat.mod_eq_of_lt hlt] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        exact hz_asym_notk.1 (by omega)
      · rw [hk20] at heq
        have : f = c := by
          by_cases hlt : f + c < step
          · rw [Nat.mod_eq_of_lt hlt] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        exact hz_asym_notk.1 (by omega)
    have hfc_A0 : (f + c) % step ∈ A0 := hB1 f hf_lt hz_asym_notk.1 hz_asym_notk.2 hfA0 c hc_in hfc_nk1 hfc_nk2
    have hzm_mod : (z_asym + (m : ZMod l)).val % step = (f + c) % step := by
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hstep_dvd_l, Nat.add_mod,
        ZMod.val_natCast_of_lt (by omega : m < l), hm_mod_step]
    have hzm_A0 : (z_asym + (m : ZMod l)).val ∈ A0 :=
      (hcoset_const ((f + c) % step) (z_asym + (m : ZMod l)).val
        (lt_of_lt_of_le (Nat.mod_lt _ hstep_pos) hstep_le_l) (z_asym + (m : ZMod l)).val_lt
        (by rw [hzm_mod, Nat.mod_mod]) (by rw [Nat.mod_mod]; exact hfc_nk1) (by rw [Nat.mod_mod]; exact hfc_nk2)).mp hfc_A0
    have hzm_B : z_asym + (m : ZMod l) ∈ B := by
      have h := (mem_B_iff_mem_A0 A l hle (z_asym + (m : ZMod l)).val_lt).mpr hzm_A0
      rwa [ZMod.natCast_zmod_val] at h
    exact hz_asym_not hzm_B
  have hH_in_A0 : ∀ j < q, j * step ∈ A0 := by
    intro j hjq
    have hjlt : j * step < l := by
      calc j * step < q * step := Nat.mul_lt_mul_of_pos_right hjq hstep_pos
      _ = l := hq_mul
    exact (hcoset_const 0 (j * step) hlpos hjlt (by simp) (by simpa using h0_notk.1)
      (by simpa using h0_notk.2)).mp (Finset.mem_erase.mpr ⟨by omega, h0⟩)
  set r1 := min k1 k2
  have hr1_lt_c : r1 < c := by
    have h1 := hk12_rel.1
    by_cases hlt : k1 < c
    · omega
    · have : k2 = k1 - c := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      omega
  have hr1_pos : 0 < r1 := by omega
  have hr1_in : r1 = k1 ∨ r1 = k2 := min_choice k1 k2
  have hS1_lt : ∀ j < q, r1 + j * step < l := by
    intro j hjq
    have h1 : (j + 1) * step ≤ q * step := Nat.mul_le_mul_right step (by omega)
    have h2 : (j + 1) * step = j * step + step := by ring
    omega
  have hS2_lt : ∀ j < q, (r1 + c) + j * step < l := by
    intro j hjq
    have h1 : (j + 1) * step ≤ q * step := Nat.mul_le_mul_right step (by omega)
    have h2 : (j + 1) * step = j * step + step := by ring
    omega
  have hS1_iff_S2 : ∀ j < q,
      j ∈ (Finset.range q).filter (fun j => r1 + j * step ∈ A0) ↔
      (j + s) % q ∈ (Finset.range q).filter (fun j => (r1 + c) + j * step ∈ A0) := by
    intro j hjq
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hq_pos, true_and, hjq]
    have hlt1 := hS1_lt j hjq
    have hlt2 := hS2_lt ((j + s) % q) (Nat.mod_lt _ hq_pos)
    rw [← mem_B_iff_mem_A0 A l hle hlt1, ← mem_B_iff_mem_A0 A l hle hlt2]
    have hmod_r1 : ((r1 + j * step : ℕ) : ZMod l).val % step = r1 := by
      rw [ZMod.val_natCast_of_lt hlt1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hsym_j := hpart_sym ((r1 + j * step : ℕ) : ZMod l) (by rw [hmod_r1]; exact hr1_in)
    have hcast_eq : ((r1 + j * step : ℕ) : ZMod l) + (m : ZMod l) =
        (((r1 + c) + (j + s) % q * step : ℕ) : ZMod l) := by
      have hdiv := Nat.div_add_mod (j + s) q
      have h1 : (j + s) * step = ((j + s) / q) * l + (j + s) % q * step := by
        calc (j + s) * step = (q * ((j + s) / q) + (j + s) % q) * step := by rw [hdiv]
        _ = ((j + s) / q) * (q * step) + (j + s) % q * step := by ring
        _ = ((j + s) / q) * l + (j + s) % q * step := by rw [hq_mul]
      have hnat : (r1 + j * step) + m = ((r1 + c) + (j + s) % q * step) + ((j + s) / q) * l := by
        linarith
      have h := congr_arg (Nat.cast : ℕ → ZMod l) hnat
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at h
      push_cast
      exact h
    rwa [hcast_eq] at hsym_j
  have hS1_card : ((Finset.range q).filter (fun j => r1 + j * step ∈ A0)).card = s + 1 := by
    have hex_base : ∃ base : ZMod l, (base = (x2 : ZMod l) ∨ base = (x2 : ZMod l) + (m : ZMod l)) ∧
        base.val % step = r1 := by
      rcases hx2_mod with hx2k1 | hx2k2
      · rcases hr1_in with hr1 | hr1
        · exact ⟨(x2 : ZMod l), Or.inl rfl, by rw [ZMod.val_natCast_of_lt (by omega : x2 < l), hr1, hx2k1]⟩
        · exact ⟨(x2 : ZMod l) + (m : ZMod l), Or.inr rfl, by
            have : (x2 : ZMod l) + (m : ZMod l) = ((x2 + m : ℕ) : ZMod l) := by push_cast; rfl
            rw [this, ZMod.val_natCast_of_lt (by omega : x2 + m < l), Nat.add_mod, hx2k1, hm_mod_step, hr1]
            exact hk12_rel.1⟩
      · rcases hr1_in with hr1 | hr1
        · exact ⟨(x2 : ZMod l) + (m : ZMod l), Or.inr rfl, by
            have : (x2 : ZMod l) + (m : ZMod l) = ((x2 + m : ℕ) : ZMod l) := by push_cast; rfl
            rw [this, ZMod.val_natCast_of_lt (by omega : x2 + m < l), Nat.add_mod, hx2k2, hm_mod_step, hr1]
            exact hk12_rel.2⟩
        · exact ⟨(x2 : ZMod l), Or.inl rfl, by rw [ZMod.val_natCast_of_lt (by omega : x2 < l), hr1, hx2k2]⟩
    rcases hex_base with ⟨base, hbase_eq, hbase_mod⟩
    set φ : ℕ → ℕ := fun i => (base + i • t).val / step
    have hφ_eq : ∀ i, r1 + φ i * step = (base + i • t).val := by
      intro i
      have hmod : (base + i • t).val % step = r1 := by
        have hcast : ((base.val + i * t.val : ℕ) : ZMod l) = base + i • t := by simp [nsmul_eq_mul]
        rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hstep_dvd_l]
        rcases hstep_dvd_t with ⟨v, hv⟩
        rw [hv, show i * (step * v) = (i * v) * step by ring, Nat.add_mul_mod_self_right, hbase_mod]
      have hdiv := Nat.div_add_mod (base + i • t).val step
      dsimp [φ]; rw [mul_comm]; omega
    have hS1_eq_img : (Finset.range q).filter (fun j => r1 + j * step ∈ A0) = (Finset.range (s + 1)).image φ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hjq, hjA0⟩
        have hlt := hS1_lt j hjq
        have hjB : ((r1 + j * step : ℕ) : ZMod l) ∈ B := (mem_B_iff_mem_A0 A l hle hlt).mpr hjA0
        have hmod_same : base.val % step = (r1 + j * step) % step := by
          rw [hbase_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨i, hi⟩ := eq_add_nsmul_of_mod_eq l t hmod_same
        rw [ZMod.natCast_zmod_val, nsmul_mod_of_eq_zero hqt i] at hi
        set i' := i % q
        have hi'_lt : i' < q := Nat.mod_lt i hq_pos
        have hi'_le : i' ≤ s := by
          by_contra hgt
          have hout := hpart_out i' (by omega) hi'_lt
          rw [hi] at hjB
          rcases hbase_eq with rfl | rfl
          · exact hout.1 hjB
          · exact hout.2 hjB
        refine ⟨i', by omega, ?_⟩
        have hval := congr_arg ZMod.val hi
        rw [ZMod.val_natCast_of_lt hlt] at hval
        dsimp [φ]; rw [← hval]
        have hmul_div : (r1 + j * step) / step = j := by
          rw [Nat.add_mul_div_right _ _ hstep_pos, Nat.div_eq_of_lt (by omega), zero_add]
        exact hmul_div
      · rintro ⟨i, hi, rfl⟩
        have hlt : (base + i • t).val < l := (base + i • t).val_lt
        have hφ_lt : φ i < q := by
          by_contra hge
          have : q * step ≤ φ i * step := Nat.mul_le_mul_right step (by omega)
          have := hφ_eq i; omega
        refine ⟨hφ_lt, ?_⟩
        rw [hφ_eq i, ← mem_B_iff_mem_A0 A l hle hlt, ZMod.natCast_zmod_val]
        have hin := hpart_in i (by omega)
        rcases hbase_eq with rfl | rfl
        · exact hin.1
        · exact hin.2
    rw [hS1_eq_img, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hval_eq : (base + i • t).val = (base + j • t).val := by
      have h1 := hφ_eq i; have h2 := hφ_eq j; rw [hij] at h1; omega
    have hti : i • t = j • t := add_left_cancel (ZMod.val_injective l hval_eq)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : (j - i) • t = 0 := by
        have h1 : (j - i) • t + i • t = 0 + i • t := by
          rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt), zero_add]
          exact hti.symm
        exact add_right_cancel h1
      have := Nat.le_of_dvd (by omega) (hord_t ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)
      omega
    · have h0 : (i - j) • t = 0 := by
        have h1 : (i - j) • t + j • t = 0 + j • t := by
          rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt), zero_add]
          exact hti
        exact add_right_cancel h1
      have := Nat.le_of_dvd (by omega) (hord_t ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)
      omega
  have hm_eq' : m = c * (2 * s + 1) := by rw [← hq_eq_2s1]; exact hcm_eq.symm
  have hk1_eq2c : k1 = (g1 / 2) % (2 * c) := by dsimp [k1, x1]; rw [hstep_eq]
  rw [hstep_eq] at hk12_rel hcoset_const hH_in_A0 hS1_card hS1_iff_S2
  rw [hq_eq_2s1] at hH_in_A0 hS1_card hS1_iff_S2
  subst hl2m
  exact proof_H2b_subcaseB2 A m c s g1 hc_ge2 hs_pos hm_eq' hg1_Ioo.2 hg1_notA hg1_ev
    k1 k2 hk1_eq2c hk12_rel h0_notk hH_in_A0 hcoset_const r1 hr1_lt_c hr1_pos hr1_in hS1_card hS1_iff_S2

/-- Complete proof of H2 (`2k - 4 ≤ l ≤ 2k - 3` ⇒ `|2^A| ≥ 3k - 7`). -/
theorem proof_H2 (A : Finset ℕ) (l : ℕ) (hk : 7 < A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (hlo : 2 * A.card ≤ l + 4) (hhi : l + 3 ≤ 2 * A.card) :
    3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  by_cases h : l + 3 = 2 * A.card
  · exact proof_H2a A l hk h0 hl hle h
  · exact proof_H2b A l hk h0 hl hle (by omega)


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_04760.main := by
  intro h1 h2 A l hk h0 hl hle hg
  by_cases hs : l ≤ 2 * A.card - 5
  · rw [if_pos hs]
    exact proof_H1 A l hk h0 hl hle (by omega)
  · rw [if_neg hs]
    by_cases hb : l + 3 ≤ 2 * A.card
    · exact proof_H2 A l hk h0 hl hle (by omega) hb
    · by_cases hx : ∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4
      · exact h2 A l hk h0 hl hle hg (by omega) hx
      · refine h1 A l hk h0 hl hle hg (by omega) ?_
        intro a ha hal
        by_contra hc
        exact hx ⟨a, ha, hal, by omega⟩

end OMA.R_arxiv_2608_04760_R2
