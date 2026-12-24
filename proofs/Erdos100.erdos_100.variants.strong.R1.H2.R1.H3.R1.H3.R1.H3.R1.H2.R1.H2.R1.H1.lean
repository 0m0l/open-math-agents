import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Copied from proofs/Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.lean (same statement)
-- Slab case: from proofs/Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H3.R1.H1.lean

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

/-- The separation condition in an arbitrary metric space. -/
def Sep {E : Type*} [MetricSpace E] (A : Finset E) : Prop :=
  ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
    dist p₁ q₁ ≠ dist p₂ q₂ → |dist p₁ q₁ - dist p₂ q₂| ≥ 1

lemma abs_mul_nn (x : ℝ) {s : ℝ} (hs : 0 ≤ s) : |x| * s = |x * s| := by
  rw [abs_mul, abs_of_nonneg hs]

lemma gap_le {S : Finset ℝ} (hne : S.Nonempty) {c : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|) :
    ((S.card : ℝ) - 1) * c ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : c ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

lemma gap_le_of_mem {S : Finset ℝ} (hne : S.Nonempty) {c lo hi : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|)
    (hlo : ∀ s ∈ S, lo ≤ s) (hhi : ∀ s ∈ S, s ≤ hi) :
    ((S.card : ℝ) - 1) * c ≤ hi - lo := by
  have h := gap_le hne hsep
  linarith [hlo _ (Finset.min'_mem S hne), hhi _ (Finset.max'_mem S hne)]

/-- Elements followed by a gap of length at least two are few. -/
lemma two_step {S T : Finset ℝ} {D : ℝ} (hne : S.Nonempty) (hTS : T ⊆ S)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|)
    (hD : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ D)
    (hT : ∀ t ∈ T, ∀ s ∈ S, t < s → t + 2 ≤ s) :
    (S.card : ℝ) + T.card ≤ D + 2 := by
  classical
  have hord : ∀ s ∈ S, ∀ t ∈ S, s < t → s + 1 ≤ t := by
    intro s hs t ht hst
    have h := hsep t ht s hs hst.ne'
    rw [abs_of_pos (by linarith)] at h
    linarith
  have hdisj : Disjoint S (T.image (fun t => t + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx'
    linarith [hT t ht _ hx (by linarith)]
  have hcard : (S ∪ T.image (fun t => t + 1)).card = S.card + T.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective (1 : ℝ))]
  have hcross : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - (t + 1)| := by
    intro s hs t ht
    rcases lt_or_ge t s with h | h
    · have := hT t ht s hs h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith)]
      linarith
  have hU : ∀ s ∈ S ∪ T.image (fun t => t + 1), ∀ t ∈ S ∪ T.image (fun t => t + 1),
      s ≠ t → (1 : ℝ) ≤ |s - t| := by
    intro s hs t ht hst
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact hsep s hs t ht hst
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
      exact hcross s hs t' ht'
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      rw [abs_sub_comm]
      exact hcross t ht s' hs'
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      have := hsep s' (hTS hs') t' (hTS ht') (fun h => hst (by rw [h]))
      rwa [add_sub_add_right_eq_sub]
  have h := gap_le_of_mem (lo := S.min' hne) (hi := S.max' hne + 1)
    (hne.mono Finset.subset_union_left) hU
    (by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · exact Finset.min'_le S s hs
      · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        linarith [Finset.min'_le S s' (hTS hs')])
    (by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · linarith [Finset.le_max' S s hs]
      · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
        linarith [Finset.le_max' S s' (hTS hs')])
  rw [hcard] at h
  push_cast at h
  linarith [le_trans (le_abs_self _) (hD _ (Finset.max'_mem S hne) _ (Finset.min'_mem S hne))]

section Plane

variable {E : Type*} [MetricSpace E] {A : Finset E} {X Y : E → ℝ}

lemma one_le_dist (hsep : Sep A) {p q : E} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    1 ≤ dist p q := by
  have h := hsep p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr hpq)
  rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h

lemma abs_X_le (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2) (p q : E) :
    |X p - X q| ≤ dist p q :=
  abs_le_of_sq_le_sq (by rw [hXY]; nlinarith [sq_nonneg (Y p - Y q)]) dist_nonneg

lemma dist_on_line (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    {p q : E} (h : Y p = Y q) : dist p q = |X p - X q| :=
  (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by rw [sq_abs, hXY, h]; ring)

/-- If all but `M` points lie on a line and the diameter is less than `n - 1`, then every
point lies on that line. -/
lemma line_rich (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n M : ℕ} {D : ℝ} (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hDn : D < (n : ℝ) - 1) {c : ℝ} {B : Finset E} (hBA : B ⊆ A) (hBc : ∀ p ∈ B, Y p = c)
    (hBcard : n ≤ B.card + M) (hn : 6 * M + 10 ≤ n)
    {p : E} (hp : p ∈ A) : Y p = c := by
  classical
  by_contra hpc
  have hdB : ∀ a ∈ B, ∀ b ∈ B, dist a b = |X a - X b| := fun a ha b hb =>
    dist_on_line hXY (by rw [hBc a ha, hBc b hb])
  have hinj : Set.InjOn X (B : Set E) := by
    intro a ha b hb hab
    have h := hdB a ha b hb
    have hab' : X a = X b := hab
    rw [hab', sub_self, abs_zero] at h
    exact dist_eq_zero.mp h
  set S := B.image X with hSdef
  have hScard : S.card = B.card := Finset.card_image_of_injOn hinj
  have hS1 : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t| := by
    intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a ha b hb]
    exact one_le_dist hsep (hBA ha) (hBA hb) (fun h => hst (by rw [h]))
  have hSD : ∀ s ∈ S, ∀ t ∈ S, |s - t| ≤ D := by
    intro s hs t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a ha b hb]
    exact hD a (hBA ha) b (hBA hb)
  have hSA : ∀ s ∈ S, ∀ t ∈ S, ∀ a ∈ A, ∀ b ∈ A, dist a b ≠ |s - t| →
      1 ≤ |dist a b - (|s - t|)| := by
    intro s hs t ht a ha b hb h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht
    rw [← hdB a' ha' b' hb'] at h ⊢
    exact hsep a b a' b' ha hb (hBA ha') (hBA hb') h
  have hSS : ∀ s ∈ S, ∀ t ∈ S, ∀ s' ∈ S, ∀ t' ∈ S, |s' - t'| ≠ |s - t| →
      1 ≤ |(|s' - t'|) - (|s - t|)| := by
    intro s hs t ht s' hs' t' ht' h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hs'
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht'
    rw [← hdB a' ha' b' hb'] at h ⊢
    exact hSA s hs t ht a' (hBA ha') b' (hBA hb') h
  have hSn : n ≤ S.card + M := by rw [hScard]; exact hBcard
  have hSn' : (n : ℝ) ≤ S.card + M := by exact_mod_cast hSn
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  -- the smallest spacing
  obtain ⟨⟨a₀, b₀⟩, hab₀, hmin⟩ := Finset.exists_min_image S.offDiag (fun x => |x.1 - x.2|)
    (by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩)
  obtain ⟨ha₀, hb₀, hne₀⟩ := Finset.mem_offDiag.mp hab₀
  simp only at ha₀ hb₀ hne₀ hmin
  obtain ⟨e, he⟩ : ∃ e, e = |a₀ - b₀| := ⟨_, rfl⟩
  have he1 : 1 ≤ e := he ▸ hS1 a₀ ha₀ b₀ hb₀ hne₀
  have hmin' : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → e ≤ |s - t| := fun s hs t ht hst =>
    he ▸ hmin (s, t) (Finset.mem_offDiag.mpr ⟨hs, ht, hst⟩)
  have hMn : (M : ℝ) + M + 10 ≤ n := by exact_mod_cast (show M + M + 10 ≤ n by omega)
  have he2 : e < 2 := by
    by_contra hcon
    push Not at hcon
    have h := two_step hSne (Finset.Subset.refl S) hS1 hSD (by
      intro t ht s hs hts
      have := hmin' s hs t ht hts.ne'
      rw [abs_of_pos (by linarith)] at this
      linarith)
    linarith
  set bad := S.filter (fun t => t + e ∉ S) with hbad
  have hbadcard : bad.card ≤ M := by
    have h := two_step hSne (Finset.filter_subset (fun t => t + e ∉ S) S) hS1 hSD (by
      intro t ht s hs hts
      obtain ⟨htS, hte⟩ := Finset.mem_filter.mp ht
      have h1 := hmin' s hs t htS hts.ne'
      have h2 : |s - t| ≠ |a₀ - b₀| := by
        rw [← he, abs_of_pos (by linarith)]
        intro h
        exact hte (by rw [← h]; simpa using hs)
      have h3 := hSS a₀ ha₀ b₀ hb₀ s hs t htS h2
      rw [← he, abs_of_nonneg (by linarith), abs_of_pos (by linarith)] at h3
      linarith)
    have h' : (bad.card : ℝ) < M + 1 := by linarith
    have : bad.card < M + 1 := by exact_mod_cast h'
    omega
  -- the set of all distances is separated, so it has fewer than n elements
  set Δ := (A ×ˢ A).image (fun x => dist x.1 x.2) with hΔdef
  have hΔmem : ∀ a ∈ A, ∀ b ∈ A, dist a b ∈ Δ := fun a ha b hb =>
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hΔsep : ∀ s ∈ Δ, ∀ t ∈ Δ, s ≠ t → 1 ≤ |s - t| := by
    intro s hs t ht hst
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨a', b'⟩, hab', rfl⟩ := Finset.mem_image.mp ht
    exact hsep a b a' b' (Finset.mem_product.mp hab).1 (Finset.mem_product.mp hab).2
      (Finset.mem_product.mp hab').1 (Finset.mem_product.mp hab').2 hst
  have hΔcard : Δ.card < n := by
    have h := gap_le_of_mem (c := 1) (lo := 0) (hi := D) ⟨_, hΔmem p hp p hp⟩ hΔsep
      (by
        intro s hs
        obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hs
        exact dist_nonneg)
      (by
        intro s hs
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
        exact hD a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2)
    have : (Δ.card : ℝ) < n := by linarith
    exact_mod_cast this
  -- distances from the leftmost point of the line
  obtain ⟨m, hm⟩ : ∃ m, m = S.min' hSne := ⟨_, rfl⟩
  have hmS : m ∈ S := hm ▸ Finset.min'_mem S hSne
  have hmle : ∀ s ∈ S, m ≤ s := fun s hs => hm ▸ Finset.min'_le S s hs
  have hSΔ : ∀ s ∈ S, s - m ∈ Δ := by
    intro s hs
    have h0 := hmle s hs
    obtain ⟨a, ha, has⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, hbm⟩ := Finset.mem_image.mp hmS
    have h := hdB a ha b hb
    rw [has, hbm, abs_of_nonneg (by linarith)] at h
    rw [← h]
    exact hΔmem a (hBA ha) b (hBA hb)
  have hsubinj : Function.Injective (fun s : ℝ => s - m) := sub_left_injective
  set Sg := S.image (fun s => s - m) with hSg
  have hSgcard : Sg.card = S.card := Finset.card_image_of_injective _ hsubinj
  have hSgΔ : Sg ⊆ Δ := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact hSΔ s hs
  set good := S.filter (fun t => t + e ∈ S) with hgooddef
  have hgb : good.card + bad.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun t => t + e ∈ S)
  set W1 := Δ \ Sg
  set W2 := bad.image (fun s => s - m)
  have hW1 : W1.card ≤ M := by
    have h : W1.card + Sg.card = Δ.card := Finset.card_sdiff_add_card_eq_card hSgΔ
    omega
  have hW2 : W2.card ≤ M := le_trans Finset.card_image_le hbadcard
  set W := W1 ∪ W2
  have hW : W.card ≤ 2 * M := by
    have h2 : W.card ≤ W1.card + W2.card := Finset.card_union_le W1 W2
    omega
  -- a distance outside `W` can be increased by `e`
  have hWup : ∀ r ∈ Δ, r ∉ W → r + e ∈ Δ := by
    intro r hr hrW
    rw [Finset.mem_union, not_or] at hrW
    obtain ⟨hw1, hw2⟩ := hrW
    have hrSg : r ∈ Sg := by
      by_contra h
      exact hw1 (Finset.mem_sdiff.mpr ⟨hr, h⟩)
    obtain ⟨s, hsS, hs⟩ := Finset.mem_image.mp hrSg
    replace hs : s - m = r := hs
    have h : s + e ∈ S := by
      by_contra h
      exact hw2 (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, h⟩, hs⟩)
    have h' := hSΔ _ h
    rwa [show s + e - m = r + e by rw [← hs]; ring] at h'
  -- the distance from `p` to the nearer one of the points `X a`, `X a + e` of the line
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, ∀ a, g a = min ((X a - X p) ^ 2) ((X a + e - X p) ^ 2) :=
    ⟨_, fun _ => rfl⟩
  -- exceptional points of the line
  set E1 := B.filter (fun a => X a + e ∉ S)
  have hE1 : E1.card ≤ M := by
    refine le_trans (Finset.card_le_card_of_injOn X (t := bad) ?_ ?_) hbadcard
    · intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, h1, rfl⟩, h2⟩)
    · exact hinj.mono (fun a ha => (Finset.mem_filter.mp ha).1)
  set E2 := B.filter (fun a => √(g a + (c - Y p) ^ 2) ∈ W ∧ X a ≠ X p - e / 2)
  have hg0 : ∀ a, 0 ≤ g a := fun a => by rw [hg]; exact le_min (sq_nonneg _) (sq_nonneg _)
  have hE2 : E2.card ≤ 2 * W.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun a => √(g a + (c - Y p) ^ 2))
      (fun a ha => (Finset.mem_filter.mp ha).2.1) 2 ?_
    intro r _
    -- with `t = X a + e / 2 - X p`, the value `g a` is `(|t| - e / 2) ^ 2`
    have hgt : ∀ a, g a = (X a + e / 2 - X p) ^ 2 + e ^ 2 / 4 - e * |X a + e / 2 - X p| := by
      intro a
      rw [hg]
      rcases le_total 0 (X a + e / 2 - X p) with h | h
      · rw [abs_of_nonneg h, min_eq_left (by nlinarith)]; ring
      · rw [abs_of_nonpos h, min_eq_right (by nlinarith)]; ring
    set F := (E2.filter (fun a => √(g a + (c - Y p) ^ 2) = r))
    have hF : ∀ z ∈ F, z ∈ B ∧ g z = r ^ 2 - (c - Y p) ^ 2 := by
      intro z hz
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
      refine ⟨(Finset.mem_filter.mp h1).1, ?_⟩
      rw [← h2, Real.sq_sqrt (by have := hg0 z; positivity)]; ring
    have hside : ∀ P : E → Prop, [DecidablePred P] →
        (∀ a ∈ F, ∀ b ∈ F, P a → P b → g a = g b → X a = X b) → (F.filter P).card ≤ 1 := by
      intro P _ hP
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hb
      exact hinj (hF a h1).1 (hF b h3).1
        (hP a h1 b h3 h2 h4 ((hF a h1).2.trans (hF b h3).2.symm))
    have hsum := Finset.card_filter_add_card_filter_not (s := F) (fun a => X p < X a + e / 2)
    have r1 := hside (fun a => X p < X a + e / 2) (by
      intro a ha b hb h1 h2 h3
      have e1 := (hF a ha).1
      have e2 := (hF b hb).1
      by_contra hne
      have h4 := hmin' (X a) (Finset.mem_image.mpr ⟨a, e1, rfl⟩) (X b)
        (Finset.mem_image.mpr ⟨b, e2, rfl⟩) hne
      rw [hgt, hgt, abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
      have h5 : (X a - X b) * (X a + X b - 2 * X p) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp h5 with h5 | h5
      · exact hne (by linarith)
      · rcases le_abs.mp h4 with h4 | h4 <;> linarith)
    have r2 := hside (fun a => ¬ X p < X a + e / 2) (by
      intro a ha b hb h1 h2 h3
      have e1 := (hF a ha).1
      have e2 := (hF b hb).1
      have h1' := not_lt.mp h1
      have h2' := not_lt.mp h2
      have h1n := lt_of_le_of_ne (show X a ≤ X p - e / 2 by linarith)
        (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
      have h2n := lt_of_le_of_ne (show X b ≤ X p - e / 2 by linarith)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.2
      by_contra hne
      have h4 := hmin' (X a) (Finset.mem_image.mpr ⟨a, e1, rfl⟩) (X b)
        (Finset.mem_image.mpr ⟨b, e2, rfl⟩) hne
      rw [hgt, hgt, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h3
      have h5 : (X a - X b) * (X a + X b + 2 * e - 2 * X p) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp h5 with h5 | h5
      · exact hne (by linarith)
      · rcases le_abs.mp h4 with h4 | h4 <;> linarith)
    omega
  set E3 := B.filter (fun a => X a = X p - e / 2)
  have hE3 : E3.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hb
    exact hinj h1 h3 (h2.trans h4.symm)
  obtain ⟨a, haB, haE⟩ : ∃ a ∈ B, a ∉ E1 ∪ E2 ∪ E3 := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have h1 := Finset.card_union_le (E1 ∪ E2) E3
    have h2 := Finset.card_union_le E1 E2
    omega
  rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at haE
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := haE
  have hae : X a + e ∈ S := by
    by_contra h
    exact ha1 (Finset.mem_filter.mpr ⟨haB, h⟩)
  have haf : X a ≠ X p - e / 2 := fun h => ha3 (Finset.mem_filter.mpr ⟨haB, h⟩)
  have haW : √(g a + (c - Y p) ^ 2) ∉ W := fun h => ha2 (Finset.mem_filter.mpr ⟨haB, h, haf⟩)
  obtain ⟨b, hb, hbt⟩ := Finset.mem_image.mp hae
  have hη : 0 < (c - Y p) ^ 2 := by
    have : c - Y p ≠ 0 := fun h => hpc (by linarith)
    positivity
  have h1 : dist a p ^ 2 = (X a - X p) ^ 2 + (c - Y p) ^ 2 := by rw [hXY, hBc a haB]
  have h2 : dist b p ^ 2 = (X a + e - X p) ^ 2 + (c - Y p) ^ 2 := by rw [hXY, hbt, hBc b hb]
  have hd1 : |X a - X p| < dist a p := abs_lt_of_sq_lt_sq (by rw [h1]; linarith) dist_nonneg
  have hd2 : |X a + e - X p| < dist b p :=
    abs_lt_of_sq_lt_sq (by rw [h2]; linarith) dist_nonneg
  have hdne : dist b p ≠ dist a p := by
    intro h
    rw [h, h1] at h2
    have h3 : e * (2 * (X a - X p) + e) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h3 with h3 | h3
    · linarith
    · exact haf (by linarith)
  have hkey : |dist b p - dist a p| * (dist b p + dist a p) = e * |2 * (X a - X p) + e| := by
    have hs : 0 ≤ dist b p + dist a p := by positivity
    rw [abs_mul_nn _ hs, mul_comm e, abs_mul_nn _ (show 0 ≤ e by linarith)]
    congr 1
    linear_combination h2 - h1
  have htri : |2 * (X a - X p) + e| ≤ |X a - X p| + |X a + e - X p| := by
    have := abs_add_le (X a - X p) (X a + e - X p)
    rwa [show X a - X p + (X a + e - X p) = 2 * (X a - X p) + e by ring] at this
  have hs0 : 0 < dist b p + dist a p := by
    linarith [abs_nonneg (X a - X p), abs_nonneg (X a + e - X p)]
  have hlt : |dist b p - dist a p| < e := by
    by_contra hge
    have h4 : e * (dist b p + dist a p) ≤ e * |2 * (X a - X p) + e| := by
      rw [← hkey]; exact mul_le_mul_of_nonneg_right (not_lt.mp hge) hs0.le
    have h5 := le_of_mul_le_mul_left h4 (by linarith)
    linarith
  obtain ⟨hl1, hl2⟩ := abs_lt.mp hlt
  have hbΔ := hΔmem b (hBA hb) p hp
  have haΔ := hΔmem a (hBA haB) p hp
  have g0 := hΔsep _ hbΔ _ haΔ hdne
  rcases le_total ((X a - X p) ^ 2) ((X a + e - X p) ^ 2) with hle | hle
  · have hga : √(g a + (c - Y p) ^ 2) = dist a p := by
      rw [hg, min_eq_left hle, ← h1, Real.sqrt_sq dist_nonneg]
    rw [hga] at haW
    have hup := hWup _ haΔ haW
    have g1 := hΔsep _ hup _ hbΔ (by intro h; linarith)
    rw [abs_of_pos (by linarith)] at g1
    have hmono : dist a p ≤ dist b p := by
      refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [h1, h2]; linarith
    rw [abs_of_nonneg (by linarith)] at g0
    linarith
  · have hga : √(g a + (c - Y p) ^ 2) = dist b p := by
      rw [hg, min_eq_right hle, ← h2, Real.sqrt_sq dist_nonneg]
    rw [hga] at haW
    have hup := hWup _ hbΔ haW
    have g1 := hΔsep _ hup _ haΔ (by intro h; linarith)
    rw [abs_of_pos (by linarith)] at g1
    have hmono : dist b p ≤ dist a p := by
      refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [h1, h2]; linarith
    rw [abs_of_nonpos (by linarith)] at g0
    linarith

/-- The almost collinear case in coordinates. -/
lemma line_rich_false (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n M : ℕ} (hcard : A.card = n) {D : ℝ}
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hDn : D < (n : ℝ) - 1) {c : ℝ} {B : Finset E} (hBA : B ⊆ A) (hBc : ∀ p ∈ B, Y p = c)
    (hBcard : n ≤ B.card + M) (hn : 6 * M + 10 ≤ n) : False := by
  classical
  have hall : ∀ p ∈ A, Y p = c := fun p hp =>
    line_rich hXY hsep hD hDn hBA hBc hBcard hn hp
  have hd : ∀ a ∈ A, ∀ b ∈ A, dist a b = |X a - X b| := fun a ha b hb =>
    dist_on_line hXY (by rw [hall a ha, hall b hb])
  have hinj : Set.InjOn X (A : Set E) := by
    intro a ha b hb hab
    have h := hd a ha b hb
    have hab' : X a = X b := hab
    rw [hab', sub_self, abs_zero] at h
    exact dist_eq_zero.mp h
  have hSc : (A.image X).card = n := by rw [Finset.card_image_of_injOn hinj, hcard]
  have hne : (A.image X).Nonempty := Finset.card_pos.mp (by omega)
  have h := gap_le hne (c := 1) (by
    intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    rw [← hd a ha b hb]
    exact one_le_dist hsep ha hb (fun h => hst (by rw [h])))
  obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
  obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  rw [← ha', ← hb', hSc] at h
  linarith [le_trans (le_abs_self _) (abs_X_le hXY a b), hD a ha b hb]

/-- Two different points do not both have three different points on one circle around them. -/
lemma no_three (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    {z z' p q r : E} (hz : z ≠ z') (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : dist z p = dist z q) (h2 : dist z p = dist z r)
    (h3 : dist z' p = dist z' q) (h4 : dist z' p = dist z' r) : False := by
  have hN : 0 < (X z' - X z) ^ 2 + (Y z' - Y z) ^ 2 := by
    rw [← hXY]; have := dist_pos.mpr hz.symm; positivity
  have key : ∀ s, p ≠ s → dist z p = dist z s → dist z' p = dist z' s →
      (X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z) =
        2 * ((X p - X z) * (-(Y z' - Y z)) + (Y p - Y z) * (X z' - X z)) ∧
      ((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2) * (X p - X s) =
        ((X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z)) * (-(Y z' - Y z)) ∧
      ((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2) * (Y p - Y s) =
        ((X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z)) * (X z' - X z) := by
    intro s hps e1 e2
    have f1 : dist z p ^ 2 = dist z s ^ 2 := by rw [e1]
    have f2 : dist z' p ^ 2 = dist z' s ^ 2 := by rw [e2]
    rw [hXY, hXY] at f1 f2
    have f3 : (X p - X s) * (X z' - X z) + (Y p - Y s) * (Y z' - Y z) = 0 := by
      linear_combination (f1 - f2) / 2
    have g1 : ((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2) * (X p - X s) =
        ((X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z)) * (-(Y z' - Y z)) := by
      linear_combination (X z' - X z) * f3
    have g2 : ((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2) * (Y p - Y s) =
        ((X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z)) * (X z' - X z) := by
      linear_combination (Y z' - Y z) * f3
    refine ⟨?_, g1, g2⟩
    obtain ⟨a, ha⟩ : ∃ a, a = (X p - X s) * (-(Y z' - Y z)) + (Y p - Y s) * (X z' - X z) :=
      ⟨_, rfl⟩
    rw [← ha] at g1 g2 ⊢
    have ha0 : a ≠ 0 := by
      rintro h0
      rw [h0, zero_mul] at g1 g2
      have k1 := (mul_eq_zero.mp g1).resolve_left hN.ne'
      have k2 := (mul_eq_zero.mp g2).resolve_left hN.ne'
      have k3 := hXY p s
      rw [k1, k2] at k3
      have := dist_pos.mpr hps
      nlinarith
    apply mul_left_cancel₀ ha0
    linear_combination (-((X z' - X z) ^ 2 + (Y z' - Y z) ^ 2)) * f1 +
      a * ha + (-(X p - X s) + 2 * (X p - X z)) * g1 + (-(Y p - Y s) + 2 * (Y p - Y z)) * g2
  obtain ⟨a1, a2, a3⟩ := key q hpq h1 h3
  obtain ⟨b1, b2, b3⟩ := key r hpr h2 h4
  rw [a1] at a2 a3
  rw [b1] at b2 b3
  have k1 : X p - X q = X p - X r := mul_left_cancel₀ hN.ne' (a2.trans b2.symm)
  have k2 : Y p - Y q = Y p - Y r := mul_left_cancel₀ hN.ne' (a3.trans b3.symm)
  have k3 := hXY q r
  rw [show X q - X r = 0 by linarith, show Y q - Y r = 0 by linarith] at k3
  have := dist_pos.mpr hqr
  nlinarith

/-- A large set `C` seen from every point of `Z` under few distances forces `Z` to be small. -/
lemma few_viewers (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {Z C : Finset E} (hZ : Z ⊆ A) (hC : C ⊆ A) (hCne : C.Nonempty) {σ V : ℝ}
    (hσ : ∀ z ∈ Z, ∀ p ∈ C, ∀ q ∈ C, |dist z p - dist z q| ≤ σ) (hσ0 : 0 ≤ σ)
    (hV : σ + 1 ≤ V) (hK : 8 * V ≤ C.card) : (Z.card : ℝ) ≤ 22 * V ^ 2 := by
  classical
  have hV0 : 1 ≤ V := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C.card := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have hK0 : 0 < K := by linarith
  set P := C ×ˢ (C ×ˢ C)
  set R : E → E × E × E → Prop := fun z t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ dist z t.1 = dist z t.2.1 ∧
      dist z t.1 = dist z t.2.2
  have hup : ∀ t ∈ P, (Finset.bipartiteBelow R Z t).card ≤ 1 := by
    intro t _
    refine Finset.card_le_one.mpr ?_
    intro z hz z' hz'
    obtain ⟨_, a1, a2, a3, a4, a5⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, _, _, _, b4, b5⟩ := Finset.mem_filter.mp hz'
    by_contra hne
    exact no_three hXY hne a1 a2 a3 a4 a5 b4 b5
  have hlow : ∀ z ∈ Z, 3 * K ^ 3 / (64 * V ^ 2) ≤
      ((Finset.bipartiteAbove R P z).card : ℝ) := by
    intro z hz
    set cl : E → Finset E := fun p => C.filter (fun q => dist z q = dist z p)
    set G := C.sigma (fun p => ((cl p).erase p).offDiag)
    have hG : G.card ≤ (Finset.bipartiteAbove R P z).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1, x.2.2)) ?_ ?_
      · rintro ⟨p, q, r⟩ hx
        obtain ⟨hp, hqr⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hq, hr, hne⟩ := Finset.mem_offDiag.mp hqr
        obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hq
        obtain ⟨hrp, hr'⟩ := Finset.mem_erase.mp hr
        obtain ⟨hqC, hqd⟩ := Finset.mem_filter.mp hq'
        obtain ⟨hrC, hrd⟩ := Finset.mem_filter.mp hr'
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hqC, hrC⟩⟩,
            fun h => hqp h.symm, fun h => hrp h.symm, hne, hqd.symm, hrd.symm⟩)
      · rintro ⟨p, q, r⟩ _ ⟨p', q', r'⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
    refine le_trans ?_ (Nat.cast_le.mpr hG)
    set big := C.filter (fun p => K / (2 * V) ≤ ((cl p).card : ℝ))
    set small := C.filter (fun p => ¬ K / (2 * V) ≤ ((cl p).card : ℝ))
    have hbs : (big.card : ℝ) + small.card = K := by
      rw [hKdef]
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := C)
        (fun p => K / (2 * V) ≤ ((cl p).card : ℝ))
    set I := C.image (fun p => dist z p)
    have hI : (I.card : ℝ) ≤ V := by
      have hIne : I.Nonempty := hCne.image _
      have h := gap_le (c := 1) hIne (by
        intro s hs t ht hst
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
        exact hsep z p z q (hZ hz) (hC hp) (hZ hz) (hC hq) hst)
      obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp (Finset.max'_mem I hIne)
      obtain ⟨q, hq, hq'⟩ := Finset.mem_image.mp (Finset.min'_mem I hIne)
      rw [← hp', ← hq'] at h
      linarith [le_trans (le_abs_self _) (hσ z hz p hp q hq)]
    have ht0 : 0 < K / (2 * V) := by positivity
    have hsmall : (small.card : ℝ) ≤ K / 2 := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := small) (t := I)
        (f := fun p => dist z p)
        (fun p hp => Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1))
      have h2 : ∀ d ∈ I, ((small.filter (fun p => dist z p = d)).card : ℝ) ≤ K / (2 * V) := by
        intro d _
        rcases (small.filter (fun p => dist z p = d)).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
        · rw [h0]; simp only [Finset.card_empty, Nat.cast_zero]; exact ht0.le
        · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          have hp3 := (Finset.mem_filter.mp hp1).2
          refine le_trans ?_ (not_le.mp hp3).le
          have : small.filter (fun p => dist z p = d) ⊆ cl p := by
            intro q hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq1).1, hq2.trans hp2.symm⟩
          exact_mod_cast Finset.card_le_card this
      have h3 : (small.card : ℝ) ≤ I.card * (K / (2 * V)) := by
        rw [h1]; push_cast
        refine le_trans (Finset.sum_le_sum h2) ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      refine le_trans h3 (le_trans (mul_le_mul_of_nonneg_right hI ht0.le) (le_of_eq ?_))
      field_simp
    have hterm : ∀ p ∈ big, 3 / 8 * (K / (2 * V)) ^ 2 ≤
        ((((cl p).erase p).offDiag).card : ℝ) := by
      intro p hp
      obtain ⟨hpC, hpb⟩ := Finset.mem_filter.mp hp
      have h4 : 4 ≤ K / (2 * V) := by rw [le_div_iff₀ (by linarith)]; linarith
      have hm : 4 ≤ (cl p).card := by exact_mod_cast le_trans h4 hpb
      have hpcl : p ∈ cl p := Finset.mem_filter.mpr ⟨hpC, rfl⟩
      rw [Finset.offDiag_card, Finset.card_erase_of_mem hpcl]
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hm
      rw [hj] at hpb ⊢
      have h5 : (4 + j - 1) * (4 + j - 1) - (4 + j - 1) = (3 + j) * (2 + j) := by
        rw [show 4 + j - 1 = 3 + j by omega]
        apply Nat.sub_eq_of_eq_add
        ring
      rw [h5]
      push_cast at hpb ⊢
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h6 : (K / (2 * V)) ^ 2 ≤ (4 + (j : ℝ)) ^ 2 := pow_le_pow_left₀ ht0.le hpb 2
      nlinarith
    have hsum : (big.card : ℝ) * (3 / 8 * (K / (2 * V)) ^ 2) ≤ G.card := by
      have h1 : (G.card : ℝ) = ∑ p ∈ C, ((((cl p).erase p).offDiag).card : ℝ) := by
        rw [Finset.card_sigma]; push_cast; rfl
      rw [h1]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (show big ⊆ C from Finset.filter_subset _ C)
        (fun _ _ _ => Nat.cast_nonneg _))
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm
    refine le_trans ?_ hsum
    have h7 : K / 2 * (3 / 8 * (K / (2 * V)) ^ 2) = 3 * K ^ 3 / (64 * V ^ 2) := by
      field_simp; ring
    rw [← h7]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Z) (t := P) R
  have h1 : (Z.card : ℝ) * (3 * K ^ 3 / (64 * V ^ 2)) ≤ K ^ 3 := by
    have a1 : (Z.card : ℝ) * (3 * K ^ 3 / (64 * V ^ 2)) ≤
        ∑ z ∈ Z, ((Finset.bipartiteAbove R P z).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hlow
    have a2 : ∑ t ∈ P, (Finset.bipartiteBelow R Z t).card ≤ P.card := by
      refine le_trans (Finset.sum_le_sum hup) ?_
      simp
    have a3 : (P.card : ℝ) = K ^ 3 := by
      rw [Finset.card_product, Finset.card_product, hKdef]; push_cast; ring
    refine le_trans a1 (le_trans ?_ a3.le)
    rw [← hdc] at a2
    exact_mod_cast a2
  have h2 : (Z.card : ℝ) * (3 * K ^ 3 / (64 * V ^ 2)) =
      (Z.card : ℝ) * 3 / (64 * V ^ 2) * K ^ 3 := by ring
  rw [h2] at h1
  have h3 : (Z.card : ℝ) * 3 / (64 * V ^ 2) ≤ 1 := by
    have : 0 < K ^ 3 := by positivity
    by_contra h
    nlinarith [not_le.mp h]
  rw [div_le_one (by positivity)] at h3
  nlinarith

/-- Packing bound for a square box of side `w`. -/
lemma box_base (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {w : ℝ} (hw : 1 ≤ w) (hY : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w)
    {B : Finset E} (hB : B ⊆ A) (hBX : ∀ p ∈ B, ∀ q ∈ B, |X p - X q| ≤ w) (hne : B.Nonempty) :
    (B.card : ℝ) ≤ 25 * w ^ 2 := by
  classical
  obtain ⟨p, hp⟩ := hne
  have hb : ∀ z ∈ B, 0 ≤ 2 * (X z - X p + w) ∧ 2 * (X z - X p + w) ≤ 4 * w ∧
      0 ≤ 2 * (Y z - Y p + w) ∧ 2 * (Y z - Y p + w) ≤ 4 * w := by
    intro z hz
    have h1 := abs_le.mp (hBX z hz p hp)
    have h2 := abs_le.mp (hY z (hB hz) p (hB hp))
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hmap := Finset.card_le_card_of_injOn (s := B)
    (t := Finset.range (⌊4 * w⌋₊ + 1) ×ˢ Finset.range (⌊4 * w⌋₊ + 1))
    (fun z => (⌊2 * (X z - X p + w)⌋₊, ⌊2 * (Y z - Y p + w)⌋₊))
    (by
      intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hb z hz
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor h2)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor h4))⟩))
    (by
      intro z hz z' hz' hzz
      obtain ⟨h1, h2, h3, h4⟩ := hb z hz
      obtain ⟨h1', h2', h3', h4'⟩ := hb z' hz'
      obtain ⟨e1, e2⟩ := Prod.mk.inj hzz
      have a1 := Nat.floor_le h1
      have a2 := Nat.lt_floor_add_one (2 * (X z - X p + w))
      have a3 := Nat.floor_le h1'
      have a4 := Nat.lt_floor_add_one (2 * (X z' - X p + w))
      have b1 := Nat.floor_le h3
      have b2 := Nat.lt_floor_add_one (2 * (Y z - Y p + w))
      have b3 := Nat.floor_le h3'
      have b4 := Nat.lt_floor_add_one (2 * (Y z' - Y p + w))
      rw [e1] at a1 a2
      rw [e2] at b1 b2
      by_contra hne
      have hge := one_le_dist hsep (hB hz) (hB hz') hne
      have hsq := hXY z z'
      have c1 : |X z - X z'| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have c2 : |Y z - Y z'| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have c3 : (X z - X z') ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
      have c4 : (Y z - Y z') ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c2 2
      nlinarith)
  rw [Finset.card_product, Finset.card_range] at hmap
  have hmap' : (B.card : ℝ) ≤ ((⌊4 * w⌋₊ : ℝ) + 1) * ((⌊4 * w⌋₊ : ℝ) + 1) := by
    exact_mod_cast hmap
  have hf := Nat.floor_le (show 0 ≤ 4 * w by linarith)
  have hf0 : (0 : ℝ) ≤ (⌊4 * w⌋₊ : ℝ) := Nat.cast_nonneg _
  have : ((⌊4 * w⌋₊ : ℝ) + 1) * ((⌊4 * w⌋₊ : ℝ) + 1) ≤ (5 * w) * (5 * w) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- Points of a narrow column are seen from a far point under almost equal distances. -/
lemma column_spread (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {w : ℝ} (hw : 1 ≤ w) (hY : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w)
    {B : Finset E} (hB : B ⊆ A) {L θ : ℝ} (hL4 : 4 ≤ L) (hθL : θ * L = w ^ 2) (hθ0 : 0 ≤ θ) {p₀ : E} :
    ∀ z ∈ B.filter (fun z => ¬ |X z - X p₀| ≤ L / 8),
    ∀ p ∈ B.filter (fun q => |X q - X p₀| ≤ 1 / 8), ∀ q ∈ B.filter (fun q => |X q - X p₀| ≤ 1 / 8),
      |dist z p - dist z q| ≤ 1 / 4 + 8 * θ := by
  intro z hz p hp q hq
  obtain ⟨hzB, hzf⟩ := Finset.mem_filter.mp hz
  obtain ⟨hpB, hpx⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqB, hqx⟩ := Finset.mem_filter.mp hq
  have hzf' := not_le.mp hzf
  have far : ∀ s, |X s - X p₀| ≤ 1 / 8 → L / 16 ≤ |X z - X s| := by
    intro s hs
    have := abs_sub_abs_le_abs_sub (X z - X p₀) (X s - X p₀)
    rw [show X z - X p₀ - (X s - X p₀) = X z - X s by ring] at this
    linarith
  have s1 := abs_X_le hXY z p
  have s2 := abs_X_le hXY z q
  have f1 := far p hpx
  have f2 := far q hqx
  have y1 : (Y z - Y p) ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY z (hB hzB) p (hB hpB)) 2
  have y2 : (Y z - Y q) ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY z (hB hzB) q (hB hqB)) 2
  have hx : |X q - X p| ≤ 1 / 4 := by
    have h1 := abs_le.mp hpx
    have h2 := abs_le.mp hqx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : 0 < dist z p + dist z q := by linarith
  have k1 : |dist z p - dist z q| * (dist z p + dist z q) =
      |dist z p ^ 2 - dist z q ^ 2| := by
    rw [abs_mul_nn _ hs.le]
    congr 1; ring
  have k2 : |dist z p ^ 2 - dist z q ^ 2| ≤
      1 / 4 * (|X z - X p| + |X z - X q|) + w ^ 2 := by
    have e1 : dist z p ^ 2 - dist z q ^ 2 =
        (X q - X p) * ((X z - X p) + (X z - X q)) +
          ((Y z - Y p) ^ 2 - (Y z - Y q) ^ 2) := by
      rw [hXY, hXY]; ring
    rw [e1]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hx (abs_add_le _ _) (abs_nonneg _) (by norm_num)
    · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Y z - Y p)],
        by nlinarith [sq_nonneg (Y z - Y q)]⟩
  have k3 : w ^ 2 ≤ 8 * θ * (dist z p + dist z q) := by
    rw [← hθL]
    have : θ * L ≤ θ * (8 * (dist z p + dist z q)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  refine le_of_mul_le_mul_right ?_ hs
  rw [k1]
  linarith

/-- If every narrow column has few points, then the box has few points. -/
lemma columns_card {B : Finset E} (hne : B.Nonempty) {L θ : ℝ} (hL4 : 4 ≤ L) (hθ0 : 0 ≤ θ)
    (hBX : ∀ p ∈ B, ∀ q ∈ B, |X p - X q| ≤ L)
    (hcol : ∀ p₀ ∈ B, ((B.filter (fun q => |X q - X p₀| ≤ 1 / 8)).card : ℝ) < 224 * θ) :
    (B.card : ℝ) ≤ 224 * θ * (33 / 4 * L) := by
  classical
  obtain ⟨p₁, hp₁, hmin⟩ := Finset.exists_min_image B X hne
  have hb : ∀ z ∈ B, 0 ≤ 8 * (X z - X p₁) ∧ 8 * (X z - X p₁) ≤ 8 * L := by
    intro z hz
    have h1 := (abs_le.mp (hBX z hz p₁ hp₁)).2
    exact ⟨by linarith [hmin z hz], by linarith⟩
  have h := Finset.card_le_mul_card_image_of_maps_to (s := B)
    (t := Finset.range (⌊8 * L⌋₊ + 1)) (f := fun z => ⌊8 * (X z - X p₁)⌋₊)
    (fun z hz => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_le_floor (hb z hz).2))) ⌊224 * θ⌋₊ (by
      intro i _
      rcases (B.filter (fun z => ⌊8 * (X z - X p₁)⌋₊ = i)).eq_empty_or_nonempty
        with h0 | ⟨p, hp⟩
      · rw [h0]; simp
      obtain ⟨hpB, hpi⟩ := Finset.mem_filter.mp hp
      refine Nat.le_floor (le_trans ?_ (hcol p hpB).le)
      have : B.filter (fun z => ⌊8 * (X z - X p₁)⌋₊ = i) ⊆
          B.filter (fun q => |X q - X p| ≤ 1 / 8) := by
        intro q hq
        obtain ⟨hqB, hqi⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hqB, ?_⟩
        have a1 := Nat.floor_le (hb p hpB).1
        have a2 := Nat.lt_floor_add_one (8 * (X p - X p₁))
        have a3 := Nat.floor_le (hb q hqB).1
        have a4 := Nat.lt_floor_add_one (8 * (X q - X p₁))
        rw [hpi] at a1 a2
        rw [hqi] at a3 a4
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact_mod_cast Finset.card_le_card this)
  rw [Finset.card_range] at h
  have h' : (B.card : ℝ) ≤ (⌊224 * θ⌋₊ : ℝ) * ((⌊8 * L⌋₊ : ℝ) + 1) := by exact_mod_cast h
  have g1 := Nat.floor_le (show 0 ≤ 224 * θ by linarith)
  have g2 := Nat.floor_le (show 0 ≤ 8 * L by linarith)
  have g3 : (⌊224 * θ⌋₊ : ℝ) * ((⌊8 * L⌋₊ : ℝ) + 1) ≤ 224 * θ * (33 / 4 * L) :=
    mul_le_mul g1 (by linarith) (by positivity) (by linarith)
  exact h'.trans g3

/-- A box of length `4 ^ k * w` and width `w` contains at most a constant times `w ^ 2` points,
as long as the length is at most `16 * w ^ 2`. -/
lemma box_card (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {w : ℝ} (hw : 1 ≤ w) (hY : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w) (k : ℕ) :
    (4 : ℝ) ^ k ≤ 16 * w → ∀ B ⊆ A, (∀ p ∈ B, ∀ q ∈ B, |X p - X q| ≤ 4 ^ k * w) →
      (B.card : ℝ) ≤ 3100 * w ^ 2 - 1200 * (w / 4 ^ k) ^ 2 := by
  classical
  have hw2 : w ≤ w ^ 2 := by nlinarith
  induction k with
  | zero =>
    intro _ B hB hBX
    simp only [pow_zero, one_mul, div_one] at hBX ⊢
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty, Nat.cast_zero]; nlinarith
    have h := box_base hXY hsep hw hY hB hBX hne
    nlinarith
  | succ k ih =>
    intro hk B hB hBX
    have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have hpow : (4 : ℝ) ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 ^ (k + 1) * w := ⟨_, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = w / 4 ^ (k + 1) := ⟨_, rfl⟩
    have hL4 : 4 ≤ L := by rw [hL, hpow]; nlinarith
    have hθL : θ * L = w ^ 2 := by rw [hθ, hL]; field_simp
    have hθ16 : 1 / 16 ≤ θ := by
      rw [hθ, le_div_iff₀ (by positivity)]; linarith
    have hθk : w / 4 ^ k = 4 * θ := by rw [hθ, hpow]; field_simp
    have hθw : θ ≤ w := by
      rw [hθ]; exact div_le_self (by linarith) (by rw [hpow]; linarith)
    have hθw2 : θ ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by linarith) hθw 2
    rw [← hθ]
    rw [← hL] at hBX
    by_cases hcol : ∃ p₀ ∈ B, 224 * θ ≤ ((B.filter (fun q => |X q - X p₀| ≤ 1 / 8)).card : ℝ)
    · obtain ⟨p₀, hp₀, hbig⟩ := hcol
      set C := B.filter (fun q => |X q - X p₀| ≤ 1 / 8)
      have hsum := Finset.card_filter_add_card_filter_not (s := B)
        (fun z => |X z - X p₀| ≤ L / 8)
      set N := B.filter (fun z => |X z - X p₀| ≤ L / 8)
      set Z := B.filter (fun z => ¬ |X z - X p₀| ≤ L / 8)
      have hsum' : (N.card : ℝ) + Z.card = B.card := by exact_mod_cast hsum
      have hN := ih (by rw [hpow] at hk; linarith) N ((Finset.filter_subset _ B).trans hB) (by
        intro p hp q hq
        have h1 := abs_le.mp (Finset.mem_filter.mp hp).2
        have h2 := abs_le.mp (Finset.mem_filter.mp hq).2
        have h3 : (4 : ℝ) ^ k * w = L / 4 := by rw [hL, hpow]; ring
        rw [h3]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      have hZ := few_viewers (Z := Z) (C := C) (σ := 1 / 4 + 8 * θ) (V := 28 * θ) hXY hsep
        ((Finset.filter_subset _ B).trans hB) ((Finset.filter_subset _ B).trans hB)
        ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, by simp⟩⟩ (by
          exact column_spread hXY hsep hw hY hB hL4 hθL (by linarith))
        (by linarith) (by linarith) (by linarith)
      rw [hθk] at hN
      nlinarith
    · push Not at hcol
      rcases B.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.card_empty, Nat.cast_zero]; nlinarith
      have g3 := columns_card hne hL4 (by linarith) hBX hcol
      have g4 : 224 * θ * (33 / 4 * L) = 1848 * w ^ 2 := by rw [← hθL]; ring
      nlinarith

/-- Two points that are close along the slab force almost all points onto their bisector. -/
lemma close_pair_false (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n M : ℕ} (hcard : A.card = n) {D w : ℝ} (hw : 1 ≤ w)
    (hY : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w)
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) (hDn : D < (n : ℝ) - 1)
    (hM : M = ⌊3100 * w ^ 2⌋₊)
    (hn : 9 * M + 10 ≤ n)
    {p q : E} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) (hX : |X p - X q| ≤ 1 / 4) : False := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := A)
    (fun z => w ^ 2 + 1 ≤ |X z - X p|)
  set B := A.filter (fun z => w ^ 2 + 1 ≤ |X z - X p|) with hB
  set C := A.filter (fun z => ¬ w ^ 2 + 1 ≤ |X z - X p|) with hC
  have hsum' : B.card + C.card = n := by rw [← hcard]; exact hsum
  -- packing bound for the points near p
  have hCcard : C.card ≤ M := by
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 4 * w by linarith)
      (show (1 : ℝ) < 4 by norm_num)
    have h16 : (4 : ℝ) ^ (k + 1) ≤ 16 * w := by rw [pow_succ]; linarith
    have h := box_card hXY hsep hw hY (k + 1) h16 C (Finset.filter_subset _ A) (by
      intro z hz z' hz'
      have h1 := abs_lt.mp (not_le.mp (Finset.mem_filter.mp hz).2)
      have h2 := abs_lt.mp (not_le.mp (Finset.mem_filter.mp hz').2)
      have h3 : 4 * w * w ≤ 4 ^ (k + 1) * w :=
        mul_le_mul_of_nonneg_right hk2.le (by linarith)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    rw [hM]
    exact Nat.le_floor (le_trans h (by linarith [sq_nonneg (w / 4 ^ (k + 1))]))
  -- far points are equidistant from p and q
  have heq : ∀ z ∈ B, dist z p = dist z q := by
    intro z hz
    obtain ⟨hzA, hzR⟩ := Finset.mem_filter.mp hz
    by_contra hne
    have h1 := hsep z p z q hzA hp hzA hq hne
    have s1 := abs_X_le hXY z p
    have s2 := abs_X_le hXY z q
    have s3 : |X z - X p| - 1 / 4 ≤ |X z - X q| := by
      have := abs_sub_abs_le_abs_sub (X z - X p) (X z - X q)
      rw [show X z - X p - (X z - X q) = -(X p - X q) by ring, abs_neg] at this
      linarith
    have y1 : (Y z - Y p) ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY z hzA p hp) 2
    have y2 : (Y z - Y q) ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY z hzA q hq) 2
    have k1 : |dist z p - dist z q| * (dist z p + dist z q) =
        |dist z p ^ 2 - dist z q ^ 2| := by
      have hs : 0 ≤ dist z p + dist z q := by positivity
      rw [abs_mul_nn _ hs]
      congr 1; ring
    have k2 : |dist z p ^ 2 - dist z q ^ 2| ≤
        1 / 4 * (|X z - X p| + |X z - X q|) + w ^ 2 := by
      have e1 : dist z p ^ 2 - dist z q ^ 2 =
          (X q - X p) * ((X z - X p) + (X z - X q)) + ((Y z - Y p) ^ 2 - (Y z - Y q) ^ 2) := by
        rw [hXY, hXY]; ring
      rw [e1]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_sub_comm (X q)]
        exact mul_le_mul hX (abs_add_le _ _) (abs_nonneg _) (by norm_num)
      · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Y z - Y p)], by nlinarith [sq_nonneg (Y z - Y q)]⟩
    have k3 : dist z p + dist z q ≤ |dist z p - dist z q| * (dist z p + dist z q) := by
      have hs : 0 ≤ dist z p + dist z q := by positivity
      nlinarith
    nlinarith
  -- rotate so that the bisector is horizontal
  have hh : 0 < dist p q := dist_pos.mpr hpq
  obtain ⟨h, hhdef⟩ : ∃ h, h = dist p q := ⟨_, rfl⟩
  rw [← hhdef] at hh
  have hhsq : h ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2 := by rw [hhdef, hXY]
  obtain ⟨a, ha⟩ : ∃ a, a = (Y q - Y p) / h := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (X q - X p) / h := ⟨_, rfl⟩
  have hah : a * h = Y q - Y p := by rw [ha]; exact div_mul_cancel₀ _ hh.ne'
  have hbh : b * h = X q - X p := by rw [hb]; exact div_mul_cancel₀ _ hh.ne'
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have : (a ^ 2 + b ^ 2) * h ^ 2 = 1 * h ^ 2 := by
      have : (a ^ 2 + b ^ 2) * h ^ 2 = (a * h) ^ 2 + (b * h) ^ 2 := by ring
      rw [this, hah, hbh, hhsq]; ring
    exact mul_right_cancel₀ (by positivity) this
  have hXY' : ∀ z z' : E, dist z z' ^ 2 =
      ((a * X z - b * Y z) - (a * X z' - b * Y z')) ^ 2 +
      ((b * X z + a * Y z) - (b * X z' + a * Y z')) ^ 2 := by
    intro z z'
    rw [hXY]
    linear_combination (-((X z - X z') ^ 2 + (Y z - Y z') ^ 2)) * hab
  have hBc : ∀ z ∈ B, b * X z + a * Y z = b * ((X p + X q) / 2) + a * ((Y p + Y q) / 2) := by
    intro z hz
    have h1 : dist z p ^ 2 = dist z q ^ 2 := by rw [heq z hz]
    rw [hXY, hXY] at h1
    apply mul_right_cancel₀ hh.ne'
    linear_combination (X z - (X p + X q) / 2) * hbh + (Y z - (Y p + Y q) / 2) * hah + h1 / 2
  have hpl := line_rich (X := fun z => a * X z - b * Y z) (Y := fun z => b * X z + a * Y z)
    hXY' hsep hD hDn (Finset.filter_subset _ A) hBc (show n ≤ B.card + M by omega) (by omega) hp
  have h1 : h ^ 2 = 0 := by
    have h2 : (b * X p + a * Y p - (b * ((X p + X q) / 2) + a * ((Y p + Y q) / 2))) * h = 0 := by
      rw [hpl, sub_self, zero_mul]
    linear_combination hhsq + (-2) * h2 + (X p - X q) * hbh + (Y p - Y q) * hah
  have : 0 < h ^ 2 := by positivity
  linarith

/-- Distances from an endpoint to the points beyond `z` are pairwise different. -/
lemma vantage (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {D w : ℝ} (hw : 1 ≤ w)
    (hY : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w)
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hgap : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 / 4 < |X p - X q|)
    {u z : E} (hu : u ∈ A) (hz : z ∈ A) (hlow : ∀ p ∈ A, -1 ≤ X p - X u)
    (hT : 2 * w ^ 2 + 3 ≤ dist u z) :
    ((A.filter (fun p => dist u z < dist u p)).card : ℝ) ≤ D - dist u z := by
  classical
  set R := A.filter (fun p => dist u z < dist u p) with hR
  have hY2 : ∀ p ∈ A, (Y u - Y p) ^ 2 ≤ w ^ 2 := fun p hp => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY u hu p hp) 2
  have hfar : ∀ p ∈ R, 2 * w ^ 2 + 2 ≤ X p - X u := by
    intro p hp
    obtain ⟨hpA, hpz⟩ := Finset.mem_filter.mp hp
    by_contra hcon
    push Not at hcon
    have h1 : (X p - X u) ^ 2 < (2 * w ^ 2 + 2) ^ 2 :=
      sq_lt_sq' (by nlinarith [hlow p hpA]) hcon
    have h2 := hXY u p
    have h3 : (2 * w ^ 2 + 3) ^ 2 ≤ dist u p ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [hY2 p hpA]
  have hinj : Set.InjOn (fun p => dist u p) (R : Set E) := by
    intro p hp q hq hpq
    have hpq' : dist u p = dist u q := hpq
    by_contra hne
    have hp' := hfar p hp
    have hq' := hfar q hq
    have hpA := (Finset.mem_filter.mp hp).1
    have hqA := (Finset.mem_filter.mp hq).1
    have hg := hgap p hpA q hqA hne
    have h1 : dist u p ^ 2 = dist u q ^ 2 := by rw [hpq']
    rw [hXY, hXY] at h1
    have h2 : (X p - X q) * ((X p - X u) + (X q - X u)) = (Y u - Y q) ^ 2 - (Y u - Y p) ^ 2 := by
      linear_combination h1
    have h3 : |X p - X q| * ((X p - X u) + (X q - X u)) ≤ w ^ 2 := by
      have hs : 0 ≤ (X p - X u) + (X q - X u) := by nlinarith
      rw [abs_mul_nn _ hs, h2]
      exact abs_le.mpr ⟨by nlinarith [hY2 p hpA, sq_nonneg (Y u - Y q)],
        by nlinarith [hY2 q hqA, sq_nonneg (Y u - Y p)]⟩
    nlinarith
  have hnot : dist u z ∉ R.image (fun p => dist u p) := by
    intro h
    obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp h
    have := (Finset.mem_filter.mp hp).2
    linarith
  have hmem : ∀ s ∈ insert (dist u z) (R.image (fun p => dist u p)),
      ∃ p ∈ A, s = dist u p ∧ dist u z ≤ s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨z, hz, rfl, le_refl _⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨p, (Finset.mem_filter.mp hp).1, rfl, (Finset.mem_filter.mp hp).2.le⟩
  have h := gap_le_of_mem (c := 1) (lo := dist u z) (hi := D)
    (Finset.insert_nonempty (dist u z) (R.image (fun p => dist u p)))
    (by
      intro s hs t ht hst
      obtain ⟨p, hp, rfl, _⟩ := hmem s hs
      obtain ⟨q, hq, rfl, _⟩ := hmem t ht
      exact hsep u p u q hu hp hu hq hst)
    (fun s hs => by obtain ⟨p, _, _, h⟩ := hmem s hs; exact h)
    (fun s hs => by obtain ⟨p, hp, rfl, _⟩ := hmem s hs; exact hD u hu p hp)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj] at h
  push_cast at h
  linarith

/-- If no two points are close along the slab, two endpoint counts give the exact bound. -/
lemma spread_false (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n : ℕ} (hcard : A.card = n) {D w : ℝ} (hw : 1 ≤ w)
    (hY : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w)
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) (hDn : D < (n : ℝ) - 1)
    (hgap : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 / 4 < |X p - X q|)
    (hn : 16 * w ^ 2 + 40 ≤ (n : ℝ))
    {u v : E} (hu : u ∈ A) (hv : v ∈ A) (huv : dist u v = D) (hle : X u ≤ X v) : False := by
  classical
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hinj : Set.InjOn X (A : Set E) := by
    intro a ha b hb hab
    by_contra hne
    have h := hgap a ha b hb hne
    have hab' : X a = X b := hab
    rw [hab', sub_self, abs_zero] at h
    linarith
  have hcount : ∀ (C : Finset E) (lo hi : ℝ), C ⊆ A → (∀ p ∈ C, lo ≤ X p ∧ X p ≤ hi) →
      lo ≤ hi → (C.card : ℝ) ≤ 4 * (hi - lo) + 1 := by
    intro C lo hi hCA hC hlh
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp; linarith
    have h := gap_le_of_mem (c := 1 / 4) (lo := lo) (hi := hi) (hne.image X)
      (by
        intro s hs t ht hst
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
        exact (hgap p (hCA hp) q (hCA hq) (fun h => hst (by rw [h]))).le)
      (by
        intro s hs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        exact (hC p hp).1)
      (by
        intro s hs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        exact (hC p hp).2)
    rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hCA))] at h
    linarith
  have hXD : ∀ p ∈ A, ∀ q ∈ A, |X p - X q| ≤ D := fun p hp q hq =>
    le_trans (abs_X_le hXY p q) (hD p hp q hq)
  have hD0 : 0 ≤ D := huv ▸ dist_nonneg
  have hAc := hcount A (X u - D) (X u + D) (Finset.Subset.refl A)
    (fun p hp => by
      have := abs_le.mp (hXD p hp u hu)
      exact ⟨by linarith, by linarith⟩) (by linarith)
  rw [hcard] at hAc
  have hDw : w ^ 2 + 1 ≤ 2 * D := by linarith
  have hY2 : ∀ p ∈ A, ∀ q ∈ A, (Y p - Y q) ^ 2 ≤ w ^ 2 := fun p hp q hq => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY p hp q hq) 2
  have hlen : D - 1 ≤ X v - X u := by
    have h1 := hXY u v
    rw [huv] at h1
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith [hY2 u hu v hv]
  have hlowu : ∀ p ∈ A, X u - 1 ≤ X p := fun p hp => by
    linarith [(abs_le.mp (hXD v hv p hp)).2]
  have hhighv : ∀ p ∈ A, X p ≤ X v + 1 := fun p hp => by
    linarith [(abs_le.mp (hXD p hp u hu)).2]
  -- a point far from both ends
  obtain ⟨z, hz, hz1, hz2⟩ : ∃ z ∈ A, 2 * w ^ 2 + 3 ≤ X z - X u ∧ 2 * w ^ 2 + 3 ≤ X v - X z := by
    by_contra hcon
    push Not at hcon
    have h1 := hcount (A.filter (fun z => X z - X u < 2 * w ^ 2 + 3)) (X u - 1)
      (X u + (2 * w ^ 2 + 3)) (Finset.filter_subset _ A)
      (fun p hp => ⟨hlowu p (Finset.mem_filter.mp hp).1, by
        linarith [(Finset.mem_filter.mp hp).2]⟩) (by linarith)
    have h2 := hcount (A.filter (fun z => ¬ X z - X u < 2 * w ^ 2 + 3))
      (X v - (2 * w ^ 2 + 3)) (X v + 1) (Finset.filter_subset _ A)
      (fun p hp => ⟨by
        have := hcon p (Finset.mem_filter.mp hp).1 (not_lt.mp (Finset.mem_filter.mp hp).2)
        linarith, hhighv p (Finset.mem_filter.mp hp).1⟩) (by linarith)
    have h3 := Finset.card_filter_add_card_filter_not (s := A)
      (fun z => X z - X u < 2 * w ^ 2 + 3)
    rw [hcard] at h3
    have h4 : ((A.filter (fun z => X z - X u < 2 * w ^ 2 + 3)).card : ℝ) +
      (A.filter (fun z => ¬ X z - X u < 2 * w ^ 2 + 3)).card = n := by exact_mod_cast h3
    linarith
  have hdu : 2 * w ^ 2 + 3 ≤ dist u z := by
    have := abs_X_le hXY u z
    linarith [neg_le_abs (X u - X z)]
  have hdv : 2 * w ^ 2 + 3 ≤ dist v z := by
    have := abs_X_le hXY v z
    linarith [le_abs_self (X v - X z)]
  have h1 := vantage hXY hsep hw hY hD hgap hu hz (fun p hp => by linarith [hlowu p hp]) hdu
  have h2 := vantage (X := fun p => -X p) (Y := Y) (by intro p q; rw [hXY]; ring) hsep hw hY hD
    (fun p hp q hq hpq => by
      have := hgap p hp q hq hpq
      rw [show -X p - -X q = -(X p - X q) by ring, abs_neg]; exact this)
    hv hz (fun p hp => by linarith [hhighv p hp]) hdv
  have hcover : A ⊆ insert z (A.filter (fun p => dist u z < dist u p) ∪
      A.filter (fun p => dist v z < dist v p)) := by
    intro p hp
    by_cases hpz : p = z
    · exact Finset.mem_insert.mpr (Or.inl hpz)
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
    by_contra hcon
    rw [not_or] at hcon
    have c1 : dist u p ≤ dist u z := by
      by_contra h
      exact hcon.1 (Finset.mem_filter.mpr ⟨hp, not_le.mp h⟩)
    have c2 : dist v p ≤ dist v z := by
      by_contra h
      exact hcon.2 (Finset.mem_filter.mpr ⟨hp, not_le.mp h⟩)
    have s1 : dist u p ^ 2 ≤ dist u z ^ 2 := pow_le_pow_left₀ dist_nonneg c1 2
    have s2 : dist v p ^ 2 ≤ dist v z ^ 2 := pow_le_pow_left₀ dist_nonneg c2 2
    rw [hXY, hXY] at s1 s2
    have hg := hgap p hp z hz hpz
    rcases lt_abs.mp hg with h | h
    · have k1 : (X z - X u) * (1 / 4) ≤ (X z - X u) * (X p - X z) :=
        mul_le_mul_of_nonneg_left h.le (by linarith)
      have k2 : 2 * ((X z - X u) * (X p - X z)) + (X p - X z) ^ 2 ≤ w ^ 2 := by
        linarith only [s1, hY2 u hu z hz, sq_nonneg (Y u - Y p)]
      linarith only [k1, k2, hz1, sq_nonneg (X p - X z)]
    · have k1 : (X v - X z) * (1 / 4) ≤ (X v - X z) * (-(X p - X z)) :=
        mul_le_mul_of_nonneg_left h.le (by linarith)
      have k2 : 2 * ((X v - X z) * (-(X p - X z))) + (X p - X z) ^ 2 ≤ w ^ 2 := by
        linarith only [s2, hY2 v hv z hz, sq_nonneg (Y v - Y p)]
      linarith only [k1, k2, hz2, sq_nonneg (X p - X z)]
  have h3 := Finset.card_le_card hcover
  have h4 := le_trans h3 (le_trans (Finset.card_insert_le _ _)
    (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
  rw [hcard] at h4
  have h5 : (n : ℝ) ≤ (A.filter (fun p => dist u z < dist u p)).card +
      (A.filter (fun p => dist v z < dist v p)).card + 1 := by exact_mod_cast h4
  have h6 := dist_triangle u z v
  rw [huv, dist_comm z v] at h6
  linarith

lemma slab_false (hXY : ∀ p q, dist p q ^ 2 = (X p - X q) ^ 2 + (Y p - Y q) ^ 2)
    (hsep : Sep A) {n M : ℕ} (hcard : A.card = n) {D w : ℝ} (hw : 1 ≤ w)
    (hY : ∀ p ∈ A, ∀ q ∈ A, |Y p - Y q| ≤ w)
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) (hDn : D < (n : ℝ) - 1)
    (hM : M = ⌊3100 * w ^ 2⌋₊)
    (hn : 9 * M + 10 ≤ n) (hn' : 16 * w ^ 2 + 40 ≤ (n : ℝ))
    {u v : E} (hu : u ∈ A) (hv : v ∈ A) (huv : dist u v = D) : False := by
  have hgap : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 / 4 < |X p - X q| := by
    intro p hp q hq hpq
    by_contra h
    exact close_pair_false hXY hsep hcard hw hY hD hDn hM hn hp hq hpq (not_lt.mp h)
  rcases le_total (X u) (X v) with h | h
  · exact spread_false hXY hsep hcard hw hY hD hDn hgap hn' hu hv huv h
  · exact spread_false hXY hsep hcard hw hY hD hDn hgap hn' hv hu (by rw [dist_comm, huv]) h

end Plane

open scoped EuclideanGeometry

lemma dist_sq_coords (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Rotated coordinates: `a * p 0 + b * p 1` is the coordinate in direction (a, b). -/
lemma dist_sq_rot {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (p q : ℝ²) :
    dist p q ^ 2 = ((b * p 0 - a * p 1) - (b * q 0 - a * q 1)) ^ 2 +
      ((a * p 0 + b * p 1) - (a * q 0 + b * q 1)) ^ 2 := by
  rw [dist_sq_coords]
  linear_combination (-((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * hab

lemma dist_le_diam (A : Finset ℝ²) : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ Metric.diam (A : Set ℝ²) :=
  fun _ hp _ hq => Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

open scoped EuclideanGeometry
open OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

private theorem slab_case : ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ Real.sqrt n / 200) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²) := by
  filter_upwards [Filter.eventually_ge_atTop 40000] with n hn40 A hcard hsep hs
  have hnR : (40000 : ℝ) ≤ n := by exact_mod_cast hn40
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt n / 200 := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by
    rw [hw, le_div_iff₀ (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hwsq : w ^ 2 = n / 40000 := by
    rw [hw, div_pow, Real.sq_sqrt (by linarith)]; norm_num
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊3100 * w ^ 2⌋₊ := ⟨_, rfl⟩
  have hn : 9 * M + 10 ≤ n := by
    have h := Nat.floor_le (show 0 ≤ 3100 * w ^ 2 by positivity)
    rw [← hM, hwsq] at h
    have : 9 * (M : ℝ) + 10 ≤ n := by linarith
    exact_mod_cast this
  have hn' : 16 * w ^ 2 + 40 ≤ (n : ℝ) := by rw [hwsq]; linarith
  rw [← hw] at hs
  obtain ⟨a, b, hab, hs⟩ := hs
  by_contra hlt
  push Not at hlt
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun x => dist x.1 x.2)
    (hne.product hne)
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hdiam : dist u v = Metric.diam (A : Set ℝ²) :=
    le_antisymm (dist_le_diam A u hu v hv)
      (Metric.diam_le_of_forall_dist_le dist_nonneg
        (fun p hp q hq => hmax (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)))
  exact slab_false (dist_sq_rot hab) hsep hcard hw1
    (fun p hp q hq => by
      have h := hs p hp q hq
      rw [show a * p 0 + b * p 1 - (a * q 0 + b * q 1) =
        a * (p 0 - q 0) + b * (p 1 - q 1) by ring]
      exact h)
    (dist_le_diam A) hlt hM hn hn' hu hv hdiam

private theorem line_case : ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∃ B ⊆ A, 21 * n ≤ 25 * B.card ∧ Collinear ℝ (B : Set ℝ²)) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²) := by
  filter_upwards [Filter.eventually_ge_atTop 1000] with n hn0 A hcard hsep hs
  obtain ⟨B, hBA, hBcard10, hcol⟩ := hs
  have hBcard : n ≤ B.card + 4 * n / 25 := by omega
  have hn : 6 * (4 * n / 25) + 10 ≤ n := by omega
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr hp)).mp hcol
  obtain ⟨r, hr⟩ := hv q (Finset.mem_coe.mpr hq)
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hpq
    rw [hr]; simp
  have hnorm : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hcon
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    apply hv0
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := ⟨_, rfl⟩
  have hpos : 0 < h := hh ▸ Real.sqrt_pos.mpr hnorm
  have hsq : h ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [hh, Real.sq_sqrt hnorm.le]
  have hab : (-(v 1) / h) ^ 2 + (v 0 / h) ^ 2 = 1 := by
    field_simp
    linarith
  refine line_rich_false (dist_sq_rot hab) hsep hcard (dist_le_diam A) hlt (c :=
    -(v 1) / h * p 0 + v 0 / h * p 1) hBA ?_ hBcard hn
  intro z hz
  obtain ⟨s, hs⟩ := hv z (Finset.mem_coe.mpr hz)
  have h0 : z 0 = s * v 0 + p 0 := by rw [hs]; simp
  have h1 : z 1 = s * v 1 + p 1 := by rw [hs]; simp
  rw [h0, h1]
  ring

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  filter_upwards [slab_case, line_case] with n h1 h2 A hcard hsep hs
  exact hs.elim (h1 A hcard hsep) (h2 A hcard hsep)
