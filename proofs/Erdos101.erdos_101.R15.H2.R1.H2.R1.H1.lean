import OMAReductions.R_Erdos101_erdos_101_R15_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R15.H2.R1.H2.R1.H1: the projective two-center chart.
-- The chart p maps to (s/t, (s - d)/t), where (s, t) are coordinates along and across the
-- line uv; lines through u become vertical, lines through v horizontal.

open EuclideanGeometry
open scoped Classical

namespace E101Chart

noncomputable section

def dd (u v : ℝ²) : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
def sc (u v p : ℝ²) : ℝ := (p 0 - u 0) * (v 0 - u 0) + (p 1 - u 1) * (v 1 - u 1)
def tc (u v p : ℝ²) : ℝ := (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0)
def chart (u v p : ℝ²) : ℝ × ℝ := (sc u v p / tc u v p, (sc u v p - dd u v) / tc u v p)

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma dd_pos {u v : ℝ²} (h : u ≠ v) : 0 < dd u v := by
  unfold dd
  by_contra hc
  apply h
  have h0 : v 0 - u 0 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have h1 : v 1 - u 1 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  exact ext2 (by linarith) (by linarith)

lemma sc_u (u v : ℝ²) : sc u v u = 0 := by simp [sc]
lemma tc_u (u v : ℝ²) : tc u v u = 0 := by simp [tc]
lemma sc_v (u v : ℝ²) : sc u v v = dd u v := by simp [sc, dd]; ring
lemma tc_v (u v : ℝ²) : tc u v v = 0 := by simp [tc]; ring

lemma eq_of_sc_tc {u v p q : ℝ²} (huv : u ≠ v) (h1 : sc u v p = sc u v q)
    (h2 : tc u v p = tc u v q) : p = q := by
  have hD := (dd_pos huv).ne'
  unfold sc at h1; unfold tc at h2; unfold dd at hD
  apply ext2
  · have : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (p 0 - q 0) = 0 := by
      linear_combination (v 0 - u 0) * h1 - (v 1 - u 1) * h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD
    · linarith
  · have : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (p 1 - q 1) = 0 := by
      linear_combination (v 1 - u 1) * h1 + (v 0 - u 0) * h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD
    · linarith

lemma chart_inj {u v p q : ℝ²} (huv : u ≠ v) (hp : tc u v p ≠ 0) (hq : tc u v q ≠ 0)
    (h : chart u v p = chart u v q) : p = q := by
  have hD := (dd_pos huv).ne'
  simp only [chart, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [div_eq_div_iff hp hq] at h1 h2
  have ht : dd u v * tc u v q = dd u v * tc u v p := by linear_combination h1 - h2
  have ht' : tc u v p = tc u v q := (mul_left_cancel₀ hD ht).symm
  rw [ht'] at h1
  have hs : sc u v p = sc u v q := mul_right_cancel₀ hq h1
  exact eq_of_sc_tc huv hs ht'

/-- Points satisfying one nontrivial linear equation, as a finite subset of a five-free set,
number at most four. -/
lemma card_le_four_xy {S A : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (hA : A ⊆ S)
    {α β c : ℝ} (hab : α ≠ 0 ∨ β ≠ 0) (h : ∀ p ∈ A, α * p 0 + β * p 1 = c) : A.card ≤ 4 := by
  by_contra hc
  push Not at hc
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
  apply hS (B : Set ℝ²) (by intro x hx; exact hA (hBA hx)) B.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hB)
  have hne : B.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨p, hp⟩ := hne
  rw [collinear_iff_of_mem (p₀ := p) (by exact_mod_cast hp)]
  refine ⟨!₂[β, -α], fun r hr => ?_⟩
  have hr' := h r (hBA hr)
  have hp' := h p (hBA hp)
  have hn : α ^ 2 + β ^ 2 ≠ 0 := by rcases hab with h | h <;> positivity
  refine ⟨(β * (r 0 - p 0) - α * (r 1 - p 1)) / (α ^ 2 + β ^ 2), ?_⟩
  apply ext2
  · simp
    field_simp
    first
    | linear_combination α * (hr' - hp')
    | linear_combination (-α) * (hr' - hp')
  · simp
    field_simp
    first
    | linear_combination β * (hr' - hp')
    | linear_combination (-β) * (hr' - hp')

lemma line_iff_xy {α β c : ℝ} (hab : α ≠ 0 ∨ β ≠ 0) {p q r : ℝ²} (hpq : p ≠ q)
    (hp : α * p 0 + β * p 1 = c) (hq : α * q 0 + β * q 1 = c) :
    r ∈ line[ℝ, p, q] ↔ α * r 0 + β * r 1 = c := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply]
    linear_combination (1 - t) * hp + t * hq
  · intro hr
    have he : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
      intro h0
      apply hpq
      have h0' : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
      have h1' : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
      exact ext2 (by linarith) (by linarith)
    have hdet : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
      rcases hab with h | h
      · have : α * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
          linear_combination (r 1 - p 1) * (hq - hp) - (q 1 - p 1) * (hr - hp)
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' h
        · exact h'
      · have : β * ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) = 0 := by
          linear_combination (q 0 - p 0) * (hr - hp) - (r 0 - p 0) * (hq - hp)
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' h
        · exact h'
    refine ⟨((r 0 - p 0) * (q 0 - p 0) + (r 1 - p 1) * (q 1 - p 1)) /
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2), ?_⟩
    apply ext2
    · simp [AffineMap.lineMap_apply]
      field_simp
      first
      | linear_combination (q 1 - p 1) * hdet
      | linear_combination (-(q 1 - p 1)) * hdet
    · simp [AffineMap.lineMap_apply]
      field_simp
      first
      | linear_combination (q 0 - p 0) * hdet
      | linear_combination (-(q 0 - p 0)) * hdet

/-- Conversion of an equation in chart coordinates to an equation in `x, y`. -/
lemma conv {u v : ℝ²} (huv : u ≠ v) {l m : ℝ} (hlm : l ≠ 0 ∨ m ≠ 0) :
    ((l * (v 0 - u 0) - m * (v 1 - u 1)) ≠ 0 ∨ (l * (v 1 - u 1) + m * (v 0 - u 0)) ≠ 0) := by
  have hD := (dd_pos huv).ne'
  unfold dd at hD
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hl : l * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) = 0 := by
    linear_combination (v 0 - u 0) * h1 + (v 1 - u 1) * h2
  have hm : m * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) = 0 := by
    linear_combination (-(v 1 - u 1)) * h1 + (v 0 - u 0) * h2
  rcases hlm with h | h
  · exact h ((mul_eq_zero.1 hl).resolve_right hD)
  · exact h ((mul_eq_zero.1 hm).resolve_right hD)

lemma lin_eq (u v p : ℝ²) (l m c : ℝ) :
    l * sc u v p + m * tc u v p = c ↔
      (l * (v 0 - u 0) - m * (v 1 - u 1)) * p 0 + (l * (v 1 - u 1) + m * (v 0 - u 0)) * p 1 =
        c + (l * (v 0 - u 0) - m * (v 1 - u 1)) * u 0 + (l * (v 1 - u 1) + m * (v 0 - u 0)) * u 1 := by
  unfold sc tc
  constructor <;> intro h <;> linear_combination h

lemma card_le_four {S A : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (hA : A ⊆ S)
    {u v : ℝ²} (huv : u ≠ v) {l m c : ℝ} (hlm : l ≠ 0 ∨ m ≠ 0)
    (h : ∀ p ∈ A, l * sc u v p + m * tc u v p = c) : A.card ≤ 4 :=
  card_le_four_xy hS hA (conv huv hlm) (fun p hp => (lin_eq u v p l m c).1 (h p hp))

lemma line_iff {u v : ℝ²} (huv : u ≠ v) {l m c : ℝ} (hlm : l ≠ 0 ∨ m ≠ 0) {p q r : ℝ²}
    (hpq : p ≠ q) (hp : l * sc u v p + m * tc u v p = c) (hq : l * sc u v q + m * tc u v q = c) :
    r ∈ line[ℝ, p, q] ↔ l * sc u v r + m * tc u v r = c := by
  rw [lin_eq u v r l m c]
  exact line_iff_xy (conv huv hlm) hpq ((lin_eq u v p l m c).1 hp) ((lin_eq u v q l m c).1 hq)

def slopeInt (A B : ℝ × ℝ) : ℝ × ℝ :=
  ((B.2 - A.2) / (B.1 - A.1), A.2 - (B.2 - A.2) / (B.1 - A.1) * A.1)

lemma line_eq_of_two {ℓ : AffineSubspace ℝ ℝ²} {p q z w : ℝ²} (hl : ℓ = line[ℝ, p, q])
    (hz : z ∈ ℓ) (hw : w ∈ ℓ) (hzw : z ≠ w) : line[ℝ, z, w] = ℓ := by
  subst hl
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hz hw hzw

lemma mem_lines4 {S : Finset ℝ²} {ℓ : AffineSubspace ℝ ℝ²}
    (h : ℓ ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ℓ = line[ℝ, p, q]) ∧ (S.filter (· ∈ ℓ)).card = 4 := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
  obtain ⟨⟨p, hp, q, hq, hpq, hl⟩, h4⟩ := h
  refine ⟨⟨p, q, hp, hq, hpq, hl.symm⟩, ?_⟩
  have : ((ℓ : Set ℝ²) ∩ (S : Set ℝ²)) = ↑(S.filter (· ∈ ℓ)) := by
    ext x; simp [and_comm]
  rw [this, Set.ncard_coe_finset] at h4
  exact h4

lemma filter_image_card_le {S : Finset ℝ²} (f : ℝ² → ℝ × ℝ) (q : ℝ × ℝ → Prop) :
    ((S.image f).filter q).card ≤ (S.filter (fun p => q (f p))).card := by
  calc ((S.image f).filter q).card ≤ ((S.filter (fun p => q (f p))).image f).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
        obtain ⟨⟨p, hp, rfl⟩, hq⟩ := hy
        exact ⟨p, ⟨hp, hq⟩, rfl⟩
    _ ≤ _ := Finset.card_image_le

lemma chart1_iff {u v p : ℝ²} (htc : tc u v p ≠ 0) (a : ℝ) :
    (chart u v p).1 = a ↔ 1 * sc u v p + (-a) * tc u v p = 0 := by
  simp only [chart]
  rw [div_eq_iff htc]
  constructor <;> intro h <;> linear_combination h

lemma chart2b_iff {u v p : ℝ²} (htc : tc u v p ≠ 0) (b : ℝ) :
    (chart u v p).2 = b ↔ 1 * sc u v p + (-b) * tc u v p = dd u v := by
  simp only [chart]
  rw [div_eq_iff htc]
  constructor <;> intro h <;> linear_combination h

lemma chart2_iff {u v p : ℝ²} (htc : tc u v p ≠ 0) (m k : ℝ) :
    (chart u v p).2 = m * (chart u v p).1 + k ↔
      (1 - m) * sc u v p + (-k) * tc u v p = dd u v := by
  simp only [chart]
  constructor
  · intro h
    have : sc u v p - dd u v = m * sc u v p + k * tc u v p := by
      calc sc u v p - dd u v = ((sc u v p - dd u v) / tc u v p) * tc u v p :=
            (div_mul_cancel₀ _ htc).symm
        _ = (m * (sc u v p / tc u v p) + k) * tc u v p := by rw [h]
        _ = m * sc u v p + k * tc u v p := by rw [add_mul, mul_assoc, div_mul_cancel₀ _ htc]
    linear_combination this
  · intro h
    rw [div_eq_iff htc, add_mul, mul_assoc, div_mul_cancel₀ _ htc]
    linear_combination h

lemma goodline {u v p q : ℝ²} (huv : u ≠ v) (hpq : p ≠ q) (htp : tc u v p ≠ 0)
    (htq : tc u v q ≠ 0) (hu : u ∉ line[ℝ, p, q]) (r : ℝ²) (htr : tc u v r ≠ 0) :
    ((chart u v r).2 = (slopeInt (chart u v p) (chart u v q)).1 * (chart u v r).1 +
        (slopeInt (chart u v p) (chart u v q)).2 ↔ r ∈ line[ℝ, p, q]) := by
  have hx : (chart u v p).1 ≠ (chart u v q).1 := by
    intro h
    apply hu
    simp only [chart] at h
    rw [div_eq_div_iff htp htq] at h
    exact (line_iff huv (l := tc u v p) (m := -sc u v p) (c := 0) (Or.inl htp) hpq (by ring)
      (by linear_combination (-1 : ℝ) * h)).2 (by simp [sc_u, tc_u])
  have hne : (chart u v q).1 - (chart u v p).1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hp2 : (chart u v p).2 = (slopeInt (chart u v p) (chart u v q)).1 * (chart u v p).1 +
      (slopeInt (chart u v p) (chart u v q)).2 := by
    simp only [slopeInt]; ring
  have hq2 : (chart u v q).2 = (slopeInt (chart u v p) (chart u v q)).1 * (chart u v q).1 +
      (slopeInt (chart u v p) (chart u v q)).2 := by
    simp only [slopeInt]
    have := div_mul_cancel₀ ((chart u v q).2 - (chart u v p).2) hne
    linear_combination (-1 : ℝ) * this
  have hpE := (chart2_iff htp _ _).1 hp2
  have hqE := (chart2_iff htq _ _).1 hq2
  have hlm : (1 - (slopeInt (chart u v p) (chart u v q)).1) ≠ 0 ∨
      (-(slopeInt (chart u v p) (chart u v q)).2) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hpE
    have := (dd_pos huv).ne'
    simp at hpE
    exact this hpE.symm
  rw [chart2_iff htr]
  exact (line_iff huv hlm hpq hpE hqE).symm

theorem chart_main :
  ∀ S T : Finset ℝ², ∀ u v : ℝ²,
    NonCollinearFor 5 (S : Set ℝ²) →
    u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
    (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x]) →
    ∃ P T' L : Finset (ℝ × ℝ),
      P.card ≤ S.card ∧
      S.card ≤ P.card + 4 ∧
      T' ⊆ P ∧
      T.card ≤ T'.card + 4 ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) := by
  intro S T u v hS hu hv huv hTS hT
  set S' := S.filter (fun p => tc u v p ≠ 0) with hS'
  set Z := S.filter (fun p => ¬ tc u v p ≠ 0) with hZdef
  set P := S'.image (chart u v) with hP
  have hZ : Z.card ≤ 4 := by
    apply card_le_four hS (Finset.filter_subset _ _) huv (l := 0) (m := 1) (c := 0)
      (Or.inr one_ne_zero)
    intro p hp
    simp only [hZdef, Finset.mem_filter, not_not] at hp
    simp [hp.2]
  have hPcard : P.card = S'.card := Finset.card_image_of_injOn (fun p hp q hq h =>
    chart_inj huv (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 h)
  have hSsplit : S'.card + Z.card = S.card := Finset.card_filter_add_card_filter_not _
  have hTtc : ∀ x ∈ T, tc u v x ≠ 0 := by
    intro x hx htc
    obtain ⟨hxu, hxv, -, -, hne⟩ := hT x hx
    have hxl : x ∈ line[ℝ, u, v] := (line_iff huv (l := 0) (m := 1) (c := 0)
      (Or.inr one_ne_zero) huv (by simp [tc_u]) (by simp [tc_v])).2 (by simp [htc])
    apply hne
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ u v) hxl
        (Ne.symm hxu),
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u v) hxl
        (Ne.symm hxv)]
  have hvert : ∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3 := by
    intro a
    refine (filter_image_card_le _ _).trans ?_
    have hsub : insert u (S'.filter (fun p => (chart u v p).1 = a)) ⊆ S := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hu
      · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
    have h4 := card_le_four hS hsub huv (l := 1) (m := -a) (c := 0) (Or.inl one_ne_zero) (by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · simp [sc_u, tc_u]
      · simp only [hS', Finset.mem_filter] at hp
        obtain ⟨⟨-, htc⟩, hpa⟩ := hp
        exact (chart1_iff htc a).1 hpa)
    have hun : u ∉ S'.filter (fun p => (chart u v p).1 = a) := by
      simp [hS', tc_u]
    rw [Finset.card_insert_of_notMem hun] at h4
    omega
  have hhor : ∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3 := by
    intro b
    refine (filter_image_card_le _ _).trans ?_
    have hsub : insert v (S'.filter (fun p => (chart u v p).2 = b)) ⊆ S := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hv
      · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
    have h4 := card_le_four hS hsub huv (l := 1) (m := -b) (c := dd u v) (Or.inl one_ne_zero) (by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · simp [sc_v, tc_v]
      · simp only [hS', Finset.mem_filter] at hp
        obtain ⟨⟨-, htc⟩, hpb⟩ := hp
        exact (chart2b_iff htc b).1 hpb)
    have hvn : v ∉ S'.filter (fun p => (chart u v p).2 = b) := by
      simp [hS', tc_v]
    rw [Finset.card_insert_of_notMem hvn] at h4
    omega
  have hlin : ∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4 := by
    intro l
    refine (filter_image_card_le _ _).trans ?_
    by_cases hl : (1 - l.1) ≠ 0 ∨ (-l.2) ≠ 0
    · apply card_le_four hS ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) huv hl
        (c := dd u v)
      intro p hp
      simp only [hS', Finset.mem_filter] at hp
      obtain ⟨⟨-, htc⟩, hpl⟩ := hp
      exact (chart2_iff htc _ _).1 hpl
    · push Not at hl
      have : S'.filter (fun p => (chart u v p).2 = l.1 * (chart u v p).1 + l.2) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p hp hpl
        have htc := (Finset.mem_filter.1 hp).2
        have h := (chart2_iff htc _ _).1 hpl
        rw [hl.1, hl.2] at h
        have := (dd_pos huv).ne'
        simp at h
        exact this h.symm
      rw [this]; simp
  have hTvert : ∀ x ∈ T, (P.filter (fun q => q.1 = (chart u v x).1)).card = 3 := by
    intro x hx
    obtain ⟨hxu, -, hl4, -, -⟩ := hT x hx
    have htx := hTtc x hx
    refine le_antisymm (hvert _) ?_
    obtain ⟨-, h4⟩ := mem_lines4 hl4
    have huA : u ∈ S.filter (· ∈ line[ℝ, u, x]) :=
      Finset.mem_filter.2 ⟨hu, left_mem_affineSpan_pair ℝ u x⟩
    have hA3 : ((S.filter (· ∈ line[ℝ, u, x])).erase u).card = 3 := by
      rw [Finset.card_erase_of_mem huA, h4]
    have heq : ∀ r, r ∈ line[ℝ, u, x] ↔
        tc u v x * sc u v r + (-sc u v x) * tc u v r = 0 :=
      fun r => line_iff huv (Or.inl htx) (Ne.symm hxu) (by simp [sc_u, tc_u]) (by ring)
    have hgood : ∀ r ∈ (S.filter (· ∈ line[ℝ, u, x])).erase u,
        tc u v r ≠ 0 ∧ (chart u v r).1 = (chart u v x).1 := by
      intro r hr
      obtain ⟨hru, hrA⟩ := Finset.mem_erase.1 hr
      obtain ⟨hrS, hrl⟩ := Finset.mem_filter.1 hrA
      have he := (heq r).1 hrl
      have htr : tc u v r ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at he
        have hs0 : sc u v r = 0 := (mul_eq_zero.1 he).resolve_left htx
        exact hru (eq_of_sc_tc huv (by rw [hs0, sc_u]) (by rw [h0, tc_u]))
      refine ⟨htr, ?_⟩
      simp only [chart]
      rw [div_eq_div_iff htr htx]
      linear_combination he
    rw [← hA3, ← Finset.card_image_of_injOn (f := chart u v) (fun p hp q hq h =>
      chart_inj huv (hgood p hp).1 (hgood q hq).1 h)]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨r, Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 (Finset.mem_erase.1 hr).2).1, (hgood r hr).1⟩, rfl⟩, (hgood r hr).2⟩
  have hThor : ∀ x ∈ T, (P.filter (fun q => q.2 = (chart u v x).2)).card = 3 := by
    intro x hx
    obtain ⟨-, hxv, -, hl4, -⟩ := hT x hx
    have htx := hTtc x hx
    refine le_antisymm (hhor _) ?_
    obtain ⟨-, h4⟩ := mem_lines4 hl4
    have hvA : v ∈ S.filter (· ∈ line[ℝ, v, x]) :=
      Finset.mem_filter.2 ⟨hv, left_mem_affineSpan_pair ℝ v x⟩
    have hA3 : ((S.filter (· ∈ line[ℝ, v, x])).erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hvA, h4]
    have heq : ∀ r, r ∈ line[ℝ, v, x] ↔
        tc u v x * sc u v r + (-(sc u v x - dd u v)) * tc u v r = tc u v x * dd u v :=
      fun r => line_iff huv (Or.inl htx) (Ne.symm hxv) (by simp [sc_v, tc_v]) (by ring)
    have hgood : ∀ r ∈ (S.filter (· ∈ line[ℝ, v, x])).erase v,
        tc u v r ≠ 0 ∧ (chart u v r).2 = (chart u v x).2 := by
      intro r hr
      obtain ⟨hrv, hrA⟩ := Finset.mem_erase.1 hr
      obtain ⟨hrS, hrl⟩ := Finset.mem_filter.1 hrA
      have he := (heq r).1 hrl
      have htr : tc u v r ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at he
        have hs0 : sc u v r = dd u v := mul_left_cancel₀ htx he
        exact hrv (eq_of_sc_tc huv (by rw [hs0, sc_v]) (by rw [h0, tc_v]))
      refine ⟨htr, ?_⟩
      simp only [chart]
      rw [div_eq_div_iff htr htx]
      linear_combination he
    rw [← hA3, ← Finset.card_image_of_injOn (f := chart u v) (fun p hp q hq h =>
      chart_inj huv (hgood p hp).1 (hgood q hq).1 h)]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨r, Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 (Finset.mem_erase.1 hr).2).1, (hgood r hr).1⟩, rfl⟩, (hgood r hr).2⟩
  set L := ((P ×ˢ P).image (fun ab => slopeInt ab.1 ab.2)).filter
    (fun l => (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) with hL
  have hlines : (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card := by
    set W := linesWithPointsFor 4 (S : Set ℝ²) with hW
    have hsplit : W = {ℓ | ℓ ∈ W ∧ ∀ z ∈ S, z ∈ ℓ → tc u v z ≠ 0} ∪
        {ℓ | ℓ ∈ W ∧ ¬ ∀ z ∈ S, z ∈ ℓ → tc u v z ≠ 0} := by
      ext ℓ; simp only [Set.mem_union, Set.mem_setOf_eq]; tauto
    rw [hsplit]
    refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
    · let g : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun ℓ =>
        if h : ∃ pq : ℝ² × ℝ², pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ≠ pq.2 ∧ ℓ = line[ℝ, pq.1, pq.2] then
          slopeInt (chart u v h.choose.1) (chart u v h.choose.2) else 0
      have key : ∀ ℓ, ℓ ∈ W → (∀ z ∈ S, z ∈ ℓ → tc u v z ≠ 0) →
          g ℓ ∈ L ∧ ∀ r ∈ S, (r ∈ ℓ ↔ tc u v r ≠ 0 ∧
            (chart u v r).2 = (g ℓ).1 * (chart u v r).1 + (g ℓ).2) := by
        intro ℓ hWl hgood
        obtain ⟨hex, h4⟩ := mem_lines4 hWl
        have hex' : ∃ pq : ℝ² × ℝ², pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ≠ pq.2 ∧
            ℓ = line[ℝ, pq.1, pq.2] := by
          obtain ⟨p, q, h⟩ := hex; exact ⟨(p, q), h⟩
        have hg : g ℓ = slopeInt (chart u v hex'.choose.1) (chart u v hex'.choose.2) :=
          dif_pos hex'
        have hspec := hex'.choose_spec
        rw [hg]
        generalize hex'.choose = pq at hspec
        rcases pq with ⟨p, q⟩
        obtain ⟨hpS, hqS, hpq, hl⟩ := hspec
        simp only at hpS hqS hpq hl ⊢
        have hmem : ∀ r, r ∈ ℓ ↔ r ∈ line[ℝ, p, q] := fun r => by rw [hl]
        have htp : tc u v p ≠ 0 := hgood p hpS ((hmem p).2 (left_mem_affineSpan_pair ℝ p q))
        have htq : tc u v q ≠ 0 := hgood q hqS ((hmem q).2 (right_mem_affineSpan_pair ℝ p q))
        have hun : u ∉ line[ℝ, p, q] := fun h => hgood u hu ((hmem u).2 h) (tc_u u v)
        have hiff : ∀ r ∈ S, (r ∈ ℓ ↔ tc u v r ≠ 0 ∧ (chart u v r).2 =
            (slopeInt (chart u v p) (chart u v q)).1 * (chart u v r).1 +
              (slopeInt (chart u v p) (chart u v q)).2) := by
          intro r hr
          constructor
          · intro hrl
            have htr := hgood r hr hrl
            exact ⟨htr, (goodline huv hpq htp htq hun r htr).2 ((hmem r).1 hrl)⟩
          · rintro ⟨htr, he⟩
            exact (hmem r).2 ((goodline huv hpq htp htq hun r htr).1 he)
        refine ⟨?_, hiff⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(chart u v p, chart u v q),
          Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hpS, htp⟩),
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hqS, htq⟩)⟩, rfl⟩, ?_⟩
        rw [← h4]
        have hset : P.filter (fun y => y.2 = (slopeInt (chart u v p) (chart u v q)).1 * y.1 +
            (slopeInt (chart u v p) (chart u v q)).2) = (S.filter (· ∈ ℓ)).image (chart u v) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, hP, hS']
          constructor
          · rintro ⟨⟨r, ⟨hrS, htr⟩, rfl⟩, he⟩
            exact ⟨r, ⟨hrS, (hiff r hrS).2 ⟨htr, he⟩⟩, rfl⟩
          · rintro ⟨r, ⟨hrS, hrl⟩, rfl⟩
            have := (hiff r hrS).1 hrl
            exact ⟨⟨r, ⟨hrS, this.1⟩, rfl⟩, this.2⟩
        rw [hset, Finset.card_image_of_injOn]
        intro a ha b hb hab
        exact chart_inj huv (hgood a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2)
          (hgood b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2) hab
      rw [← Set.ncard_coe_finset L]
      refine Set.ncard_le_ncard_of_injOn g (by intro ℓ hℓ; exact (key ℓ hℓ.1 hℓ.2).1) ?_
        (Finset.finite_toSet L)
      intro ℓ1 h1 ℓ2 h2 heq
      obtain ⟨⟨p1, q1, -, -, -, hl1⟩, h41⟩ := mem_lines4 h1.1
      obtain ⟨⟨p2, q2, -, -, -, hl2⟩, -⟩ := mem_lines4 h2.1
      have hsame : ∀ r ∈ S, r ∈ ℓ1 ↔ r ∈ ℓ2 := by
        intro r hr
        rw [(key ℓ1 h1.1 h1.2).2 r hr, (key ℓ2 h2.1 h2.2).2 r hr, heq]
      obtain ⟨z, hz, w, hw, hzw⟩ :=
        Finset.one_lt_card.1 (by rw [h41]; norm_num : 1 < (S.filter (· ∈ ℓ1)).card)
      obtain ⟨hzS, hz1⟩ := Finset.mem_filter.1 hz
      obtain ⟨hwS, hw1⟩ := Finset.mem_filter.1 hw
      have e1 := line_eq_of_two hl1 hz1 hw1 hzw
      have e2 := line_eq_of_two hl2 ((hsame z hzS).1 hz1) ((hsame w hwS).1 hw1) hzw
      exact e1.symm.trans e2
    · let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun ℓ =>
        if h : ∃ zw : ℝ² × ℝ², zw.1 ∈ S ∧ tc u v zw.1 = 0 ∧ zw.1 ∈ ℓ ∧ zw.2 ∈ S ∧ zw.2 ∈ ℓ ∧
          zw.1 ≠ zw.2 then h.choose else (u, u)
      have hex : ∀ ℓ, ℓ ∈ W → ¬ (∀ z ∈ S, z ∈ ℓ → tc u v z ≠ 0) →
          ∃ zw : ℝ² × ℝ², zw.1 ∈ S ∧ tc u v zw.1 = 0 ∧ zw.1 ∈ ℓ ∧ zw.2 ∈ S ∧ zw.2 ∈ ℓ ∧
            zw.1 ≠ zw.2 := by
        intro ℓ hWl hbad
        push Not at hbad
        obtain ⟨z, hzS, hzl, hz0⟩ := hbad
        obtain ⟨-, h4⟩ := mem_lines4 hWl
        obtain ⟨w, hw, hwz⟩ :=
          Finset.exists_mem_ne (by rw [h4]; norm_num : 1 < (S.filter (· ∈ ℓ)).card) z
        obtain ⟨hwS, hwl⟩ := Finset.mem_filter.1 hw
        exact ⟨(z, w), hzS, hz0, hzl, hwS, hwl, Ne.symm hwz⟩
      have hfspec : ∀ ℓ, ℓ ∈ W → ¬ (∀ z ∈ S, z ∈ ℓ → tc u v z ≠ 0) →
          (f ℓ).1 ∈ S ∧ tc u v (f ℓ).1 = 0 ∧ (f ℓ).1 ∈ ℓ ∧ (f ℓ).2 ∈ S ∧ (f ℓ).2 ∈ ℓ ∧
            (f ℓ).1 ≠ (f ℓ).2 := by
        intro ℓ hWl hbad
        have h := hex ℓ hWl hbad
        simp only [f, dif_pos h]
        exact h.choose_spec
      calc _ ≤ ((Z ×ˢ S : Finset _) : Set (ℝ² × ℝ²)).ncard := by
            refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Finset.finite_toSet _)
            · intro ℓ hℓ
              obtain ⟨h1, h2, -, h4, -, -⟩ := hfspec ℓ hℓ.1 hℓ.2
              simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hZdef,
                Finset.mem_filter]
              exact ⟨⟨h1, by simpa using h2⟩, h4⟩
            · intro ℓ1 h1 ℓ2 h2 heq
              obtain ⟨-, -, hz1, -, hw1, hzw⟩ := hfspec ℓ1 h1.1 h1.2
              obtain ⟨-, -, hz2, -, hw2, -⟩ := hfspec ℓ2 h2.1 h2.2
              rw [heq] at hz1 hw1 hzw
              obtain ⟨⟨p1, q1, -, -, -, hl1⟩, -⟩ := mem_lines4 h1.1
              obtain ⟨⟨p2, q2, -, -, -, hl2⟩, -⟩ := mem_lines4 h2.1
              exact (line_eq_of_two hl1 hz1 hw1 hzw).symm.trans (line_eq_of_two hl2 hz2 hw2 hzw)
        _ = (Z ×ˢ S).card := Set.ncard_coe_finset _
        _ = Z.card * S.card := Finset.card_product _ _
        _ ≤ 4 * S.card := Nat.mul_le_mul_right _ hZ
  refine ⟨P, T.image (chart u v), L, ?_, ?_, ?_, ?_, hlines, hvert, hhor, hlin, ?_, ?_⟩
  · rw [hPcard]; exact Finset.card_filter_le _ _
  · omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hTS hx, hTtc x hx⟩)
  · rw [Finset.card_image_of_injOn (fun p hp q hq h => chart_inj huv (hTtc p hp) (hTtc q hq) h)]
    omega
  · intro l hl
    exact (Finset.mem_filter.1 hl).2
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hTvert x hx, hThor x hx⟩


end

end E101Chart

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R15_H2_R1_H2_R1.H1 :=
  E101Chart.chart_main
