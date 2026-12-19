import OMAReductions.R_Erdos107_erdos_107_R2

/-!
Construction of the Erdos-Szekeres cup and cap configurations on an integer grid box.
-/

open Finset
open scoped Classical

namespace Erdos107R2H1

private abbrev Point := ℝ × ℝ

private def orient (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private def Chain (up : Bool) (S : Finset Point) : Prop :=
  ∀ ⦃a b c : Point⦄, a ∈ S → b ∈ S → c ∈ S → a.1 < b.1 → b.1 < c.1 →
    if up then 0 < orient a b c else orient a b c < 0

private lemma chain_mono {up : Bool} {T S : Finset Point} (h : Chain up S) (hT : T ⊆ S) :
    Chain up T := by
  intro a b c ha hb hc hab hbc
  exact h (hT ha) (hT hb) (hT hc) hab hbc

private def Box (W : ℕ) (B : ℝ) (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∃ i : ℕ, i < W ∧ p.1 = (i : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B

private structure Config (r s : ℕ) (B : ℝ) (S : Finset Point) : Prop where
  card : S.card = (r + s).choose r
  box : Box ((r + s).choose r) B S
  inj : Set.InjOn Prod.fst (S : Set Point)
  nonzero : ∀ ⦃a b c : Point⦄, a ∈ S → b ∈ S → c ∈ S → a.1 < b.1 → b.1 < c.1 →
    orient a b c ≠ 0
  chain_card : ∀ (up : Bool) (T : Finset Point), T ⊆ S → Chain up T →
    T.card ≤ if up then s + 1 else r + 1

private def rise (W U : ℕ) (B : ℝ) : ℝ := ((W : ℝ) + (U : ℝ) + 2) * (B + 1)

private def shift (W U : ℕ) (B : ℝ) (p : Point) : Point := (p.1 + W, p.2 + rise W U B)

private lemma shift_injective (W U : ℕ) (B : ℝ) : Function.Injective (shift W U B) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)

private lemma orient_shift (W U : ℕ) (B : ℝ) (a b c : Point) :
    orient (shift W U B a) (shift W U B b) (shift W U B c) = orient a b c := by
  unfold orient shift
  dsimp only
  ring

private lemma shift_lt_iff {W U : ℕ} {B : ℝ} {a b : Point} :
    (shift W U B a).1 < (shift W U B b).1 ↔ a.1 < b.1 := by
  simp [shift]

private lemma box_bounds {W : ℕ} {B : ℝ} {S : Finset Point} (hbox : Box W B S)
    {p : Point} (hp : p ∈ S) :
    0 ≤ p.1 ∧ p.1 < (W : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B := by
  obtain ⟨i, hi, he, hy₀, hy₁⟩ := hbox p hp
  exact ⟨he ▸ Nat.cast_nonneg i, he ▸ (by exact_mod_cast hi), hy₀, hy₁⟩

private lemma internal_gap {W : ℕ} {B : ℝ} {S : Finset Point} (hbox : Box W B S)
    {a b : Point} (ha : a ∈ S) (hb : b ∈ S) (hab : a.1 < b.1) :
    1 ≤ b.1 - a.1 ∧ b.2 - a.2 ≤ B := by
  obtain ⟨i, _, hi, ha₀, _⟩ := hbox a ha
  obtain ⟨j, _, hj, _, hb₁⟩ := hbox b hb
  have hij : i < j := by
    rw [hi, hj] at hab
    exact_mod_cast hab
  have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
  constructor <;> linarith

private lemma box_mono {W : ℕ} {B C : ℝ} {S : Finset Point} (hbox : Box W B S) (h : B ≤ C) :
    Box W C S := by
  intro p hp
  obtain ⟨i, hi, hx, hy, hB⟩ := hbox p hp
  exact ⟨i, hi, hx, hy, hB.trans h⟩

private lemma cross_gap {W U : ℕ} {B : ℝ} {L R : Finset Point}
    (hL : Box W B L) (hR : Box U B R) {a b : Point} (ha : a ∈ L) (hb : b ∈ R) :
    a.1 < (shift W U B b).1 ∧ (shift W U B b).1 - a.1 ≤ (W : ℝ) + (U : ℝ) ∧
      rise W U B - B ≤ (shift W U B b).2 - a.2 := by
  obtain ⟨ha₀, ha₁, -, ha₂⟩ := box_bounds hL ha
  obtain ⟨hb₀, hb₁, hb₂, -⟩ := box_bounds hR hb
  unfold shift
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma tilt_gap (W U : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    B * ((W : ℝ) + (U : ℝ)) < rise W U B - B := by
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  dsimp [rise]
  linarith

private lemma cross_orient_positive {W U : ℕ} {B : ℝ} {L R : Finset Point}
    (hL : Box W B L) (hR : Box U B R) (hB : 0 ≤ B) {a b c : Point}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ R) (hab : a.1 < b.1) :
    0 < orient a b (shift W U B c) := by
  obtain ⟨hx, hy⟩ := internal_gap hL ha hb hab
  obtain ⟨hsep, hdx, hdy⟩ := cross_gap hL hR hb hc
  have hgap := tilt_gap W U hB
  have hprod : 0 ≤ B * ((W : ℝ) + (U : ℝ)) := mul_nonneg hB (by positivity)
  have hl := mul_le_mul hx hdy (hprod.trans hgap.le) (by linarith)
  have hr := mul_le_mul hy hdx (by linarith) hB
  unfold orient
  linarith

private lemma cross_orient_negative {W U : ℕ} {B : ℝ} {L R : Finset Point}
    (hL : Box W B L) (hR : Box U B R) (hB : 0 ≤ B) {a b c : Point}
    (ha : a ∈ L) (hb : b ∈ R) (hc : c ∈ R) (hbc : b.1 < c.1) :
    orient a (shift W U B b) (shift W U B c) < 0 := by
  obtain ⟨hx, hy⟩ := internal_gap hR hb hc hbc
  obtain ⟨hsep, hdx, hdy⟩ := cross_gap hL hR ha hb
  have hgap := tilt_gap W U hB
  have hprod : 0 ≤ B * ((W : ℝ) + (U : ℝ)) := mul_nonneg hB (by positivity)
  have hl := mul_le_mul hdy hx (by norm_num) (by linarith)
  have hr := mul_le_mul hy hdx (by linarith) hB
  change ((shift W U B b).1 - a.1) * ((shift W U B c).2 - (shift W U B b).2) -
    ((shift W U B b).2 - a.2) * ((shift W U B c).1 - (shift W U B b).1) < 0
  have hyShift : (shift W U B c).2 - (shift W U B b).2 = c.2 - b.2 := by unfold shift; simp
  have hxShift : (shift W U B c).1 - (shift W U B b).1 = c.1 - b.1 := by unfold shift; simp
  rw [hyShift, hxShift]
  linarith

private lemma image_invariant_chain {T S : Finset Point} {f : Point → Point}
    (hf : Function.Injective f) (hx : ∀ a b, (f a).1 < (f b).1 ↔ a.1 < b.1)
    (up : Bool)
    (ho : ∀ a b c,
      (if up then 0 < orient (f a) (f b) (f c) else orient (f a) (f b) (f c) < 0) →
      (if up then 0 < orient a b c else orient a b c < 0))
    (hT : T ⊆ S.image f) (ht : Chain up T) :
    ∃ A ⊆ S, A.card = T.card ∧ Chain up A := by
  classical
  let A := S.filter fun p => f p ∈ T
  have hA : A ⊆ S := Finset.filter_subset _ _
  have him : A.image f = T := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact (Finset.mem_filter.1 ha).2
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hT hp)
      exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hp⟩, rfl⟩
  refine ⟨A, hA, ?_, ?_⟩
  · rw [← him, Finset.card_image_of_injective _ hf]
  · intro a b c ha hb hc hab hbc
    have hh := ht (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      (Finset.mem_filter.1 hc).2 ((hx _ _).2 hab) ((hx _ _).2 hbc)
    exact ho _ _ _ hh

private lemma card_succ_choose (r s : ℕ) :
    ((r + 1) + s).choose (r + 1) + (r + (s + 1)).choose r =
      ((r + 1) + (s + 1)).choose (r + 1) := by
  rw [show (r + 1) + (s + 1) = (r + s + 1) + 1 by omega,
    Nat.choose_succ_succ, show r + 1 + s = r + s + 1 by omega,
    show r + (s + 1) = r + s + 1 by omega, add_comm]

private lemma join_configs {r s : ℕ} {A B : ℝ} {L R : Finset Point}
    (hA : 0 ≤ A) (hL : Config (r + 1) s A L) (hR : Config r (s + 1) B R) :
    ∃ M ≥ (0 : ℝ), ∃ S, Config (r + 1) (s + 1) M S := by
  classical
  let W := ((r + 1) + s).choose (r + 1)
  let U := (r + (s + 1)).choose r
  let C := max A B
  let f := shift W U C
  let Q := L ∪ R.image f
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  have hRnonneg : 0 ≤ rise W U C := by unfold rise; positivity
  have hlbox : Box W C L := box_mono hL.box (le_max_left _ _)
  have hrbox : Box U C R := box_mono hR.box (le_max_right _ _)
  have hsep {x y : Point} (hx : x ∈ L) (hy : y ∈ R) : x.1 < (f y).1 :=
    (cross_gap hlbox hrbox hx hy).1
  have hMem {x : Point} (hx : x ∈ Q) : x ∈ L ∨ ∃ y ∈ R, f y = x :=
    (Finset.mem_union.1 hx).imp_right Finset.mem_image.1
  have hdisj : Disjoint L (R.image f) := by
    refine Finset.disjoint_left.2 fun a ha hb => ?_
    obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.1 hb
    exact (lt_irrefl _) (hsep ha hbR)
  have hW : W + U = ((r + 1) + (s + 1)).choose (r + 1) := card_succ_choose r s
  refine ⟨C + rise W U C, add_nonneg hC hRnonneg, Q, ?_, ?_, ?_, ?_, ?_⟩
  · change (L ∪ R.image f).card = _
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (shift_injective _ _ _), hL.card, hR.card]
    exact hW
  · intro a ha
    rw [← hW]
    rcases hMem ha with haL | ⟨b, hbR, rfl⟩
    · obtain ⟨i, hi, hx, h₀, h₁⟩ := hlbox a haL
      exact ⟨i, by omega, hx, h₀, by linarith⟩
    · obtain ⟨i, hi, hx, h₀, h₁⟩ := hrbox b hbR
      exact ⟨i + W, by omega, by simp [f, shift, hx], add_nonneg h₀ hRnonneg,
        by change b.2 + rise W U C ≤ C + rise W U C; linarith⟩
  · intro a ha b hb hab
    rcases hMem ha with haL | ⟨a', haR, rfl⟩ <;> rcases hMem hb with hbL | ⟨b', hbR, rfl⟩
    · exact hL.inj haL hbL hab
    · exact ((hsep haL hbR).ne hab).elim
    · exact ((hsep hbL haR).ne hab.symm).elim
    · exact congrArg f (hR.inj haR hbR (add_right_cancel hab))
  · intro a b c ha hb hc hab hbc
    rcases hMem ha with haL | ⟨a', haR, rfl⟩ <;>
      rcases hMem hb with hbL | ⟨b', hbR, rfl⟩ <;>
      rcases hMem hc with hcL | ⟨c', hcR, rfl⟩
    · exact hL.nonzero haL hbL hcL hab hbc
    · exact (cross_orient_positive hlbox hrbox hC haL hbL hcR hab).ne'
    · exact ((hsep hcL hbR).not_gt hbc).elim
    · exact (cross_orient_negative hlbox hrbox hC haL hbR hcR (shift_lt_iff.1 hbc)).ne
    · exact ((hsep hbL haR).not_gt hab).elim
    · exact ((hsep hbL haR).not_gt hab).elim
    · exact ((hsep hcL hbR).not_gt hbc).elim
    · change orient (shift W U C a') (shift W U C b') (shift W U C c') ≠ 0
      rw [orient_shift]
      exact hR.nonzero haR hbR hcR (shift_lt_iff.1 hab) (shift_lt_iff.1 hbc)
  · intro up T hT ht
    let L' := T ∩ L
    let R' := T ∩ R.image f
    have hleft (p : Point) (hp : p ∈ L') : p ∈ T ∧ p ∈ L := Finset.mem_inter.1 hp
    have hright (p : Point) (hp : p ∈ R') : p ∈ T ∧ ∃ q ∈ R, f q = p :=
      ⟨(Finset.mem_inter.1 hp).1, Finset.mem_image.1 (Finset.mem_inter.1 hp).2⟩
    have hboth : T.card ≤ L'.card + R'.card := by
      have hh : T ⊆ L' ∪ R' := by
        intro x hx
        rcases Finset.mem_union.1 (hT hx) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩)
      exact (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    have hlc : L'.card ≤ if up then s + 1 else r + 2 :=
      hL.chain_card up L' Finset.inter_subset_right (chain_mono ht Finset.inter_subset_left)
    obtain ⟨Z, hZ, hcZ, hChainZ⟩ :=
      image_invariant_chain (shift_injective W U C) (fun _ _ => shift_lt_iff)
        up (by simp only [orient_shift]; exact fun _ _ _ h => h)
        (show R' ⊆ R.image f from Finset.inter_subset_right)
        (chain_mono ht (show R' ⊆ T from Finset.inter_subset_left))
    have hrc : R'.card ≤ if up then s + 2 else r + 1 :=
      hcZ ▸ hR.chain_card up Z hZ hChainZ
    have hcup (hu : up = true) (hne : L'.Nonempty) : R'.card ≤ 1 := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨haT, haL⟩ := hleft a ha
      refine Finset.card_le_one_iff.2 fun {b c} hb hc => ?_
      obtain ⟨hbT, b', hbR, rfl⟩ := hright b hb
      obtain ⟨hcT, c', hcR, rfl⟩ := hright c hc
      by_contra hne'
      have hn : b'.1 ≠ c'.1 := fun he => hne' (congrArg f (hR.inj hbR hcR he))
      have hbad {p q : Point} (hp : p ∈ R) (hq : q ∈ R) (hpT : f p ∈ T)
          (hqT : f q ∈ T) (hpq : p.1 < q.1) : False := by
        have hlt := ht haT hpT hqT (hsep haL hp) (shift_lt_iff.2 hpq)
        rw [hu, if_pos rfl] at hlt
        exact (cross_orient_negative hlbox hrbox hC haL hp hq hpq).not_gt hlt
      exact (lt_or_gt_of_ne hn).elim (hbad hbR hcR hbT hcT) (hbad hcR hbR hcT hbT)
    have hcap (hu : up = false) (hne : R'.Nonempty) : L'.card ≤ 1 := by
      obtain ⟨c, hc⟩ := hne
      obtain ⟨hcT, c', hcR, rfl⟩ := hright c hc
      refine Finset.card_le_one_iff.2 fun {a b} ha hb => ?_
      obtain ⟨haT, haL⟩ := hleft a ha
      obtain ⟨hbT, hbL⟩ := hleft b hb
      by_contra hne'
      have hn : a.1 ≠ b.1 := fun h => hne' (hL.inj haL hbL h)
      have hbad {p q : Point} (hp : p ∈ L) (hq : q ∈ L) (hpT : p ∈ T)
          (hqT : q ∈ T) (hpq : p.1 < q.1) : False := by
        have hlt := ht hpT hqT hcT hpq (hsep hq hcR)
        simp only [hu, Bool.false_eq_true, if_false] at hlt
        exact (cross_orient_positive hlbox hrbox hC hp hq hcR hpq).not_gt hlt
      exact (lt_or_gt_of_ne hn).elim (hbad haL hbL haT hbT) (hbad hbL haL hbT haT)
    cases up
    · rcases R'.eq_empty_or_nonempty with he | hn
      · simp only [he, Finset.card_empty, add_zero] at hboth
        simp only [Bool.false_eq_true, if_false] at hlc ⊢
        omega
      · have := hcap rfl hn
        simp only [Bool.false_eq_true, if_false] at hrc ⊢
        omega
    · rcases L'.eq_empty_or_nonempty with he | hn
      · simp only [he, Finset.card_empty, zero_add] at hboth
        simp only [if_true] at hrc ⊢
        omega
      · have := hcup rfl hn
        simp only [if_true] at hlc ⊢
        omega

private lemma singleton_config (r s : ℕ) (hcard : (r + s).choose r = 1) :
    Config r s 0 ({0} : Finset Point) := by
  refine ⟨by simp [hcard], ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain rfl := Finset.mem_singleton.1 ha
    exact ⟨0, by simp [hcard], by norm_num, le_rfl, le_rfl⟩
  · intro a ha b hb _
    exact (Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm
  · intro a b c ha hb _ hab _
    obtain rfl := Finset.mem_singleton.1 ha
    obtain rfl := Finset.mem_singleton.1 hb
    exact False.elim ((lt_irrefl _) hab)
  · intro up T hT _
    have h : T.card ≤ 1 := by simpa using Finset.card_le_card hT
    split <;> omega

private lemma configurations (r s : ℕ) : ∃ B ≥ (0 : ℝ), ∃ S, Config r s B S := by
  induction r generalizing s with
  | zero => exact ⟨0, le_rfl, {0}, singleton_config 0 s (by simp)⟩
  | succ r ihr =>
    induction s with
    | zero => exact ⟨0, le_rfl, {0}, singleton_config (r + 1) 0 (by simp)⟩
    | succ s ihs =>
      obtain ⟨A, hA, L, hL⟩ := ihs
      obtain ⟨B, _, R, hR⟩ := ihr (s + 1)
      exact join_configs hA hL hR

end Erdos107R2H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2.H1 := by
  intro r s
  obtain ⟨B, hB, S, hC⟩ := Erdos107R2H1.configurations r s
  refine ⟨B, hB, S, hC.card, hC.box, hC.inj, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc
    exact hC.nonzero ha hb hc hab hbc
  · intro up T hT hch
    exact hC.chain_card up T hT fun _ _ _ ha hb hc hab hbc => hch _ ha _ hb _ hc hab hbc
