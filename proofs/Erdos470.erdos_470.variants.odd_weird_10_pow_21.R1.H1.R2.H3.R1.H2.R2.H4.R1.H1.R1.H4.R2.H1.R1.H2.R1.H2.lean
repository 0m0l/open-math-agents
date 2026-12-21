import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H2.
Credit: @dr-jun
Target:
  closes [(3, 2, true), (5, 1, true), (7, 1, true), (311, 1, false)] 313 3 (10 ^ 21) ∧
  closes [(3, 2, true), (5, 1, true), (7, 1, true)] 319 4 (10 ^ 21)
-/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

namespace E470LeafD

def Repr (S : Finset ℕ) (t : ℕ) : Prop :=
  ∃ u ⊆ S, u.sum id = t

def Bad315 (x : ℕ) : Prop :=
  x = 2 ∨ x = 307 ∨ x = 310 ∨ x = 311 ∨ x = 312 ∨ x = 313 ∨ x = 314 ∨ x = 317

instance : DecidablePred Bad315 := fun x => by unfold Bad315; infer_instance

def BadG (g1 g2 x : ℕ) : Prop :=
  Bad315 x ∨ (g1 ≠ 0 ∧ x = g1) ∨ (g2 ≠ 0 ∧ x = g2)

instance (g1 g2 : ℕ) : DecidablePred (BadG g1 g2) := fun x => by unfold BadG; infer_instance

def Bad315Sum (x : ℕ) : Prop :=
  x = 4 ∨ x = 309 ∨ x = 312 ∨ x = 313 ∨ x = 314 ∨ x = 315 ∨ x = 316 ∨ x = 319 ∨
  x = 614 ∨ x = 617 ∨ x = 618 ∨ x = 619 ∨ x = 620 ∨ x = 621 ∨ x = 622 ∨ x = 623 ∨
  x = 624 ∨ x = 625 ∨ x = 626 ∨ x = 627 ∨ x = 628 ∨ x = 629 ∨ x = 630 ∨ x = 631 ∨ x = 634

instance : DecidablePred Bad315Sum := fun x => by unfold Bad315Sum; infer_instance

def Gap315G (g1 g2 : ℕ) (S : Finset ℕ) (L : ℕ) : Prop :=
  S.sum id = L ∧ ∀ t ≤ L, ¬ BadG g1 g2 t → ¬ BadG g1 g2 (L - t) → Repr S t

private lemma bad315_le {x : ℕ} (h : Bad315 x) : x ≤ 317 := by
  unfold Bad315 at h; omega

private lemma bad315_add_mem {a b : ℕ} (ha : Bad315 a) (hb : Bad315 b) : Bad315Sum (a + b) := by
  unfold Bad315 at ha hb; unfold Bad315Sum; omega

private lemma badG_le {g1 g2 x : ℕ} (hg1 : g1 ≤ 696) (hg2 : g2 ≤ 1079) (h : BadG g1 g2 x) :
    x ≤ 1079 := by
  unfold BadG at h
  rcases h with h | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact le_trans (bad315_le h) (by decide)
  · omega
  · omega

private lemma not_bad315_of_gt {x : ℕ} (h : 317 < x) : ¬ Bad315 x :=
  fun hb => absurd (bad315_le hb) (by omega)

private lemma not_badG_of_gt {g1 g2 x : ℕ} (hg1 : g1 ≤ 696) (hg2 : g2 ≤ 1079) (h : 1079 < x) :
    ¬ BadG g1 g2 x :=
  fun hb => absurd (badG_le hg1 hg2 hb) (by omega)

private lemma not_badG0_iff {x : ℕ} : ¬ BadG 0 0 x ↔ ¬ Bad315 x := by
  unfold BadG; simp

private lemma not_badG_zero {g1 g2 : ℕ} : ¬ BadG g1 g2 0 := by
  unfold BadG Bad315
  rintro ((h|h|h|h|h|h|h|h)|⟨h0,h⟩|⟨h0,h⟩) <;> first | omega | exact h0 h.symm

private lemma not_badG_of_clean {g1 g2 x : ℕ}
    (hg1 : g1 = 0 ∨ (660 ≤ g1 ∧ g1 ≤ 696))
    (hg2 : g2 = 0 ∨ (1013 ≤ g2 ∧ g2 ≤ 1079))
    (hx : x ≠ 2 ∧ (x < 307 ∨ 317 < x) ∧ x ≠ g1 ∧ x ≠ g2) :
    ¬ BadG g1 g2 x := by
  unfold BadG Bad315
  rintro ((h|h|h|h|h|h|h|h) | ⟨_, rfl⟩ | ⟨_, rfl⟩)
  · exact hx.1 h
  · rcases hx.2.1 with h'|h' <;> omega
  · rcases hx.2.1 with h'|h' <;> omega
  · rcases hx.2.1 with h'|h' <;> omega
  · rcases hx.2.1 with h'|h' <;> omega
  · rcases hx.2.1 with h'|h' <;> omega
  · rcases hx.2.1 with h'|h' <;> omega
  · rcases hx.2.1 with h'|h' <;> omega
  · exact hx.2.2.1 rfl
  · exact hx.2.2.2 rfl

private lemma exists_good_k {g1 g2 LB b0 : ℕ}
    (hg1 : g1 = 0 ∨ (660 ≤ g1 ∧ g1 ≤ 696))
    (hg2 : g2 = 0 ∨ (1013 ≤ g2 ∧ g2 ≤ 1079))
    (hLB : 2317 ≤ LB) (hlo : 16 ≤ b0) (hhi : b0 < LB) :
    ∃ k : ℕ, 4 ≤ k ∧ k ≤ 15 ∧ ¬ BadG g1 g2 (b0 - k) ∧ ¬ BadG g1 g2 (LB - (b0 - k)) := by
  have hg1_le : g1 ≤ 696 := by rcases hg1 with rfl | ⟨_, h⟩ <;> omega
  have hg2_le : g2 ≤ 1079 := by rcases hg2 with rfl | ⟨_, h⟩ <;> omega
  by_cases h4 : ¬ BadG g1 g2 (b0 - 4) ∧ ¬ BadG g1 g2 (LB - (b0 - 4))
  · exact ⟨4, by decide, by decide, h4.1, h4.2⟩
  by_cases hw1 : 307 ≤ b0 - 4 ∧ b0 - 4 ≤ 317
  · refine ⟨15, by decide, by decide, ?_, not_badG_of_gt hg1_le hg2_le (by omega)⟩
    exact not_badG_of_clean hg1 hg2 ⟨by omega, Or.inl (by omega), by rcases hg1 with rfl|⟨_,_⟩ <;> omega, by rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩
  by_cases hw2 : 307 ≤ LB - (b0 - 4) ∧ LB - (b0 - 4) ≤ 317
  · refine ⟨15, by decide, by decide, not_badG_of_gt hg1_le hg2_le (by omega), ?_⟩
    exact not_badG_of_clean hg1 hg2 ⟨by omega, Or.inr (by omega), by rcases hg1 with rfl|⟨_,_⟩ <;> omega, by rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩
  · have hbad4 : (b0 - 4 = 2 ∨ b0 - 4 = g1 ∨ b0 - 4 = g2) ∨
        (LB - (b0 - 4) = 2 ∨ LB - (b0 - 4) = g1 ∨ LB - (b0 - 4) = g2) := by
      by_cases ha : BadG g1 g2 (b0 - 4)
      · left; unfold BadG Bad315 at ha
        rcases ha with (h|h|h|h|h|h|h|h) | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · right
        have hb : BadG g1 g2 (LB - (b0 - 4)) := by by_contra hnb; exact h4 ⟨ha, hnb⟩
        unfold BadG Bad315 at hb
        rcases hb with (h|h|h|h|h|h|h|h) | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    refine ⟨5, by decide, by decide, ?_, ?_⟩
    · rcases hbad4 with (h | h | h) | (h | h | h)
      · exact not_badG_of_clean hg1 hg2 ⟨by omega, Or.inl (by omega), by rcases hg1 with rfl|⟨_,_⟩ <;> omega, by rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩
      · exact not_badG_of_clean hg1 hg2 ⟨by rcases hg1 with rfl|⟨_,_⟩ <;> omega, Or.inr (by rcases hg1 with rfl|⟨_,_⟩ <;> omega), by rcases hg1 with rfl|⟨_,_⟩ <;> omega, by rcases hg1 with rfl|⟨_,_⟩ <;> rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩
      · exact not_badG_of_clean hg1 hg2 ⟨by rcases hg2 with rfl|⟨_,_⟩ <;> omega, Or.inr (by rcases hg2 with rfl|⟨_,_⟩ <;> omega), by rcases hg1 with rfl|⟨_,_⟩ <;> rcases hg2 with rfl|⟨_,_⟩ <;> omega, by rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩
      · exact not_badG_of_gt hg1_le hg2_le (by omega)
      · exact not_badG_of_gt hg1_le hg2_le (by omega)
      · exact not_badG_of_gt hg1_le hg2_le (by omega)
    · rcases hbad4 with (h | h | h) | (h | h | h)
      · exact not_badG_of_gt hg1_le hg2_le (by omega)
      · exact not_badG_of_gt hg1_le hg2_le (by omega)
      · exact not_badG_of_gt hg1_le hg2_le (by omega)
      · exact not_badG_of_clean hg1 hg2 ⟨by omega, Or.inl (by omega), by rcases hg1 with rfl|⟨_,_⟩ <;> omega, by rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩
      · exact not_badG_of_clean hg1 hg2 ⟨by rcases hg1 with rfl|⟨_,_⟩ <;> omega, Or.inr (by rcases hg1 with rfl|⟨_,_⟩ <;> omega), by rcases hg1 with rfl|⟨_,_⟩ <;> omega, by rcases hg1 with rfl|⟨_,_⟩ <;> rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩
      · exact not_badG_of_clean hg1 hg2 ⟨by rcases hg2 with rfl|⟨_,_⟩ <;> omega, Or.inr (by rcases hg2 with rfl|⟨_,_⟩ <;> omega), by rcases hg1 with rfl|⟨_,_⟩ <;> rcases hg2 with rfl|⟨_,_⟩ <;> omega, by rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩

private lemma not_badG_of_mod12 {g1 g2 x : ℕ} (hg1 : g1 % 12 ≠ 6) (hg2 : g2 % 12 ≠ 6)
    (h : x % 12 = 6) : ¬ BadG g1 g2 x := by
  unfold BadG Bad315
  rintro ((h'|h'|h'|h'|h'|h'|h'|h') | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> first | omega | exact hg1 h | exact hg2 h

private lemma repr_insert_no {S : Finset ℕ} {d t : ℕ} (h : Repr S t) :
    Repr (insert d S) t := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hu.trans (Finset.subset_insert d S), rfl⟩

private lemma repr_insert_yes {S : Finset ℕ} {d t : ℕ} (hd : d ∉ S) (h : Repr S t) :
    Repr (insert d S) (t + d) := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨insert d u, Finset.insert_subset_insert d hu, ?_⟩
  rw [Finset.sum_insert (fun hm => hd (hu hm)), id_eq, add_comm]

private lemma repr_union {A B : Finset ℕ} {a b : ℕ} (hdisj : Disjoint A B)
    (ha : Repr A a) (hb : Repr B b) : Repr (A ∪ B) (a + b) := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  exact ⟨u ∪ v, Finset.union_subset_union hu hv, Finset.sum_union (Disjoint.mono hu hv hdisj)⟩

private lemma repr_scale {B : Finset ℕ} {d b : ℕ} (hd : 0 < d) (hb : Repr B b) :
    Repr (B.image (· * d)) (b * d) := by
  obtain ⟨u, hu, rfl⟩ := hb
  refine ⟨u.image (· * d), Finset.image_subset_image hu, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hd hxy)]
  simp only [id_eq, Finset.sum_mul]

private lemma sum_scale {B : Finset ℕ} {d : ℕ} (hd : 0 < d) :
    (B.image (· * d)).sum id = B.sum id * d := by
  rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hd hxy)]
  simp only [id_eq, Finset.sum_mul]

private lemma repr_of_subset {S T : Finset ℕ} {t : ℕ} (hsub : S ⊆ T) (h : Repr S t) :
    Repr T t := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hu.trans hsub, rfl⟩

private lemma gap315_add {S : Finset ℕ} {L d : ℕ} (hS : Gap315G 0 0 S L)
    (hd_not : d ∉ S) (hd_lo : 316 ≤ d) (hd_hi : d + 317 ≤ L)
    (hsum_ok : 634 < L - d ∨ ¬ Bad315Sum (L - d)) :
    Gap315G 0 0 (insert d S) (L + d) := by
  refine ⟨by rw [Finset.sum_insert hd_not, id_eq, hS.1, add_comm], ?_⟩
  intro t ht htb htr
  rw [not_badG0_iff] at htb htr
  by_cases h1 : t ≤ L ∧ ¬ Bad315 (L - t)
  · exact repr_insert_no (hS.2 t h1.1 (not_badG0_iff.mpr htb) (not_badG0_iff.mpr h1.2))
  · have hge : d ≤ t := by
      by_contra hlt; push Not at hlt
      exact h1 ⟨by omega, not_bad315_of_gt (by omega)⟩
    have hnot_b : ¬ Bad315 (t - d) := by
      by_cases htL : t ≤ L
      · push Not at h1
        have hbadLt : Bad315 (L - t) := h1 htL
        intro hbadTd
        have hadd := bad315_add_mem hbadLt hbadTd
        rw [show (L - t) + (t - d) = L - d by omega] at hadd
        rcases hsum_ok with hgt | hns
        · have a := bad315_le hbadLt; have b := bad315_le hbadTd; omega
        · exact hns hadd
      · intro hbadTd; have := bad315_le hbadTd; omega
    have hnot_r : ¬ Bad315 (L - (t - d)) := by
      rwa [show L - (t - d) = L + d - t by omega]
    have hrep := repr_insert_yes hd_not (hS.2 (t - d) (by omega)
      (not_badG0_iff.mpr hnot_b) (not_badG0_iff.mpr hnot_r))
    rwa [show t - d + d = t by omega] at hrep

private lemma gap315g_add {g1 g2 : ℕ} {S : Finset ℕ} {L d : ℕ}
    (hg1 : g1 ≤ 696) (hg2 : g2 ≤ 1079)
    (hS : Gap315G g1 g2 S L) (hd_not : d ∉ S)
    (hd_lo : 1080 ≤ d) (hd_hi : d + 2159 ≤ L) :
    Gap315G g1 g2 (insert d S) (L + d) := by
  refine ⟨by rw [Finset.sum_insert hd_not, id_eq, hS.1, add_comm], ?_⟩
  intro t ht htb htr
  by_cases h1 : t ≤ L ∧ ¬ BadG g1 g2 (L - t)
  · exact repr_insert_no (hS.2 t h1.1 htb h1.2)
  · have hge : d ≤ t := by
      by_contra hlt; push Not at hlt
      exact h1 ⟨by omega, not_badG_of_gt hg1 hg2 (by omega)⟩
    have hnot_b : ¬ BadG g1 g2 (t - d) := by
      by_cases htL : t ≤ L
      · push Not at h1
        have hb1 := badG_le hg1 hg2 (h1 htL)
        exact not_badG_of_gt hg1 hg2 (by omega)
      · exact not_badG_of_gt hg1 hg2 (by omega)
    have hnot_r : ¬ BadG g1 g2 (L - (t - d)) := by
      rwa [show L - (t - d) = L + d - t by omega]
    have hrep := repr_insert_yes hd_not (hS.2 (t - d) (by omega) hnot_b hnot_r)
    rwa [show t - d + d = t by omega] at hrep

private lemma gap315g_add_scaled {g1 g2 : ℕ} {A B : Finset ℕ} {LA LB d : ℕ}
    (hg1 : g1 = 0 ∨ (660 ≤ g1 ∧ g1 ≤ 696))
    (hg2 : g2 = 0 ∨ (1013 ≤ g2 ∧ g2 ≤ 1079))
    (hA : Gap315G g1 g2 A LA) (hB : Gap315G g1 g2 B LB) (hdisj : Disjoint A (B.image (· * d)))
    (hd_lo : 317 ≤ d) (hLB : 2317 ≤ LB) (hLA : 16 * d + 2500 ≤ LA) :
    Gap315G g1 g2 (A ∪ B.image (· * d)) (LA + LB * d) := by
  have hg1_le : g1 ≤ 696 := by rcases hg1 with rfl | ⟨_, h⟩ <;> omega
  have hg2_le : g2 ≤ 1079 := by rcases hg2 with rfl | ⟨_, h⟩ <;> omega
  have hd_pos : 0 < d := by omega
  refine ⟨by rw [Finset.sum_union hdisj, hA.1, sum_scale hd_pos, hB.1], ?_⟩
  intro t ht htb htr
  have pick : ∀ b a : ℕ, b ≤ LB → a ≤ LA → a + b * d = t →
      ¬ BadG g1 g2 a → ¬ BadG g1 g2 (LA - a) →
      ¬ BadG g1 g2 b → ¬ BadG g1 g2 (LB - b) →
      Repr (A ∪ B.image (· * d)) t := by
    intro b a hb ha hab hba hbra hbb hbrb
    have := repr_union hdisj (hA.2 a ha hba hbra) (repr_scale hd_pos (hB.2 b hb hbb hbrb))
    rwa [hab] at this
  by_cases hlow : t ≤ LA - 1080
  · exact pick 0 t (by omega) (by omega) (by omega) htb
      (not_badG_of_gt hg1_le hg2_le (by omega))
      not_badG_zero (not_badG_of_gt hg1_le hg2_le (by omega))
  by_cases hhigh : LB * d + 1080 ≤ t
  · exact pick LB (t - LB * d) le_rfl (by omega) (by omega)
      (not_badG_of_gt hg1_le hg2_le (by omega))
      (by rw [show LA - (t - LB * d) = LA + LB * d - t by omega]; exact htr)
      (not_badG_of_gt hg1_le hg2_le (by omega))
      (by rw [Nat.sub_self]; exact not_badG_zero)
  let b0 : ℕ := min LB (t / d)
  have ht_lo : LA - 1079 ≤ t := by omega
  have ht_hi : t ≤ LB * d + 1079 := by omega
  by_cases hbe : b0 = LB
  · have hge : LB * d ≤ t := by
      have htd : LB ≤ t / d := by dsimp [b0] at hbe; omega
      exact le_trans (Nat.mul_le_mul_right d htd) (Nat.div_mul_le_self t d)
    have ha_le : t - LB * d ≤ 1079 := by omega
    by_cases ha_ok : ¬ BadG g1 g2 (t - LB * d)
    · exact pick LB (t - LB * d) le_rfl (by omega) (by omega) ha_ok
        (not_badG_of_gt hg1_le hg2_le (by omega))
        (not_badG_of_gt hg1_le hg2_le (by omega))
        (by rw [Nat.sub_self]; exact not_badG_zero)
    · have h4d : (LB - 4) * d + 4 * d = LB * d := by rw [← Nat.add_mul]; congr 1; omega
      exact pick (LB - 4) (t - (LB - 4) * d) (Nat.sub_le LB 4) (by omega) (by omega)
        (not_badG_of_gt hg1_le hg2_le (by omega))
        (not_badG_of_gt hg1_le hg2_le (by omega))
        (not_badG_of_gt hg1_le hg2_le (by omega))
        (by rw [show LB - (LB - 4) = 4 by omega]
            exact not_badG_of_clean hg1 hg2 ⟨by decide, Or.inl (by decide), by rcases hg1 with rfl|⟨_,_⟩ <;> omega, by rcases hg2 with rfl|⟨_,_⟩ <;> omega⟩)
  · have hdiv : b0 = t / d := by dsimp [b0] at hbe ⊢; omega
    have hb0_lt : b0 < LB := by dsimp [b0] at hbe ⊢; omega
    have hmul_le : b0 * d ≤ t := by rw [hdiv]; exact Nat.div_mul_le_self t d
    have hlt_succ : t < b0 * d + d := by
      rw [hdiv]; have := Nat.lt_div_mul_add (a := t) hd_pos; linarith
    have hb0_ge16 : 16 ≤ b0 := by
      by_contra hlt; push Not at hlt
      have : (b0 + 1) * d ≤ 16 * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_one_mul] at this; omega
    obtain ⟨k, hk4, hk15, hkb, hkLb⟩ := exists_good_k hg1 hg2 hLB hb0_ge16 hb0_lt
    have hkd : (b0 - k) * d + k * d = b0 * d := by rw [← Nat.add_mul]; congr 1; omega
    have hkle : k * d ≤ 15 * d := Nat.mul_le_mul_right d hk15
    have hklo : 4 * d ≤ k * d := Nat.mul_le_mul_right d hk4
    exact pick (b0 - k) (t - (b0 - k) * d) (by omega) (by omega) (by omega)
      (not_badG_of_gt hg1_le hg2_le (by omega)) (not_badG_of_gt hg1_le hg2_le (by omega)) hkb hkLb

private def Gap2 (S : Finset ℕ) (L : ℕ) : Prop :=
  S.sum id = L ∧ ∀ t ≤ L, t ≠ 2 → L - t ≠ 2 → Repr S t

private lemma gap2_add {S : Finset ℕ} {L d : ℕ} (hS : Gap2 S L)
    (hd : d ∉ S) (hd_lo : 5 ≤ d) (hd_hi : d + 5 ≤ L) : Gap2 (insert d S) (L + d) := by
  refine ⟨by rw [Finset.sum_insert hd, id_eq, hS.1, add_comm], ?_⟩
  intro t ht h2 hL2
  by_cases h1 : t ≤ L ∧ L - t ≠ 2
  · exact repr_insert_no (hS.2 t h1.1 h2 h1.2)
  · have hge : d ≤ t := by omega
    have hneq2 : t - d ≠ 2 := by
      intro heq
      exact h1 ⟨by omega, by omega⟩
    have := repr_insert_yes hd (hS.2 (t - d) (by omega) hneq2 (by omega))
    rwa [show t - d + d = t by omega] at this

private def S315p : Finset ℕ := {1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105}

private lemma gap2_S315p : Gap2 S315p 309 := by
  have h0 : Gap2 ({1, 3, 5, 7} : Finset ℕ) 16 := by
    refine ⟨by decide, ?_⟩
    intro t ht h2 hL2
    have hchk : ∀ x : ℕ, x ≤ 16 → x ≠ 2 → x ≠ 14 →
        ∃ u ∈ ({1, 3, 5, 7} : Finset ℕ).powerset, u.sum id = x := by decide
    obtain ⟨u, hu, hus⟩ := hchk t ht h2 (by omega)
    exact ⟨u, Finset.mem_powerset.mp hu, hus⟩
  have h1 := gap2_add h0 (d := 9) (by decide) (by decide) (by decide)
  have h2 := gap2_add h1 (d := 15) (by decide) (by decide) (by decide)
  have h3 := gap2_add h2 (d := 21) (by decide) (by decide) (by decide)
  have h4 := gap2_add h3 (d := 35) (by decide) (by decide) (by decide)
  have h5 := gap2_add h4 (d := 45) (by decide) (by decide) (by decide)
  have h6 := gap2_add h5 (d := 63) (by decide) (by decide) (by decide)
  have h7 := gap2_add h6 (d := 105) (by decide) (by decide) (by decide)
  have hEq : insert 105 (insert 63 (insert 45 (insert 35 (insert 21 (insert 15 (insert 9 {1, 3, 5, 7})))))) = S315p := by decide
  rw [hEq] at h7
  exact ⟨h7.1, fun t ht h2' hL2 => h7.2 t (by omega) h2' (by omega)⟩

private def D315 : Finset ℕ := insert 315 S315p

private lemma d315_mem : ∀ x ∈ D315, 0 < x ∧ x ∣ 315 := by decide
private lemma d315_sum : D315.sum id = 624 := by decide

private lemma gap315_D315 : Gap315G 0 0 D315 624 := by
  refine ⟨d315_sum, ?_⟩
  intro t ht htb htr
  rw [not_badG0_iff] at htb htr
  by_cases hle : t ≤ 309
  · exact repr_insert_no (gap2_S315p.2 t hle
      (fun h => htb (by unfold Bad315; omega))
      (fun h => htb (by unfold Bad315; omega)))
  · have hge : 315 ≤ t := by unfold Bad315 at htb; omega
    have := repr_insert_yes (d := 315) (by decide)
      (gap2_S315p.2 (t - 315) (by omega)
        (fun h => htb (by unfold Bad315; omega))
        (fun h => htr (by unfold Bad315; omega)))
    rwa [show t - 315 + 315 = t by omega] at this

private lemma foldl_insert_mem : ∀ (ds : List ℕ) (S : Finset ℕ) (P : ℕ → Prop),
    (∀ x ∈ S, P x) → (∀ x ∈ ds, P x) →
    ∀ x ∈ ds.foldl (fun acc d => insert d acc) S, P x
  | [], S, _, hS, _, x, hx => hS x hx
  | d :: ds, S, P, hS, hds, x, hx =>
    foldl_insert_mem ds (insert d S) P
      (fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hds y (by simp)
        · exact hS y hyS)
      (fun y hy => hds y (by simp [hy]))
      x hx

private lemma foldl_insert_subset_left : ∀ (ds : List ℕ) (S : Finset ℕ),
    S ⊆ ds.foldl (fun acc d => insert d acc) S
  | [], _ => Finset.Subset.rfl
  | d :: ds, S =>
    (Finset.subset_insert d S).trans (foldl_insert_subset_left ds (insert d S))

private def chain315 : ℕ → List ℕ → Prop
  | _, [] => True
  | L, d :: rest => 316 ≤ d ∧ d + 317 ≤ L ∧ (634 < L - d ∨ ¬ Bad315Sum (L - d)) ∧ chain315 (L + d) rest

private def chain315G : ℕ → List ℕ → Prop
  | _, [] => True
  | L, d :: rest => 1080 ≤ d ∧ d + 2159 ≤ L ∧ chain315G (L + d) rest

private def checkChain315G : ℕ → List ℕ → Bool
  | _, [] => true
  | L, d :: rest => decide (1080 ≤ d ∧ d + 2159 ≤ L) && checkChain315G (L + d) rest

private lemma chain315G_of_bool : ∀ (ds : List ℕ) (L : ℕ),
    checkChain315G L ds = true → chain315G L ds
  | [], _, _ => trivial
  | d :: ds, L, h => by
    simp only [checkChain315G, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, chain315G_of_bool ds (L + d) h.2⟩

private lemma gap315_foldl : ∀ (ds : List ℕ) (S : Finset ℕ) (L : ℕ),
    Gap315G 0 0 S L → ds.Nodup → (∀ d ∈ ds, d ∉ S) → chain315 L ds →
    Gap315G 0 0 (ds.foldl (fun acc d => insert d acc) S) (L + ds.sum)
  | [], S, L, hS, _, _, _ => by simpa using hS
  | d :: ds, S, L, hS, hnd, hdisj, hch => by
    rw [List.nodup_cons] at hnd
    have hstep := gap315_add hS (hdisj d (by simp)) hch.1 hch.2.1 hch.2.2.1
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hSmem
      · exact hnd.1 hx
      · exact hdisj x (by simp [hx]) hSmem
    have h := gap315_foldl ds (insert d S) (L + d) hstep hnd.2 hdisj' hch.2.2.2
    simpa [List.foldl_cons, List.sum_cons, add_assoc] using h

private lemma gap315g_foldl_big : ∀ (g1 g2 : ℕ) (ds : List ℕ) (S : Finset ℕ) (L : ℕ),
    g1 ≤ 696 → g2 ≤ 1079 →
    Gap315G g1 g2 S L → ds.Nodup → (∀ d ∈ ds, d ∉ S) → chain315G L ds →
    Gap315G g1 g2 (ds.foldl (fun acc d => insert d acc) S) (L + ds.sum)
  | _, _, [], S, L, _, _, hS, _, _, _ => by simpa using hS
  | g1, g2, d :: ds, S, L, hg1, hg2, hS, hnd, hdisj, hch => by
    rw [List.nodup_cons] at hnd
    have hstep := gap315g_add hg1 hg2 hS (hdisj d (by simp)) hch.1 hch.2.1
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hSmem
      · exact hnd.1 hx
      · exact hdisj x (by simp [hx]) hSmem
    have h := gap315g_foldl_big g1 g2 ds (insert d S) (L + d) hg1 hg2 hstep hnd.2 hdisj' hch.2.2
    simpa [List.foldl_cons, List.sum_cons, add_assoc] using h

private lemma coprime_315_of_prime {p : ℕ} (hp : p.Prime) (hlo : 311 ≤ p) : p.Coprime 315 := by
  refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
  have hfac : (315 : ℕ) = 3 * (3 * (5 * 7)) := by norm_num
  rw [hfac] at hd
  rcases hp.dvd_mul.mp hd with h | hd
  · exact absurd (Nat.le_of_dvd (by decide) h) (by omega)
  rcases hp.dvd_mul.mp hd with h | hd
  · exact absurd (Nat.le_of_dvd (by decide) h) (by omega)
  rcases hp.dvd_mul.mp hd with h | h
  · exact absurd (Nat.le_of_dvd (by decide) h) (by omega)
  · exact absurd (Nat.le_of_dvd (by decide) h) (by omega)

private lemma not_dvd_315_of_prime {p : ℕ} (hp : p.Prime) (hlo : 311 ≤ p) : ¬ p ∣ 315 :=
  hp.coprime_iff_not_dvd.mp (coprime_315_of_prime hp hlo)

private lemma not_dvd_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q < p) : ¬ p ∣ q :=
  fun hd => by have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega

private lemma gap315g_mul_pow {g1 g2 M L p : ℕ} {S : Finset ℕ}
    (hg1 : g1 = 0 ∨ (660 ≤ g1 ∧ g1 ≤ 696))
    (hg2 : g2 = 0 ∨ (1013 ≤ g2 ∧ g2 ≤ 1079))
    (hS : Gap315G g1 g2 S L) (hS_div : ∀ x ∈ S, x < M ∧ x ∣ M)
    (hp : p.Prime) (hndvd : ¬ p ∣ M) (hp_lo : 317 ≤ p) (hLB : 2317 ≤ L) (hLA : 16 * p + 2500 ≤ L) :
    ∀ k : ℕ, ∃ T : Finset ℕ,
      Gap315G g1 g2 T (L * ∑ j ∈ Finset.range (k + 1), p ^ j) ∧
      (∀ x ∈ T, x < M * p ^ k ∧ x ∣ M * p ^ k)
  | 0 => ⟨S, by simpa using hS, fun x hx => by simpa using hS_div x hx⟩
  | k + 1 => by
    obtain ⟨T, hTg, hTdiv⟩ := gap315g_mul_pow hg1 hg2 hS hS_div hp hndvd hp_lo hLB hLA k
    have hpk_lo : 317 ≤ p ^ (k + 1) := le_trans hp_lo (le_self_pow₀ hp.one_le (by omega))
    have hLT_ge : L * p ^ k ≤ L * ∑ j ∈ Finset.range (k + 1), p ^ j :=
      Nat.mul_le_mul_left L (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    have hLT_big : 16 * p ^ (k + 1) + 2500 ≤ L * ∑ j ∈ Finset.range (k + 1), p ^ j := by
      have h1 : (16 * p + 2500) * p ^ k ≤ L * p ^ k := Nat.mul_le_mul_right _ hLA
      have h2 : 16 * p ^ (k + 1) + 2500 ≤ (16 * p + 2500) * p ^ k := by
        have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have : (16 * p + 2500) * p ^ k = 16 * p ^ (k + 1) + 2500 * p ^ k := by rw [pow_succ]; ring
        rw [this]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2500 hpk1) _
      exact le_trans h2 (le_trans h1 hLT_ge)
    have hdisj : Disjoint T (S.image (· * p ^ (k + 1))) := by
      apply Finset.disjoint_left.mpr
      intro x hxT hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      have hdvd : p ^ (k + 1) ∣ M * p ^ k := (dvd_mul_left _ y).trans (hTdiv _ hxT).2
      have hdvd2 : p * p ^ k ∣ M * p ^ k := by simpa only [pow_succ'] using hdvd
      exact hndvd ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos k)).mp hdvd2)
    have hG := gap315g_add_scaled hg1 hg2 hTg hS hdisj hpk_lo hLB hLT_big
    refine ⟨T ∪ S.image (· * p ^ (k + 1)), ?_, ?_⟩
    · have hsum_eq : L * ∑ j ∈ Finset.range (k + 1), p ^ j + L * p ^ (k + 1) =
          L * ∑ j ∈ Finset.range (k + 2), p ^ j := by
        rw [← mul_add, ← Finset.sum_range_succ (n := k + 1)]
      rwa [hsum_eq] at hG
    · intro x hx
      rcases Finset.mem_union.mp hx with hxT | hxI
      · have ⟨hltT, hdT⟩ := hTdiv x hxT
        refine ⟨lt_of_lt_of_le hltT (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp.pos (Nat.le_succ k))),
          hdT.trans (Nat.mul_dvd_mul_left M (pow_dvd_pow p (Nat.le_succ k)))⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxI
        have ⟨hltS, hdS⟩ := hS_div y hy
        exact ⟨Nat.mul_lt_mul_of_pos_right hltS (pow_pos hp.pos (k + 1)),
          Nat.mul_dvd_mul hdS dvd_rfl⟩

private lemma mul_small_ne {r1 r2 x y : ℕ}
    (hr1 : r1 = 1 ∨ r1 = 3 ∨ r1 = 5 ∨ r1 = 7)
    (hr2 : r2 = 1 ∨ r2 = 3 ∨ r2 = 5 ∨ r2 = 7)
    (hx : x.Prime) (hy : y.Prime) (hxl : 311 ≤ x) (hyl : 311 ≤ y)
    (hne : r1 ≠ r2 ∨ x ≠ y) : r1 * x ≠ r2 * y := by
  intro heq
  have hxd : x ∣ r2 * y := ⟨r1, by linarith⟩
  rcases hx.dvd_mul.mp hxd with h | h
  · have hpos : 0 < r2 := by rcases hr2 with rfl|rfl|rfl|rfl <;> decide
    have hle : x ≤ r2 := Nat.le_of_dvd hpos h
    rcases hr2 with rfl|rfl|rfl|rfl <;> omega
  · have hxy : x = y := (Nat.prime_dvd_prime_iff_eq hx hy).mp h
    subst hxy
    have hr : r1 = r2 := Nat.eq_of_mul_eq_mul_right hx.pos heq
    rcases hne with h' | h' <;> [exact h' hr; exact h' rfl]

private lemma mul_small_ne_d315 {r x k : ℕ}
    (hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) (hx : x.Prime) (hxl : 311 ≤ x)
    (hk : k ∈ ([315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3] : List ℕ)) : r * x ≠ k := by
  intro heq
  have hxd : x ∣ k := ⟨r, by linarith⟩
  have hcop : x.Coprime 315 := coprime_315_of_prime hx hxl
  have hkd : k ∣ 315 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact hx.ne_one (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl (dvd_trans hxd hkd))

private lemma gap315g_boost {g1 g2 m L q a b c : ℕ} {S : Finset ℕ}
    (hg1 : g1 ≤ 696) (hg2 : g2 ≤ 1079)
    (hS : Gap315G g1 g2 S L) (hS_div : ∀ x ∈ S, x ∣ m)
    (hL_ge : 98 * m ≤ 100 * L) (hm_big : 10 ^ 10 ≤ m)
    (hq_pr : q.Prime) (ha_pr : a.Prime) (hb_pr : b.Prime) (hc_pr : c.Prime)
    (hq_lo : 311 ≤ q) (hq_hi : q ≤ 661)
    (ha_lo : 311 ≤ a) (ha_hi : a ≤ 633)
    (hb_lo : 311 ≤ b) (hb_hi : b ≤ 633)
    (hc_lo : 311 ≤ c) (hq_le_c : 0 < c)
    (hq_regime : q ≤ 557 ∨ (a ≤ 383 ∧ b ≤ 383))
    (hneq_qa : q ≠ a) (hneq_qb : q ≠ b) (hneq_qc : q ≠ c)
    (hneq_ab : a ≠ b) (hneq_ac : a ≠ c) (hneq_bc : b ≠ c)
    (hdvd_m : 315 * a * b * c * q ∣ m) :
    ∃ T : Finset ℕ, Gap315G g1 g2 T (T.sum id) ∧
      (∀ x ∈ T, 0 < x ∧ x < q * m ∧ x ∣ q * m) ∧
      98 * (q * m) ≤ 100 * T.sum id := by
  have h315_d : 315 ∣ m := dvd_trans ⟨a * b * c * q, by ring⟩ hdvd_m
  have ha_d : a ∣ m := dvd_trans ⟨315 * b * c * q, by ring⟩ hdvd_m
  have hb_d : b ∣ m := dvd_trans ⟨315 * a * c * q, by ring⟩ hdvd_m
  have hc_d : c ∣ m := dvd_trans ⟨315 * a * b * q, by ring⟩ hdvd_m
  have h3a_d : 3 * a ∣ m := dvd_trans ⟨105 * b * c * q, by ring⟩ hdvd_m
  have h3b_d : 3 * b ∣ m := dvd_trans ⟨105 * a * c * q, by ring⟩ hdvd_m
  have h3c_d : 3 * c ∣ m := dvd_trans ⟨105 * a * b * q, by ring⟩ hdvd_m
  have hq_pos : 0 < q := hq_pr.pos
  have ha_pos : 0 < a := ha_pr.pos
  have hb_pos : 0 < b := hb_pr.pos
  have hc_pos : 0 < c := hc_pr.pos
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm_big
  have not_dvd_m : ∀ (t : ℕ), t ∣ m → q.Coprime t → ¬ q * (m / t) ∣ m := by
    intro t htm hqt hd
    have h2 : q * (m / t) * t ∣ m * t := Nat.mul_dvd_mul_right hd t
    rw [show q * (m / t) * t = q * ((m / t) * t) by ring, Nat.div_mul_cancel htm] at h2
    have h3 : q ∣ t := (Nat.mul_dvd_mul_iff_left hm_pos).mp (by simpa only [mul_comm] using h2)
    exact hq_pr.ne_one (Nat.eq_one_of_dvd_coprimes hqt dvd_rfl h3)
  let ts : List ℕ :=
    [3 * a, 3 * b, 3 * c, 5 * a, 5 * b, 7 * a, 7 * b, c, b, a,
     315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3]
  have hq315 : q.Coprime 315 := coprime_315_of_prime hq_pr hq_lo
  have hq_cop_div : ∀ k : ℕ, k ∣ 315 → q.Coprime k := fun k hk => hq315.coprime_dvd_right hk
  have hts_info : ∀ t ∈ ts, 1 < t ∧ t ∣ m ∧ q.Coprime t := by
    have hqa : q.Coprime a := (Nat.coprime_primes hq_pr ha_pr).mpr hneq_qa
    have hqb : q.Coprime b := (Nat.coprime_primes hq_pr hb_pr).mpr hneq_qb
    have hqc : q.Coprime c := (Nat.coprime_primes hq_pr hc_pr).mpr hneq_qc
    intro t ht; dsimp [ts] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by omega, h3a_d, (hq_cop_div 3 (by decide)).mul_right hqa⟩
    · exact ⟨by omega, h3b_d, (hq_cop_div 3 (by decide)).mul_right hqb⟩
    · exact ⟨by omega, h3c_d, (hq_cop_div 3 (by decide)).mul_right hqc⟩
    · exact ⟨by omega, dvd_trans ⟨63 * b * c * q, by ring⟩ hdvd_m, (hq_cop_div 5 (by decide)).mul_right hqa⟩
    · exact ⟨by omega, dvd_trans ⟨63 * a * c * q, by ring⟩ hdvd_m, (hq_cop_div 5 (by decide)).mul_right hqb⟩
    · exact ⟨by omega, dvd_trans ⟨45 * b * c * q, by ring⟩ hdvd_m, (hq_cop_div 7 (by decide)).mul_right hqa⟩
    · exact ⟨by omega, dvd_trans ⟨45 * a * c * q, by ring⟩ hdvd_m, (hq_cop_div 7 (by decide)).mul_right hqb⟩
    · exact ⟨by omega, hc_d, hqc⟩
    · exact ⟨by omega, hb_d, hqb⟩
    · exact ⟨by omega, ha_d, hqa⟩
    · exact ⟨by decide, h315_d, hq315⟩
    · exact ⟨by decide, dvd_trans ⟨3, by ring⟩ h315_d, hq_cop_div 105 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨5, by ring⟩ h315_d, hq_cop_div 63 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨7, by ring⟩ h315_d, hq_cop_div 45 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨9, by ring⟩ h315_d, hq_cop_div 35 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨15, by ring⟩ h315_d, hq_cop_div 21 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨21, by ring⟩ h315_d, hq_cop_div 15 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨35, by ring⟩ h315_d, hq_cop_div 9 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨45, by ring⟩ h315_d, hq_cop_div 7 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨63, by ring⟩ h315_d, hq_cop_div 5 (by decide)⟩
    · exact ⟨by decide, dvd_trans ⟨105, by ring⟩ h315_d, hq_cop_div 3 (by decide)⟩
  have hts_nodup : ts.Nodup := by
    have h_ab : ∀ r1 r2, (r1 = 1 ∨ r1 = 3 ∨ r1 = 5 ∨ r1 = 7) → (r2 = 1 ∨ r2 = 3 ∨ r2 = 5 ∨ r2 = 7) → r1 * a ≠ r2 * b :=
      fun r1 r2 h1 h2 => mul_small_ne h1 h2 ha_pr hb_pr ha_lo hb_lo (Or.inr hneq_ab)
    have h_ac : ∀ r1 r2, (r1 = 1 ∨ r1 = 3 ∨ r1 = 5 ∨ r1 = 7) → (r2 = 1 ∨ r2 = 3 ∨ r2 = 5 ∨ r2 = 7) → r1 * a ≠ r2 * c :=
      fun r1 r2 h1 h2 => mul_small_ne h1 h2 ha_pr hc_pr ha_lo hc_lo (Or.inr hneq_ac)
    have h_bc : ∀ r1 r2, (r1 = 1 ∨ r1 = 3 ∨ r1 = 5 ∨ r1 = 7) → (r2 = 1 ∨ r2 = 3 ∨ r2 = 5 ∨ r2 = 7) → r1 * b ≠ r2 * c :=
      fun r1 r2 h1 h2 => mul_small_ne h1 h2 hb_pr hc_pr hb_lo hc_lo (Or.inr hneq_bc)
    have h_aa : ∀ r1 r2, (r1 = 1 ∨ r1 = 3 ∨ r1 = 5 ∨ r1 = 7) → (r2 = 1 ∨ r2 = 3 ∨ r2 = 5 ∨ r2 = 7) → r1 ≠ r2 → r1 * a ≠ r2 * a :=
      fun r1 r2 h1 h2 hne => mul_small_ne h1 h2 ha_pr ha_pr ha_lo ha_lo (Or.inl hne)
    have h_bb : ∀ r1 r2, (r1 = 1 ∨ r1 = 3 ∨ r1 = 5 ∨ r1 = 7) → (r2 = 1 ∨ r2 = 3 ∨ r2 = 5 ∨ r2 = 7) → r1 ≠ r2 → r1 * b ≠ r2 * b :=
      fun r1 r2 h1 h2 hne => mul_small_ne h1 h2 hb_pr hb_pr hb_lo hb_lo (Or.inl hne)
    have h_cc : ∀ r1 r2, (r1 = 1 ∨ r1 = 3 ∨ r1 = 5 ∨ r1 = 7) → (r2 = 1 ∨ r2 = 3 ∨ r2 = 5 ∨ r2 = 7) → r1 ≠ r2 → r1 * c ≠ r2 * c :=
      fun r1 r2 h1 h2 hne => mul_small_ne h1 h2 hc_pr hc_pr hc_lo hc_lo (Or.inl hne)
    dsimp [ts]
    have htail_nd : ([315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3] : List ℕ).Nodup := by decide
    have hmem_tail : ∀ x : ℕ, x.Prime → 311 ≤ x → ∀ r : ℕ, (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) →
        ∀ k ∈ ([315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3] : List ℕ), r * x ≠ k :=
      fun x hx hxl r hr k hk => mul_small_ne_d315 hr hx hxl hk
    have hm1 : ∀ x : ℕ, x.Prime → 311 ≤ x →
        x ∉ ([315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3] : List ℕ) :=
      fun x hx hxl hm => hmem_tail x hx hxl 1 (Or.inl rfl) x hm (by rw [one_mul])
    have hm_r : ∀ x : ℕ, x.Prime → 311 ≤ x → ∀ r : ℕ, (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) →
        r * x ∉ ([315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3] : List ℕ) :=
      fun x hx hxl r hr hm => hmem_tail x hx hxl r hr (r * x) hm rfl
    have step : ∀ (v : ℕ) (xs : List ℕ), v ∉ xs → xs.Nodup → (v :: xs).Nodup :=
      fun _ _ h1 h2 => List.nodup_cons.mpr ⟨h1, h2⟩
    have nm : ∀ (v y : ℕ) (xs : List ℕ), v ≠ y → v ∉ xs → v ∉ y :: xs :=
      fun _ _ _ h1 h2 hm => (List.mem_cons.mp hm).elim h1 h2
    apply step
    · refine nm _ _ _ (h_ab 3 3 (by simp) (by simp)) (nm _ _ _ (h_ac 3 3 (by simp) (by simp)) ?_)
      refine nm _ _ _ (h_aa 3 5 (by simp) (by simp) (by decide)) (nm _ _ _ (h_ab 3 5 (by simp) (by simp)) ?_)
      refine nm _ _ _ (h_aa 3 7 (by simp) (by simp) (by decide)) (nm _ _ _ (h_ab 3 7 (by simp) (by simp)) ?_)
      refine nm _ _ _ (by simpa using h_ac 3 1 (by simp) (by simp)) (nm _ _ _ (by simpa using h_ab 3 1 (by simp) (by simp)) ?_)
      exact nm _ _ _ (by simpa using h_aa 3 1 (by simp) (by simp) (by decide)) (hm_r a ha_pr ha_lo 3 (Or.inr (Or.inl rfl)))
    apply step
    · refine nm _ _ _ (h_bc 3 3 (by simp) (by simp)) (nm _ _ _ (h_ab 5 3 (by simp) (by simp)).symm ?_)
      refine nm _ _ _ (h_bb 3 5 (by simp) (by simp) (by decide)) (nm _ _ _ (h_ab 7 3 (by simp) (by simp)).symm ?_)
      refine nm _ _ _ (h_bb 3 7 (by simp) (by simp) (by decide)) (nm _ _ _ (by simpa using h_bc 3 1 (by simp) (by simp)) ?_)
      refine nm _ _ _ (by simpa using h_bb 3 1 (by simp) (by simp) (by decide)) ?_
      exact nm _ _ _ (by simpa using (h_ab 1 3 (by simp) (by simp)).symm) (hm_r b hb_pr hb_lo 3 (Or.inr (Or.inl rfl)))
    apply step
    · refine nm _ _ _ (h_ac 5 3 (by simp) (by simp)).symm (nm _ _ _ (h_bc 5 3 (by simp) (by simp)).symm ?_)
      refine nm _ _ _ (h_ac 7 3 (by simp) (by simp)).symm (nm _ _ _ (h_bc 7 3 (by simp) (by simp)).symm ?_)
      refine nm _ _ _ (by simpa using h_cc 3 1 (by simp) (by simp) (by decide)) (nm _ _ _ (by simpa using (h_bc 1 3 (by simp) (by simp)).symm) ?_)
      exact nm _ _ _ (by simpa using (h_ac 1 3 (by simp) (by simp)).symm) (hm_r c hc_pr hc_lo 3 (Or.inr (Or.inl rfl)))
    apply step
    · refine nm _ _ _ (h_ab 5 5 (by simp) (by simp)) (nm _ _ _ (h_aa 5 7 (by simp) (by simp) (by decide)) ?_)
      refine nm _ _ _ (h_ab 5 7 (by simp) (by simp)) (nm _ _ _ (by simpa using h_ac 5 1 (by simp) (by simp)) ?_)
      refine nm _ _ _ (by simpa using h_ab 5 1 (by simp) (by simp)) ?_
      exact nm _ _ _ (by simpa using h_aa 5 1 (by simp) (by simp) (by decide)) (hm_r a ha_pr ha_lo 5 (Or.inr (Or.inr (Or.inl rfl))))
    apply step
    · refine nm _ _ _ (h_ab 7 5 (by simp) (by simp)).symm (nm _ _ _ (h_bb 5 7 (by simp) (by simp) (by decide)) ?_)
      refine nm _ _ _ (by simpa using h_bc 5 1 (by simp) (by simp)) (nm _ _ _ (by simpa using h_bb 5 1 (by simp) (by simp) (by decide)) ?_)
      exact nm _ _ _ (by simpa using (h_ab 1 5 (by simp) (by simp)).symm) (hm_r b hb_pr hb_lo 5 (Or.inr (Or.inr (Or.inl rfl))))
    apply step
    · refine nm _ _ _ (h_ab 7 7 (by simp) (by simp)) (nm _ _ _ (by simpa using h_ac 7 1 (by simp) (by simp)) ?_)
      refine nm _ _ _ (by simpa using h_ab 7 1 (by simp) (by simp)) ?_
      exact nm _ _ _ (by simpa using h_aa 7 1 (by simp) (by simp) (by decide)) (hm_r a ha_pr ha_lo 7 (Or.inr (Or.inr (Or.inr rfl))))
    apply step
    · refine nm _ _ _ (by simpa using h_bc 7 1 (by simp) (by simp)) (nm _ _ _ (by simpa using h_bb 7 1 (by simp) (by simp) (by decide)) ?_)
      exact nm _ _ _ (by simpa using (h_ab 1 7 (by simp) (by simp)).symm) (hm_r b hb_pr hb_lo 7 (Or.inr (Or.inr (Or.inr rfl))))
    apply step
    · exact nm _ _ _ hneq_bc.symm (nm _ _ _ hneq_ac.symm (hm1 c hc_pr hc_lo))
    apply step
    · exact nm _ _ _ hneq_ab.symm (hm1 b hb_pr hb_lo)
    exact step _ _ (hm1 a ha_pr ha_lo) htail_nd
  let ds : List ℕ := ts.map (fun t => q * (m / t))
  have hds_nodup : ds.Nodup := by
    apply List.Nodup.map_on _ hts_nodup
    intro t1 ht1 t2 ht2 heq
    have hd1 := (hts_info t1 ht1).2.1
    have hd2 := (hts_info t2 ht2).2.1
    have hq_eq : m / t1 = m / t2 := Nat.eq_of_mul_eq_mul_left hq_pos heq
    have ht1_pos : 0 < t1 := lt_trans (by decide) (hts_info t1 ht1).1
    have hmt1 : m / t1 * t1 = m := Nat.div_mul_cancel hd1
    have hmt2 : m / t2 * t2 = m := Nat.div_mul_cancel hd2
    have hm1_pos : 0 < m / t1 := Nat.div_pos (Nat.le_of_dvd hm_pos hd1) ht1_pos
    rw [hq_eq] at hm1_pos hmt1
    exact Nat.eq_of_mul_eq_mul_left hm1_pos (hmt1.trans hmt2.symm)
  have hds_not_S : ∀ d ∈ ds, d ∉ S := by
    intro d hd hSmem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
    exact not_dvd_m t (hts_info t ht).2.1 (hts_info t ht).2.2 (hS_div _ hSmem)
  have hds_prop : ∀ d ∈ ds, 0 < d ∧ d < q * m ∧ d ∣ q * m := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
    have hi := hts_info t ht
    have ht_pos : 0 < t := lt_trans (by decide) hi.1
    have hmt_pos : 0 < m / t := Nat.div_pos (Nat.le_of_dvd hm_pos hi.2.1) ht_pos
    refine ⟨Nat.mul_pos hq_pos hmt_pos, ?_, Nat.mul_dvd_mul_left q (Nat.div_dvd_of_dvd hi.2.1)⟩
    calc q * (m / t) < q * (t * (m / t)) :=
          Nat.mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hmt_pos hi.1) hq_pos
      _ = q * m := by rw [Nat.mul_div_cancel' hi.2.1]
  have hd_ge_1080 : ∀ t ∈ ts, 1080 ≤ q * (m / t) := by
    intro t ht
    have hi := hts_info t ht
    have hdiv_ge : m / t * t = m := Nat.div_mul_cancel hi.2.1
    by_cases htc : t = 3 * c
    · subst htc
      have h2 : 105 * a * b * q * (3 * c) ≤ m := by
        rw [show 105 * a * b * q * (3 * c) = 315 * a * b * c * q by ring]
        exact Nat.le_of_dvd hm_pos hdvd_m
      have h1 : 105 ≤ m / (3 * c) :=
        le_trans (by
            calc 105 = 105 * 1 * 1 * 1 := by ring
              _ ≤ 105 * a * b * q := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 105 (by omega)) (by omega)) (by omega))
          (Nat.le_of_mul_le_mul_right (by rwa [hdiv_ge]) (by omega))
      exact le_trans (by decide : 1080 ≤ 311 * 105) (Nat.mul_le_mul hq_lo h1)
    · by_cases htc1 : t = c
      · rw [htc1] at hdiv_ge ⊢
        have h2 : 315 * a * b * q * c ≤ m := by
          rw [show 315 * a * b * q * c = 315 * a * b * c * q by ring]
          exact Nat.le_of_dvd hm_pos hdvd_m
        have h1 : 315 ≤ m / c :=
          le_trans (by
              calc 315 = 315 * 1 * 1 * 1 := by ring
                _ ≤ 315 * a * b * q := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 (by omega)) (by omega)) (by omega))
            (Nat.le_of_mul_le_mul_right (by rwa [hdiv_ge]) hc_pos)
        exact le_trans (by decide : 1080 ≤ 311 * 315) (Nat.mul_le_mul hq_lo h1)
      · have ht_le : t ≤ 4500 := by
          dsimp [ts] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
            rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · omega
          · omega
          · exact absurd rfl htc
          · omega
          · omega
          · omega
          · omega
          · exact absurd rfl htc1
          · omega
          · omega
          all_goals decide
        have h1 : 4 ≤ m / t :=
          Nat.le_of_mul_le_mul_right (by rw [hdiv_ge]; omega) (lt_trans (by decide) hi.1)
        exact le_trans (by decide : 1080 ≤ 311 * 4) (Nat.mul_le_mul hq_lo h1)
  have hmul_div : ∀ (t : ℕ), t ∣ m → q * (m / t) * t = q * m := fun t htm => by
    rw [mul_assoc, Nat.div_mul_cancel htm]
  let f : ℕ → ℕ := fun t => q * (m / t)
  have hf_le : ∀ (t u v : ℕ), t ∣ m → (u * f t ≤ v * m ↔ u * q ≤ v * t) := by
    intro t u v htm
    have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htm hm_pos
    constructor <;> intro h
    · have : t * (u * f t) ≤ t * (v * m) := Nat.mul_le_mul_left t h
      have hL : t * (u * f t) = m * (u * q) := by
        calc t * (u * f t) = u * (f t * t) := by ring
          _ = u * (q * m) := by rw [hmul_div t htm]
          _ = m * (u * q) := by ring
      have hR : t * (v * m) = m * (v * t) := by ring
      exact Nat.le_of_mul_le_mul_left (by rwa [hL, hR] at this) hm_pos
    · have h1 : m * (u * q) ≤ m * (v * t) := Nat.mul_le_mul_left m h
      have hL : t * (u * f t) = m * (u * q) := by
        calc t * (u * f t) = u * (f t * t) := by ring
          _ = u * (q * m) := by rw [hmul_div t htm]
          _ = m * (u * q) := by ring
      have hR : t * (v * m) = m * (v * t) := by ring
      exact Nat.le_of_mul_le_mul_left (by rwa [← hL, ← hR] at h1) ht_pos
  have hf_eq_m : ∀ (t : ℕ), t ∣ m → t * f t = q * m := fun t htm => by
    rw [mul_comm, hmul_div t htm]
  have hslack : 2159 * 1000 ≤ m := by omega
  have step_bound : ∀ (Scur t : ℕ) (rest : List ℕ), t ∈ ts →
      (1000 * f t + m ≤ 1000 * Scur) → chain315G (Scur + f t) rest → chain315G Scur (f t :: rest) := by
    intro Scur t _ ht h hrest
    refine ⟨hd_ge_1080 t ht, ?_, hrest⟩
    exact Nat.le_of_mul_le_mul_left (by linarith only [h, hslack] : 1000 * (f t + 2159) ≤ 1000 * Scur) (by decide)
  have hq_div_m : ∀ (t u v : ℕ), t ∈ ts → u * q ≤ v * t → u * f t ≤ v * m := fun t u v ht h =>
    (hf_le t u v (hts_info t ht).2.1).mpr h
  have hf3a : 3 * f (3 * a) = f a := Nat.eq_of_mul_eq_mul_left ha_pos (by
    linarith only [hf_eq_m (3 * a) h3a_d, hf_eq_m a ha_d])
  have hf5a : 5 * f (5 * a) = f a := Nat.eq_of_mul_eq_mul_left ha_pos (by
    linarith only [hf_eq_m (5 * a) (dvd_trans ⟨63 * b * c * q, by ring⟩ hdvd_m), hf_eq_m a ha_d])
  have hf7a : 7 * f (7 * a) = f a := Nat.eq_of_mul_eq_mul_left ha_pos (by
    linarith only [hf_eq_m (7 * a) (dvd_trans ⟨45 * b * c * q, by ring⟩ hdvd_m), hf_eq_m a ha_d])
  have hf3b : 3 * f (3 * b) = f b := Nat.eq_of_mul_eq_mul_left hb_pos (by
    linarith only [hf_eq_m (3 * b) h3b_d, hf_eq_m b hb_d])
  have hf5b : 5 * f (5 * b) = f b := Nat.eq_of_mul_eq_mul_left hb_pos (by
    linarith only [hf_eq_m (5 * b) (dvd_trans ⟨63 * a * c * q, by ring⟩ hdvd_m), hf_eq_m b hb_d])
  have hf7b : 7 * f (7 * b) = f b := Nat.eq_of_mul_eq_mul_left hb_pos (by
    linarith only [hf_eq_m (7 * b) (dvd_trans ⟨45 * a * c * q, by ring⟩ hdvd_m), hf_eq_m b hb_d])
  have hf3c : 3 * f (3 * c) = f c := Nat.eq_of_mul_eq_mul_left hc_pos (by
    linarith only [hf_eq_m (3 * c) h3c_d, hf_eq_m c hc_d])
  have hf315 : 315 * f 315 = q * m := hf_eq_m 315 h315_d
  have hfk : ∀ (k : ℕ), k ∣ 315 → f (315 / k) = k * f 315 := by
    intro k hk
    have h1 : (315 / k) * f (315 / k) = q * m := hf_eq_m (315 / k) (dvd_trans (Nat.div_dvd_of_dvd hk) h315_d)
    have hpos : 0 < 315 / k := Nat.div_pos (Nat.le_of_dvd (by decide) hk) (Nat.pos_of_dvd_of_pos hk (by decide))
    have h2 : (315 / k) * (k * f 315) = q * m := by
      calc (315 / k) * (k * f 315) = (315 / k * k) * f 315 := by ring
        _ = 315 * f 315 := by rw [Nat.div_mul_cancel hk]
        _ = q * m := hf315
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  have hchain : chain315G L ds := by
    have hfab_sum : 105 * (f (3 * a) + f (5 * a) + f (7 * a)) = 71 * f a := by linarith only [hf3a, hf5a, hf7a]
    have hfbb_sum : 105 * (f (3 * b) + f (5 * b) + f (7 * b)) = 71 * f b := by linarith only [hf3b, hf5b, hf7b]
    have hfa_ub : 311 * f a ≤ 661 * m := hq_div_m a 311 661 (by simp [ts]) (by linarith only [hq_hi, ha_lo])
    have hfb_ub : 311 * f b ≤ 661 * m := hq_div_m b 311 661 (by simp [ts]) (by linarith only [hq_hi, hb_lo])
    have hfc_ub : 311 * f c ≤ 661 * m := hq_div_m c 311 661 (by simp [ts]) (by linarith only [hq_hi, hc_lo])
    have hf315_lb : 311 * m ≤ 315 * f 315 := by
      have := Nat.mul_le_mul_right m hq_lo; linarith only [this, hf315]
    have hf315_ub : 315 * f 315 ≤ 661 * m := by
      have := Nat.mul_le_mul_right m hq_hi; linarith only [this, hf315]
    have hsum_ab : 622 * m ≤ 633 * (f a + f b) := by
      have h1 : 311 * a ≤ 633 * q := by linarith only [ha_hi, hq_lo]
      have h2 : 311 * b ≤ 633 * q := by linarith only [hb_hi, hq_lo]
      have ha1 : 311 * m ≤ 633 * f a := Nat.le_of_mul_le_mul_left (by
        have ha' : a * f a = q * m := hf_eq_m a ha_d
        have := Nat.mul_le_mul_left m h1; linarith only [this, ha']) ha_pos
      have hb1 : 311 * m ≤ 633 * f b := Nat.le_of_mul_le_mul_left (by
        have hb' : b * f b = q * m := hf_eq_m b hb_d
        have := Nat.mul_le_mul_left m h2; linarith only [this, hb']) hb_pos
      linarith only [ha1, hb1]
    have hfa_lb_315 : 315 * f 315 ≤ 633 * f a := by
      linarith only [hf315, hf_eq_m a ha_d, Nat.mul_le_mul_right (f a) ha_hi]
    have hfb_lb_315 : 315 * f 315 ≤ 633 * f b := by
      linarith only [hf315, hf_eq_m b hb_d, Nat.mul_le_mul_right (f b) hb_hi]
    have hS10_ge : 1000 * f 105 + m ≤
        1000 * (L + f (3 * a) + f (3 * b) + f (3 * c) + f (5 * a) + f (5 * b) + f (7 * a) + f (7 * b) + f c + f b + f a + f 315) := by
      rw [show (105 : ℕ) = 315 / 3 by decide, hfk 3 (by decide)]
      rcases hq_regime with hq557 | ⟨ha383, hb383⟩
      · have hu557 : 315 * f 315 ≤ 557 * m := by
          have := Nat.mul_le_mul_right m hq557; linarith only [this, hf315]
        linarith only [hL_ge, hfab_sum, hfbb_sum, hfa_lb_315, hfb_lb_315, hu557]
      · have ha' : 315 * f 315 ≤ 383 * f a := by
          linarith only [hf315, hf_eq_m a ha_d, Nat.mul_le_mul_right (f a) ha383]
        have hb' : 315 * f 315 ≤ 383 * f b := by
          linarith only [hf315, hf_eq_m b hb_d, Nat.mul_le_mul_right (f b) hb383]
        linarith only [hL_ge, hfab_sum, hfbb_sum, ha', hb', hf315_ub]
    have hf315_vs_S10 : 1000 * f 315 + m ≤
        1000 * (L + f (3 * a) + f (3 * b) + f (3 * c) + f (5 * a) + f (5 * b) + f (7 * a) + f (7 * b) + f c + f b + f a) := by
      rcases hq_regime with hq557 | ⟨ha383, hb383⟩
      · have hu557 : 315 * f 315 ≤ 557 * m := by
          have := Nat.mul_le_mul_right m hq557; linarith only [this, hf315]
        linarith only [hL_ge, hfab_sum, hfbb_sum, hfa_lb_315, hfb_lb_315, hu557]
      · have ha' : 315 * f 315 ≤ 383 * f a := by
          linarith only [hf315, hf_eq_m a ha_d, Nat.mul_le_mul_right (f a) ha383]
        have hb' : 315 * f 315 ≤ 383 * f b := by
          linarith only [hf315, hf_eq_m b hb_d, Nat.mul_le_mul_right (f b) hb383]
        linarith only [hL_ge, hfab_sum, hfbb_sum, ha', hb', hf315_ub]
    have hS12 : 5000 * f 315 + m ≤
        1000 * (L + f (3 * a) + f (3 * b) + f (3 * c) + f (5 * a) + f (5 * b) + f (7 * a) + f (7 * b) + f c + f b + f a + f 315 + f 105) := by
      rw [show (105 : ℕ) = 315 / 3 by decide, hfk 3 (by decide)]
      linarith only [hf315_vs_S10]
    have hS12_5 : 5 * f 315 ≤
        L + f (3 * a) + f (3 * b) + f (3 * c) + f (5 * a) + f (5 * b) + f (7 * a) + f (7 * b) + f c + f b + f a + f 315 + f 105 := by
      linarith only [hS12]
    have hf315_big : m ≤ 1000 * f 315 := by linarith only [hf315_lb]
    dsimp [ds, ts]
    simp only [List.map_cons, List.map_nil]
    apply step_bound _ (3 * a) _ (by simp [ts]) (by linarith only [hL_ge, hf3a, hfa_ub])
    apply step_bound _ (3 * b) _ (by simp [ts]) (by linarith only [hL_ge, hf3b, hfb_ub])
    apply step_bound _ (3 * c) _ (by simp [ts]) (by linarith only [hL_ge, hf3c, hfc_ub])
    apply step_bound _ (5 * a) _ (by simp [ts]) (by linarith only [hL_ge, hf5a, hfa_ub])
    apply step_bound _ (5 * b) _ (by simp [ts]) (by linarith only [hL_ge, hf5b, hfb_ub])
    apply step_bound _ (7 * a) _ (by simp [ts]) (by linarith only [hL_ge, hf7a, hfa_ub])
    apply step_bound _ (7 * b) _ (by simp [ts]) (by linarith only [hL_ge, hf7b, hfb_ub])
    apply step_bound _ c _ (by simp [ts]) (by linarith only [hL_ge, hfc_ub, hf3c, hfab_sum, hfbb_sum, hsum_ab])
    apply step_bound _ b _ (by simp [ts]) (by linarith only [hL_ge, hfb_ub, hfbb_sum])
    apply step_bound _ a _ (by simp [ts]) (by linarith only [hL_ge, hfa_ub, hfab_sum])
    apply step_bound _ 315 _ (by simp [ts]) hf315_vs_S10
    apply step_bound _ 105 _ (by simp [ts]) hS10_ge
    have hk_tail : ∀ Scur : ℕ, 5000 * f 315 + m ≤ 1000 * Scur →
        chain315G Scur [f 63, f 45, f 35, f 21, f 15, f 9, f 7, f 5, f 3] := by
      intro Scur hSc
      have e5 : f 63 = 5 * f 315 := by rw [show (63 : ℕ) = 315 / 5 by decide, hfk 5 (by decide)]
      have e7 : f 45 = 7 * f 315 := by rw [show (45 : ℕ) = 315 / 7 by decide, hfk 7 (by decide)]
      have e9 : f 35 = 9 * f 315 := by rw [show (35 : ℕ) = 315 / 9 by decide, hfk 9 (by decide)]
      have e15 : f 21 = 15 * f 315 := by rw [show (21 : ℕ) = 315 / 15 by decide, hfk 15 (by decide)]
      have e21 : f 15 = 21 * f 315 := by rw [show (15 : ℕ) = 315 / 21 by decide, hfk 21 (by decide)]
      have e35 : f 9 = 35 * f 315 := by rw [show (9 : ℕ) = 315 / 35 by decide, hfk 35 (by decide)]
      have e45 : f 7 = 45 * f 315 := by rw [show (7 : ℕ) = 315 / 45 by decide, hfk 45 (by decide)]
      have e63 : f 5 = 63 * f 315 := by rw [show (5 : ℕ) = 315 / 63 by decide, hfk 63 (by decide)]
      have e105 : f 3 = 105 * f 315 := by rw [show (3 : ℕ) = 315 / 105 by decide, hfk 105 (by decide)]
      apply step_bound _ 63 _ (by simp [ts]) (by rw [e5]; linarith only [hSc])
      apply step_bound _ 45 _ (by simp [ts]) (by rw [e5, e7]; linarith only [hSc])
      apply step_bound _ 35 _ (by simp [ts]) (by rw [e5, e7, e9]; linarith only [hSc])
      apply step_bound _ 21 _ (by simp [ts]) (by rw [e5, e7, e9, e15]; linarith only [hSc])
      apply step_bound _ 15 _ (by simp [ts]) (by rw [e5, e7, e9, e15, e21]; linarith only [hSc])
      apply step_bound _ 9 _ (by simp [ts]) (by rw [e5, e7, e9, e15, e21, e35]; linarith only [hSc])
      apply step_bound _ 7 _ (by simp [ts]) (by rw [e5, e7, e9, e15, e21, e35, e45]; linarith only [hSc])
      apply step_bound _ 5 _ (by simp [ts]) (by rw [e5, e7, e9, e15, e21, e35, e45, e63]; linarith only [hSc])
      apply step_bound _ 3 _ (by simp [ts]) (by rw [e5, e7, e9, e15, e21, e35, e45, e63, e105]; linarith only [hSc])
      exact trivial
    exact hk_tail _ (by linarith only [hS12])
  have hG := gap315g_foldl_big g1 g2 ds S L hg1 hg2 hS hds_nodup hds_not_S hchain
  let T : Finset ℕ := ds.foldl (fun acc d => insert d acc) S
  have hT_mem : ∀ x ∈ T, 0 < x ∧ x < q * m ∧ x ∣ q * m := by
    refine foldl_insert_mem ds S (fun x => 0 < x ∧ x < q * m ∧ x ∣ q * m) ?_ ?_
    · intro x hx
      have hd := hS_div x hx
      exact ⟨Nat.pos_of_dvd_of_pos hd hm_pos,
        lt_of_le_of_lt (Nat.le_of_dvd hm_pos hd) (lt_mul_of_one_lt_left hm_pos hq_pr.one_lt),
        dvd_trans hd (dvd_mul_left m q)⟩
    · exact hds_prop
  have hsum_eq : T.sum id = L + ds.sum := hG.1
  have hsum_ge : 98 * (q * m) ≤ 100 * (L + ds.sum) := by
    have hds_ge : 309 * f 315 ≤ ds.sum := by
      change 309 * f 315 ≤ f (3 * a) + (f (3 * b) + (f (3 * c) + (f (5 * a) + (f (5 * b) + (f (7 * a) + (f (7 * b) + (f c + (f b + (f a + (f 315 + (f 105 + (f 63 + (f 45 + (f 35 + (f 21 + (f 15 + (f 9 + (f 7 + (f 5 + (f 3 + 0))))))))))))))))))))
      rw [show (105 : ℕ) = 315 / 3 by decide, hfk 3 (by decide),
          show (63 : ℕ) = 315 / 5 by decide, hfk 5 (by decide),
          show (45 : ℕ) = 315 / 7 by decide, hfk 7 (by decide),
          show (35 : ℕ) = 315 / 9 by decide, hfk 9 (by decide),
          show (21 : ℕ) = 315 / 15 by decide, hfk 15 (by decide),
          show (15 : ℕ) = 315 / 21 by decide, hfk 21 (by decide),
          show (9 : ℕ) = 315 / 35 by decide, hfk 35 (by decide),
          show (7 : ℕ) = 315 / 45 by decide, hfk 45 (by decide),
          show (5 : ℕ) = 315 / 63 by decide, hfk 63 (by decide),
          show (3 : ℕ) = 315 / 105 by decide, hfk 105 (by decide)]
      linarith only []
    have h309 : 309 * (q * m) = 315 * (309 * f 315) := by linarith only [hf315]
    have h2 : 315 * (98 * (q * m)) ≤ 315 * (100 * (309 * f 315)) := by
      have := Nat.mul_le_mul_right (q * m) (by decide : 98 * 315 ≤ 100 * 309)
      linarith only [this, h309]
    have h1 : 98 * (q * m) ≤ 100 * (309 * f 315) := Nat.le_of_mul_le_mul_left h2 (by decide)
    omega
  exact ⟨T, by rwa [← hsum_eq] at hG, hT_mem, by rwa [hsum_eq]⟩

private lemma gap315g_boost_pow {g1 g2 q a b c : ℕ}
    (hg1 : g1 ≤ 696) (hg2 : g2 ≤ 1079)
    (hq_pr : q.Prime) (ha_pr : a.Prime) (hb_pr : b.Prime) (hc_pr : c.Prime)
    (hq_lo : 311 ≤ q) (hq_hi : q ≤ 661)
    (ha_lo : 311 ≤ a) (ha_hi : a ≤ 633)
    (hb_lo : 311 ≤ b) (hb_hi : b ≤ 633)
    (hc_lo : 311 ≤ c) (hq_le_c : 0 < c)
    (hq_regime : q ≤ 557 ∨ (a ≤ 383 ∧ b ≤ 383))
    (hneq_qa : q ≠ a) (hneq_qb : q ≠ b) (hneq_qc : q ≠ c)
    (hneq_ab : a ≠ b) (hneq_ac : a ≠ c) (hneq_bc : b ≠ c) :
    ∀ (k m L : ℕ) (S : Finset ℕ),
      Gap315G g1 g2 S L → (∀ x ∈ S, x < m ∧ x ∣ m) → 98 * m ≤ 100 * L → 10 ^ 10 ≤ m →
      315 * a * b * c * q ∣ m →
      ∃ T : Finset ℕ, Gap315G g1 g2 T (T.sum id) ∧
        (∀ x ∈ T, 0 < x ∧ x < q ^ k * m ∧ x ∣ q ^ k * m) ∧
        98 * (q ^ k * m) ≤ 100 * T.sum id
  | 0, m, L, S, hS, hS_div, hL_ge, hm_big, _ =>
    ⟨S, by rwa [← hS.1] at hS,
      fun x hx => by
        have ⟨hlt, hd⟩ := hS_div x hx
        exact ⟨Nat.pos_of_dvd_of_pos hd (lt_of_lt_of_le (by norm_num) hm_big),
          by rw [pow_zero, one_mul]; exact hlt, by rw [pow_zero, one_mul]; exact hd⟩,
      by rw [pow_zero, one_mul, hS.1]; exact hL_ge⟩
  | k + 1, m, L, S, hS, hS_div, hL_ge, hm_big, hdvd_m => by
    obtain ⟨T1, hT1_gap, hT1_mem, hT1_ge⟩ :=
      gap315g_boost hg1 hg2 hS (fun x hx => (hS_div x hx).2) hL_ge hm_big hq_pr ha_pr hb_pr hc_pr
        hq_lo hq_hi ha_lo ha_hi hb_lo hb_hi hc_lo hq_le_c hq_regime
        hneq_qa hneq_qb hneq_qc hneq_ab hneq_ac hneq_bc hdvd_m
    have hqm_big : 10 ^ 10 ≤ q * m := le_trans hm_big (Nat.le_mul_of_pos_left m hq_pr.pos)
    obtain ⟨T2, hT2_gap, hT2_mem, hT2_ge⟩ :=
      gap315g_boost_pow hg1 hg2 hq_pr ha_pr hb_pr hc_pr
        hq_lo hq_hi ha_lo ha_hi hb_lo hb_hi hc_lo hq_le_c hq_regime
        hneq_qa hneq_qb hneq_qc hneq_ab hneq_ac hneq_bc
        k (q * m) (T1.sum id) T1 hT1_gap (fun x hx => (hT1_mem x hx).2) hT1_ge hqm_big
        (dvd_trans hdvd_m (dvd_mul_left m q))
    have heq : q ^ k * (q * m) = q ^ (k + 1) * m := by rw [pow_succ]; ring
    exact ⟨T2, hT2_gap, fun x hx => by simpa only [heq] using hT2_mem x hx,
      by simpa only [heq] using hT2_ge⟩

-- Key-based uniqueness helpers for `(k, mask)` divisor lists

private def eval2 (p q : ℕ) (km : ℕ × ℕ) : ℕ :=
  km.1 * (if km.2 % 2 = 1 then p else 1) * (if (km.2 / 2) % 2 = 1 then q else 1)

private def eval3 (p q r : ℕ) (km : ℕ × ℕ) : ℕ :=
  km.1 * (if km.2 % 2 = 1 then p else 1) * (if (km.2 / 2) % 2 = 1 then q else 1) *
    (if (km.2 / 4) % 2 = 1 then r else 1)

private def eval4 (p q r s : ℕ) (km : ℕ × ℕ) : ℕ :=
  km.1 * (if km.2 % 2 = 1 then p else 1) * (if (km.2 / 2) % 2 = 1 then q else 1) *
    (if (km.2 / 4) % 2 = 1 then r else 1) * (if (km.2 / 8) % 2 = 1 then s else 1)

private lemma bit_eq_of_dvd {p k1 k2 b1 b2 R1 R2 : ℕ}
    (hp : p.Prime) (hk1 : k1 ∣ 315) (hk2 : k2 ∣ 315) (hlo : 311 ≤ p)
    (hR1 : ¬ p ∣ R1) (hR2 : ¬ p ∣ R2)
    (hb1 : b1 = 0 ∨ b1 = 1) (hb2 : b2 = 0 ∨ b2 = 1)
    (heq : k1 * (if b1 = 1 then p else 1) * R1 = k2 * (if b2 = 1 then p else 1) * R2) :
    b1 = b2 := by
  have hnp1 : ¬ p ∣ k1 := fun hd => not_dvd_315_of_prime hp hlo (dvd_trans hd hk1)
  have hnp2 : ¬ p ∣ k2 := fun hd => not_dvd_315_of_prime hp hlo (dvd_trans hd hk2)
  rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
  · rfl
  · exfalso
    have hd : p ∣ k1 * R1 := ⟨k2 * R2, by simp at heq; linarith⟩
    rcases hp.dvd_mul.mp hd with h | h <;> [exact hnp1 h; exact hR1 h]
  · exfalso
    have hd : p ∣ k2 * R2 := ⟨k1 * R1, by simp at heq; linarith⟩
    rcases hp.dvd_mul.mp hd with h | h <;> [exact hnp2 h; exact hR2 h]
  · rfl

private lemma eval2_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlo : 311 ≤ p) (hlt : p < q)
    {x y : ℕ × ℕ} (hx : x.1 ∣ 315 ∧ x.2 < 4) (hy : y.1 ∣ 315 ∧ y.2 < 4)
    (heq : eval2 p q x = eval2 p q y) : x = y := by
  have hqp : ¬ p ∣ q := fun hd => absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (by omega)
  have hpq : ¬ q ∣ p := not_dvd_prime_lt hq hp hlt
  have nd_if : ∀ (a b : ℕ) (c : Prop) [Decidable c], a.Prime → ¬ a ∣ b → ¬ a ∣ (if c then b else 1) :=
    fun a b _ _ ha hnb => by split_ifs <;> [exact hnb; exact ha.not_dvd_one]
  have hb0 : x.2 % 2 = y.2 % 2 := bit_eq_of_dvd hp hx.1 hy.1 hlo
    (nd_if p q ((x.2 / 2) % 2 = 1) hp hqp) (nd_if p q ((y.2 / 2) % 2 = 1) hp hqp)
    (by omega) (by omega) heq
  have hb1 : (x.2 / 2) % 2 = (y.2 / 2) % 2 := bit_eq_of_dvd hq hx.1 hy.1 (by omega)
    (nd_if q p (x.2 % 2 = 1) hq hpq) (nd_if q p (y.2 % 2 = 1) hq hpq)
    (by omega) (by omega) (by
      dsimp [eval2] at heq
      calc x.1 * (if (x.2 / 2) % 2 = 1 then q else 1) * (if x.2 % 2 = 1 then p else 1)
          = x.1 * (if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) := by ring
        _ = y.1 * (if y.2 % 2 = 1 then p else 1) * (if (y.2 / 2) % 2 = 1 then q else 1) := heq
        _ = y.1 * (if (y.2 / 2) % 2 = 1 then q else 1) * (if y.2 % 2 = 1 then p else 1) := by ring)
  have hk : x.1 = y.1 := by
    dsimp [eval2] at heq; rw [hb0, hb1] at heq
    have hpos : 0 < (if y.2 % 2 = 1 then p else 1) * (if (y.2 / 2) % 2 = 1 then q else 1) :=
      Nat.mul_pos (by split_ifs <;> omega) (by split_ifs <;> omega)
    exact Nat.eq_of_mul_eq_mul_right hpos (by simpa only [mul_assoc] using heq)
  ext <;> [exact hk; omega]

private lemma eval3_inj {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hlo : 311 ≤ p) (h12 : p < q) (h23 : q < r)
    {x y : ℕ × ℕ} (hx : x.1 ∣ 315 ∧ x.2 < 8) (hy : y.1 ∣ 315 ∧ y.2 < 8)
    (heq : eval3 p q r x = eval3 p q r y) : x = y := by
  have nd : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → ¬ a ∣ b := fun a b ha hb hne hd =>
    hne ((Nat.prime_dvd_prime_iff_eq ha hb).mp hd)
  have nd_if : ∀ (a b : ℕ) (c : Prop) [Decidable c], a.Prime → ¬ a ∣ b → ¬ a ∣ (if c then b else 1) :=
    fun a b _ _ ha hnb => by split_ifs <;> [exact hnb; exact ha.not_dvd_one]
  have nd_2 : ∀ (a b c : ℕ) (fb fc : Prop) [Decidable fb] [Decidable fc],
      a.Prime → ¬ a ∣ b → ¬ a ∣ c → ¬ a ∣ (if fb then b else 1) * (if fc then c else 1) := by
    intro a b c _ _ _ _ ha hb hc h
    rcases ha.dvd_mul.mp h with h1 | h1
    · exact nd_if _ _ _ ha hb h1
    · exact nd_if _ _ _ ha hc h1
  have hb0 : x.2 % 2 = y.2 % 2 := bit_eq_of_dvd hp hx.1 hy.1 hlo
    (nd_2 p q r ((x.2 / 2) % 2 = 1) ((x.2 / 4) % 2 = 1) hp (nd _ _ hp hq (by omega)) (nd _ _ hp hr (by omega)))
    (nd_2 p q r ((y.2 / 2) % 2 = 1) ((y.2 / 4) % 2 = 1) hp (nd _ _ hp hq (by omega)) (nd _ _ hp hr (by omega)))
    (by omega) (by omega) (by
      dsimp [eval3] at heq
      calc x.1 * (if x.2 % 2 = 1 then p else 1) * ((if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1))
          = x.1 * (if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) := by ring
        _ = _ := heq
        _ = _ := by ring)
  have hb1 : (x.2 / 2) % 2 = (y.2 / 2) % 2 := bit_eq_of_dvd hq hx.1 hy.1 (by omega)
    (nd_2 q p r (x.2 % 2 = 1) ((x.2 / 4) % 2 = 1) hq (nd _ _ hq hp (by omega)) (nd _ _ hq hr (by omega)))
    (nd_2 q p r (y.2 % 2 = 1) ((y.2 / 4) % 2 = 1) hq (nd _ _ hq hp (by omega)) (nd _ _ hq hr (by omega)))
    (by omega) (by omega) (by
      dsimp [eval3] at heq
      calc x.1 * (if (x.2 / 2) % 2 = 1 then q else 1) * ((if x.2 % 2 = 1 then p else 1) * (if (x.2 / 4) % 2 = 1 then r else 1))
          = x.1 * (if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) := by ring
        _ = _ := heq
        _ = _ := by ring)
  have hb2 : (x.2 / 4) % 2 = (y.2 / 4) % 2 := bit_eq_of_dvd hr hx.1 hy.1 (by omega)
    (nd_2 r p q (x.2 % 2 = 1) ((x.2 / 2) % 2 = 1) hr (nd _ _ hr hp (by omega)) (nd _ _ hr hq (by omega)))
    (nd_2 r p q (y.2 % 2 = 1) ((y.2 / 2) % 2 = 1) hr (nd _ _ hr hp (by omega)) (nd _ _ hr hq (by omega)))
    (by omega) (by omega) (by
      dsimp [eval3] at heq
      calc x.1 * (if (x.2 / 4) % 2 = 1 then r else 1) * ((if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1))
          = x.1 * (if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) := by ring
        _ = _ := heq
        _ = _ := by ring)
  have hk : x.1 = y.1 := by
    dsimp [eval3] at heq; rw [hb0, hb1, hb2] at heq
    have hpos : 0 < (if y.2 % 2 = 1 then p else 1) * (if (y.2 / 2) % 2 = 1 then q else 1) *
        (if (y.2 / 4) % 2 = 1 then r else 1) :=
      Nat.mul_pos (Nat.mul_pos (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega)
    exact Nat.eq_of_mul_eq_mul_right hpos (by simpa only [mul_assoc] using heq)
  ext <;> [exact hk; omega]

private lemma eval4_inj {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hlo : 311 ≤ p) (h12 : p < q) (h23 : q < r) (h34 : r < s)
    {x y : ℕ × ℕ} (hx : x.1 ∣ 315 ∧ x.2 < 16) (hy : y.1 ∣ 315 ∧ y.2 < 16)
    (heq : eval4 p q r s x = eval4 p q r s y) : x = y := by
  have nd : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → ¬ a ∣ b := fun a b ha hb hne hd =>
    hne ((Nat.prime_dvd_prime_iff_eq ha hb).mp hd)
  have nd_if : ∀ (a b : ℕ) (c : Prop) [Decidable c], a.Prime → ¬ a ∣ b → ¬ a ∣ (if c then b else 1) :=
    fun a b _ _ ha hnb => by split_ifs <;> [exact hnb; exact ha.not_dvd_one]
  have nd_m : ∀ (a b c d : ℕ) (fb fc fd : Prop) [Decidable fb] [Decidable fc] [Decidable fd],
      a.Prime → ¬ a ∣ b → ¬ a ∣ c → ¬ a ∣ d →
      ¬ a ∣ (if fb then b else 1) * (if fc then c else 1) * (if fd then d else 1) := by
    intro a b c d _ _ _ _ _ _ ha hb hc hd h
    rcases ha.dvd_mul.mp h with h1 | h1
    · rcases ha.dvd_mul.mp h1 with h2 | h2
      · exact nd_if _ _ _ ha hb h2
      · exact nd_if _ _ _ ha hc h2
    · exact nd_if _ _ _ ha hd h1
  have hb0 : x.2 % 2 = y.2 % 2 := bit_eq_of_dvd hp hx.1 hy.1 hlo
    (nd_m p q r s ((x.2 / 2) % 2 = 1) ((x.2 / 4) % 2 = 1) ((x.2 / 8) % 2 = 1) hp (nd _ _ hp hq (by omega)) (nd _ _ hp hr (by omega)) (nd _ _ hp hs (by omega)))
    (nd_m p q r s ((y.2 / 2) % 2 = 1) ((y.2 / 4) % 2 = 1) ((y.2 / 8) % 2 = 1) hp (nd _ _ hp hq (by omega)) (nd _ _ hp hr (by omega)) (nd _ _ hp hs (by omega)))
    (by omega) (by omega) (by
      dsimp [eval4] at heq
      calc x.1 * (if x.2 % 2 = 1 then p else 1) * ((if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) * (if (x.2 / 8) % 2 = 1 then s else 1))
          = x.1 * (if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) * (if (x.2 / 8) % 2 = 1 then s else 1) := by ring
        _ = _ := heq
        _ = _ := by ring)
  have hb1 : (x.2 / 2) % 2 = (y.2 / 2) % 2 := bit_eq_of_dvd hq hx.1 hy.1 (by omega)
    (nd_m q p r s (x.2 % 2 = 1) ((x.2 / 4) % 2 = 1) ((x.2 / 8) % 2 = 1) hq (nd _ _ hq hp (by omega)) (nd _ _ hq hr (by omega)) (nd _ _ hq hs (by omega)))
    (nd_m q p r s (y.2 % 2 = 1) ((y.2 / 4) % 2 = 1) ((y.2 / 8) % 2 = 1) hq (nd _ _ hq hp (by omega)) (nd _ _ hq hr (by omega)) (nd _ _ hq hs (by omega)))
    (by omega) (by omega) (by
      dsimp [eval4] at heq
      calc x.1 * (if (x.2 / 2) % 2 = 1 then q else 1) * ((if x.2 % 2 = 1 then p else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) * (if (x.2 / 8) % 2 = 1 then s else 1))
          = x.1 * (if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) * (if (x.2 / 8) % 2 = 1 then s else 1) := by ring
        _ = _ := heq
        _ = _ := by ring)
  have hb2 : (x.2 / 4) % 2 = (y.2 / 4) % 2 := bit_eq_of_dvd hr hx.1 hy.1 (by omega)
    (nd_m r p q s (x.2 % 2 = 1) ((x.2 / 2) % 2 = 1) ((x.2 / 8) % 2 = 1) hr (nd _ _ hr hp (by omega)) (nd _ _ hr hq (by omega)) (nd _ _ hr hs (by omega)))
    (nd_m r p q s (y.2 % 2 = 1) ((y.2 / 2) % 2 = 1) ((y.2 / 8) % 2 = 1) hr (nd _ _ hr hp (by omega)) (nd _ _ hr hq (by omega)) (nd _ _ hr hs (by omega)))
    (by omega) (by omega) (by
      dsimp [eval4] at heq
      calc x.1 * (if (x.2 / 4) % 2 = 1 then r else 1) * ((if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 8) % 2 = 1 then s else 1))
          = x.1 * (if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) * (if (x.2 / 8) % 2 = 1 then s else 1) := by ring
        _ = _ := heq
        _ = _ := by ring)
  have hb3 : (x.2 / 8) % 2 = (y.2 / 8) % 2 := bit_eq_of_dvd hs hx.1 hy.1 (by omega)
    (nd_m s p q r (x.2 % 2 = 1) ((x.2 / 2) % 2 = 1) ((x.2 / 4) % 2 = 1) hs (nd _ _ hs hp (by omega)) (nd _ _ hs hq (by omega)) (nd _ _ hs hr (by omega)))
    (nd_m s p q r (y.2 % 2 = 1) ((y.2 / 2) % 2 = 1) ((y.2 / 4) % 2 = 1) hs (nd _ _ hs hp (by omega)) (nd _ _ hs hq (by omega)) (nd _ _ hs hr (by omega)))
    (by omega) (by omega) (by
      dsimp [eval4] at heq
      calc x.1 * (if (x.2 / 8) % 2 = 1 then s else 1) * ((if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1))
          = x.1 * (if x.2 % 2 = 1 then p else 1) * (if (x.2 / 2) % 2 = 1 then q else 1) * (if (x.2 / 4) % 2 = 1 then r else 1) * (if (x.2 / 8) % 2 = 1 then s else 1) := by ring
        _ = _ := heq
        _ = _ := by ring)
  have hk : x.1 = y.1 := by
    dsimp [eval4] at heq; rw [hb0, hb1, hb2, hb3] at heq
    have hpos : 0 < (if y.2 % 2 = 1 then p else 1) * (if (y.2 / 2) % 2 = 1 then q else 1) *
        (if (y.2 / 4) % 2 = 1 then r else 1) * (if (y.2 / 8) % 2 = 1 then s else 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by split_ifs <;> omega) (by split_ifs <;> omega))
        (by split_ifs <;> omega)) (by split_ifs <;> omega)
    exact Nat.eq_of_mul_eq_mul_right hpos (by simpa only [mul_assoc] using heq)
  ext <;> [exact hk; omega]

-- Number-theory helpers

private lemma not_weird_of_repr {n : ℕ} (hn : 0 < n) (hAb : n.Abundant)
    (hrep : Repr n.properDivisors (σ 1 n - 2 * n)) : ¬ n.Weird := by
  intro hw
  apply hw.2
  obtain ⟨u, hu, husum⟩ := hrep
  have hsig : σ 1 n = ∑ d ∈ n.properDivisors, d + n := by
    rw [ArithmeticFunction.sigma_one_apply]
    have h := (Finset.sum_erase_add n.divisors (fun d => d) (Nat.mem_divisors_self n hn.ne')).symm
    have herase : n.divisors.erase n = n.properDivisors := by
      ext d; simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
      exact ⟨fun ⟨hne, hd, _⟩ => ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne⟩,
             fun ⟨hd, hlt⟩ => ⟨hlt.ne, hd, hn.ne'⟩⟩
    rwa [herase] at h
  have hAb' : n < ∑ d ∈ n.properDivisors, d := hAb
  refine ⟨hn, n.properDivisors \ u, Finset.sdiff_subset, ?_⟩
  have hsplit : (n.properDivisors \ u).sum id + u.sum id = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hu
  rw [husum] at hsplit
  change (n.properDivisors \ u).sum id = n
  omega

private lemma sigma_mul_prime_pow_ge {p e : ℕ} (hp : p.Prime) :
    p ^ e ≤ σ 1 (p ^ e) ∧ σ 1 (p ^ e) * (p - 1) < p ^ e * p := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hsum_eq : (∑ k ∈ Finset.range (e + 1), p ^ k : ℕ) * (p - 1) + 1 = p ^ (e + 1) := by
    have := geom_sum_mul (p : ℤ) (e + 1)
    have hpos : (∑ k ∈ Finset.range (e + 1), p ^ k : ℕ) * (p - 1) = p ^ (e + 1) - 1 := by
      zify [hp.one_le, Nat.one_le_pow (e + 1) p hp.pos]; linarith
    have hge1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow (e + 1) p hp.pos
    omega
  constructor
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))
  · rw [pow_succ] at hsum_eq; omega

private lemma sigma_coprime_mul {a b : ℕ} (h : a.Coprime b) :
    σ 1 (a * b) = σ 1 a * σ 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    (p ^ a).Coprime (q ^ b) :=
  (hp.coprime_iff_not_dvd.mpr fun hd => by
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega).pow a b

private lemma sigma_315 : σ 1 315 = 624 := by
  have hsp : ∀ p : ℕ, p.Prime → σ 1 p = 1 + p := fun p hp => by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ] using this
  have hsp2 : σ 1 (3 ^ 2) = 13 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 3)
    simpa [Finset.sum_range_succ] using this
  rw [show (315 : ℕ) = 3 ^ 2 * (5 * 7) by norm_num,
    sigma_coprime_mul (by decide : Nat.Coprime (3 ^ 2) (5 * 7)),
    sigma_coprime_mul (by decide : Nat.Coprime 5 7),
    hsp2, hsp 5 (by norm_num), hsp 7 (by norm_num)]

private lemma odd_sigma_diff_mod12 {Q : ℕ} (hQ : Odd Q) :
    (624 * σ 1 Q - 630 * Q) % 12 = 6 ∨ 624 * σ 1 Q ≤ 630 * Q := by
  by_cases hle : 624 * σ 1 Q ≤ 630 * Q
  · exact Or.inr hle
  · left; push Not at hle
    have h1 : 624 * σ 1 Q = 12 * (52 * σ 1 Q) := by ring
    have h2 : 630 * Q = 12 * (52 * Q) + 6 * Q := by ring
    obtain ⟨k, rfl⟩ := hQ
    omega

private lemma sigma_Q_bounds {p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h4_lo : 311 ≤ p4)
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7)
    (hAb : (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)).Abundant) :
    630 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) <
      624 * σ 1 (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) ∧
    σ 1 (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) *
      ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) <
      (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) * (p4 * p5 * p6 * p7) ∧
    630 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) < 624 * (p4 * p5 * p6 * p7) ∧
    (σ 1 (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)) =
      624 * σ 1 (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)) := by
  let Q := p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7
  have hQ_def : Q = p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := rfl
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (pow_pos hp4.pos e4) (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)
  have hcop : (315 : ℕ).Coprime Q := by
    have c : ∀ p e : ℕ, p.Prime → 311 ≤ p → (315 : ℕ).Coprime (p ^ e) := fun p e hp hlo =>
      (coprime_315_of_prime hp hlo).symm.pow_right e
    exact (((c p4 e4 hp4 h4_lo).mul_right (c p5 e5 hp5 (by omega))).mul_right
      (c p6 e6 hp6 (by omega))).mul_right (c p7 e7 hp7 (by omega))
  have hsig_n : σ 1 (315 * Q) = 624 * σ 1 Q := by rw [sigma_coprime_mul hcop, sigma_315]
  have hsig_Q : σ 1 Q = σ 1 (p4 ^ e4) * σ 1 (p5 ^ e5) * σ 1 (p6 ^ e6) * σ 1 (p7 ^ e7) := by
    have c12 := coprime_pow_of_lt (a := e4) (b := e5) hp4 hp5 h45
    have c13 := coprime_pow_of_lt (a := e4) (b := e6) hp4 hp6 (by omega)
    have c14 := coprime_pow_of_lt (a := e4) (b := e7) hp4 hp7 (by omega)
    have c23 := coprime_pow_of_lt (a := e5) (b := e6) hp5 hp6 h56
    have c24 := coprime_pow_of_lt (a := e5) (b := e7) hp5 hp7 (by omega)
    have c34 := coprime_pow_of_lt (a := e6) (b := e7) hp6 hp7 h67
    rw [hQ_def, sigma_coprime_mul ((c14.mul_left c24).mul_left c34),
      sigma_coprime_mul (c13.mul_left c23), sigma_coprime_mul c12]
  have h2n_lt : 630 * Q < 624 * σ 1 Q := by
    have hn_pos : 0 < 315 * Q := Nat.mul_pos (by decide) hQ_pos
    have hsig_eq : σ 1 (315 * Q) = ∑ d ∈ (315 * Q).properDivisors, d + 315 * Q := by
      rw [ArithmeticFunction.sigma_one_apply]
      have h := (Finset.sum_erase_add (315 * Q).divisors (fun d => d) (Nat.mem_divisors_self _ hn_pos.ne')).symm
      have herase : (315 * Q).divisors.erase (315 * Q) = (315 * Q).properDivisors := by
        ext d; simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
        exact ⟨fun ⟨hne, hd, _⟩ => ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hn_pos hd) hne⟩,
               fun ⟨hd, hlt⟩ => ⟨hlt.ne, hd, hn_pos.ne'⟩⟩
      rwa [herase] at h
    have hAb' : 315 * Q < ∑ d ∈ (315 * Q).properDivisors, d := hAb
    omega
  have hub : σ 1 Q * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) < Q * (p4 * p5 * p6 * p7) := by
    have b4 := (sigma_mul_prime_pow_ge (e := e4) hp4).2
    have b5 := (sigma_mul_prime_pow_ge (e := e5) hp5).2
    have b6 := (sigma_mul_prime_pow_ge (e := e6) hp6).2
    have b7 := (sigma_mul_prime_pow_ge (e := e7) hp7).2
    rw [hsig_Q, hQ_def]
    calc σ 1 (p4 ^ e4) * σ 1 (p5 ^ e5) * σ 1 (p6 ^ e6) * σ 1 (p7 ^ e7) *
            ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1))
        = (σ 1 (p4 ^ e4) * (p4 - 1)) * (σ 1 (p5 ^ e5) * (p5 - 1)) *
            (σ 1 (p6 ^ e6) * (p6 - 1)) * (σ 1 (p7 ^ e7) * (p7 - 1)) := by ring
      _ < (p4 ^ e4 * p4) * (p5 ^ e5 * p5) * (p6 ^ e6 * p6) * (p7 ^ e7 * p7) := by
          simpa only [mul_assoc] using Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt b4 b5) (Nat.mul_lt_mul_of_lt_of_lt b6 b7)
      _ = p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * (p4 * p5 * p6 * p7) := by ring
  have hinf : 630 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) < 624 * (p4 * p5 * p6 * p7) := by
    have hfpos : 0 < (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have h1 : Q * (630 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1))) <
        Q * (624 * (p4 * p5 * p6 * p7)) := by
      calc Q * (630 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)))
          = 630 * Q * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) := by ring
        _ < 624 * σ 1 Q * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) := Nat.mul_lt_mul_of_pos_right h2n_lt hfpos
        _ = 624 * (σ 1 Q * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1))) := by ring
        _ < 624 * (Q * (p4 * p5 * p6 * p7)) := Nat.mul_lt_mul_of_pos_left hub (by decide)
        _ = Q * (624 * (p4 * p5 * p6 * p7)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  exact ⟨h2n_lt, hub, hinf, hsig_n⟩

private lemma excess_lt_100 {p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h4_lo : 311 ≤ p4)
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7)
    (hAb : (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)).Abundant)
    (hc : 624 * 100 * (p4 * p5 * p6 * p7) ≤ 63315 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1))) :
    (σ 1 (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)) -
      2 * (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))) * 100 <
      315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
  obtain ⟨h2n, hub, _, hsig⟩ := sigma_Q_bounds hp4 hp5 hp6 hp7 h45 h56 h67 h4_lo he4 he5 he6 he7 hAb
  set Q := p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7
  have hfpos : 0 < (p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have h1 : 624 * σ 1 Q * 100 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) <
      63315 * Q * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) := by
    calc 624 * σ 1 Q * 100 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1))
        = 62400 * (σ 1 Q * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1))) := by ring
      _ < 62400 * (Q * (p4 * p5 * p6 * p7)) := Nat.mul_lt_mul_of_pos_left hub (by decide)
      _ = Q * (624 * 100 * (p4 * p5 * p6 * p7)) := by ring
      _ ≤ Q * (63315 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1))) := Nat.mul_le_mul_left Q hc
      _ = 63315 * Q * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) := by ring
  have h2 : 624 * σ 1 Q * 100 < 63315 * Q := Nat.lt_of_mul_lt_mul_right h1
  rw [hsig, show 2 * (315 * Q) = 630 * Q by ring, Nat.sub_mul]
  exact Nat.sub_lt_left_of_lt_add (Nat.mul_le_mul_right 100 h2n.le) (by linarith only [h2])

private lemma mono_frac {x x0 : ℕ} (hx : x0 ≤ x) (hx0 : 1 < x0) :
    (x0 - 1) * x ≤ (x - 1) * x0 := by
  rw [Nat.sub_mul, Nat.sub_mul]; simp only [one_mul]; rw [mul_comm x0 x]; omega

private lemma excess_lt_100_of_lb {p4 p5 p6 p7 e4 e5 e6 e7 b4 b5 b6 b7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h4_lo : 311 ≤ p4)
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7)
    (hAb : (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)).Abundant)
    (hb4 : b4 ≤ p4) (hb5 : b5 ≤ p5) (hb6 : b6 ≤ p6) (hb7 : b7 ≤ p7)
    (hl4 : 1 < b4) (hl5 : 1 < b5) (hl6 : 1 < b6) (hl7 : 1 < b7)
    (hcoef : 62400 * (b4 * b5 * b6 * b7) ≤ 63315 * ((b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1))) :
    (σ 1 (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)) -
      2 * (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))) * 100 <
      315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
  refine excess_lt_100 hp4 hp5 hp6 hp7 h45 h56 h67 h4_lo he4 he5 he6 he7 hAb ?_
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (mono_frac hb4 hl4) (mono_frac hb5 hl5))
    (Nat.mul_le_mul (mono_frac hb6 hl6) (mono_frac hb7 hl7))
  have hL : 624 * 100 * (p4 * p5 * p6 * p7) * ((b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1)) ≤
      62400 * (b4 * b5 * b6 * b7) * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) := by
    have := Nat.mul_le_mul_left 62400 hm
    linarith only [this]
  have hR := Nat.mul_le_mul_right ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) hcoef
  have hpos : 0 < (b4 - 1) * (b5 - 1) * (b6 - 1) * (b7 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  exact Nat.le_of_mul_le_mul_right (by linarith only [hL, hR]) hpos

private lemma finish_from_gap {g1 g2 n Δ : ℕ} {T : Finset ℕ}
    (hG : Gap315G g1 g2 T (T.sum id))
    (hT_mem : ∀ x ∈ T, 0 < x ∧ x < n ∧ x ∣ n)
    (hL_ge : 98 * n ≤ 100 * T.sum id)
    (hΔ_le : Δ * 100 < n) (hn_big : 10 ^ 10 ≤ n)
    (hg1 : g1 ≤ 696) (hg2 : g2 ≤ 1079)
    (hg1m : g1 % 12 ≠ 6) (hg2m : g2 % 12 ≠ 6)
    (hΔm : Δ % 12 = 6) (hΔ_eq : σ 1 n - 2 * n = Δ) (hw : n.Weird) : False := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn_big
  have hΔ_le_L : Δ ≤ T.sum id := by omega
  have hΔ_gt : 1079 < T.sum id - Δ := by omega
  have hrep_T : Repr T Δ :=
    hG.2 Δ hΔ_le_L (not_badG_of_mod12 hg1m hg2m hΔm) (not_badG_of_gt hg1 hg2 hΔ_gt)
  have hsub : T ⊆ n.properDivisors := fun x hx =>
    Nat.mem_properDivisors.mpr ⟨(hT_mem x hx).2.2, (hT_mem x hx).2.1⟩
  exact not_weird_of_repr hn_pos hw.1 (hΔ_eq ▸ repr_of_subset hsub hrep_T) hw

private lemma not_in_D315_of_gt {x : ℕ} (h : 315 < x) : x ∉ D315 := fun hm =>
  absurd (Nat.le_of_dvd (by decide) (d315_mem x hm).2) (by omega)

private lemma prod_dvd_pow {p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) :
    315 * p4 * p5 * p6 * p7 ∣ 315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
  rw [show 315 * p4 * p5 * p6 * p7 = 315 * (p4 * p5 * p6 * p7) by ring]
  exact Nat.mul_dvd_mul_left 315 (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_pow_self p4 (Nat.ne_of_gt he4)) (dvd_pow_self p5 (Nat.ne_of_gt he5)))
      (dvd_pow_self p6 (Nat.ne_of_gt he6))) (dvd_pow_self p7 (Nat.ne_of_gt he7)))

private lemma coprime_prime_prod_dvd {a b c d p : ℕ}
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (hc : ¬ p ∣ c) (hd : ¬ p ∣ d) (hp : p.Prime) :
    ¬ p ∣ a * b * c * d := by
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact ha h
      · exact hb h
    · exact hc h
  · exact hd h

private lemma geom_sum_ge_pow {p k : ℕ} :
    p ^ k ≤ ∑ j ∈ Finset.range (k + 1), p ^ j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))

private lemma mul_pow_lift_98 {L M p k : ℕ} (hp : p.Prime) (hL : 99 * M ≤ 100 * L) :
    98 * (M * p ^ k) ≤ 100 * (L * ∑ j ∈ Finset.range (k + 1), p ^ j) := by
  have h1 : 98 * (M * p ^ k) ≤ 99 * M * p ^ k := by
    have := Nat.mul_le_mul_right (M * p ^ k) (by decide : 98 ≤ 99); linarith only [this]
  have h2 : 99 * M * p ^ k ≤ 100 * L * p ^ k := Nat.mul_le_mul_right _ hL
  have h3 : 100 * L * p ^ k ≤ 100 * (L * ∑ j ∈ Finset.range (k + 1), p ^ j) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left (100 * L) geom_sum_ge_pow
  exact le_trans h1 (le_trans h2 h3)

-- ============================================================================
-- PART 1: closes [(3,2,true),(5,1,true),(7,1,true),(311,1,false)] 313 3 (10^21)
-- ============================================================================

private lemma part1_base_gap : ∀ x ≤ 1868,
    x ≠ 2 → x ≠ 307 → x ≠ 310 → x ≠ 313 → x ≠ 622 → x ≠ 625 → x ≠ 628 →
    x ≠ 1240 → x ≠ 1243 → x ≠ 1246 → x ≠ 1555 → x ≠ 1558 → x ≠ 1561 → x ≠ 1866 →
    Repr (insert 933 (insert 311 D315)) x := by
  intro x hx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have use_mask : ∀ (a b : Bool) (u : ℕ), u ≤ 624 → ¬ Bad315 u → ¬ Bad315 (624 - u) →
      u + (if a then 311 else 0) + (if b then 933 else 0) = x →
      Repr (insert 933 (insert 311 D315)) x := by
    intro a b u hu hbu hbru heq
    obtain ⟨v, hv, hvsum⟩ := gap315_D315.2 u hu (not_badG0_iff.mpr hbu) (not_badG0_iff.mpr hbru)
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
    · exact repr_insert_no (repr_insert_no ⟨v, hv, hvsum.trans heq⟩)
    · have := repr_insert_yes (d := 933) (by decide) (repr_insert_no (d := 311) ⟨v, hv, hvsum⟩)
      rwa [heq] at this
    · have := repr_insert_no (d := 933) (repr_insert_yes (d := 311) (by decide) ⟨v, hv, hvsum⟩)
      rwa [heq] at this
    · have := repr_insert_yes (d := 933) (by decide) (repr_insert_yes (d := 311) (by decide) ⟨v, hv, hvsum⟩)
      rwa [heq] at this
  by_cases c1 : x ≤ 624 ∧ ¬ Bad315 x ∧ ¬ Bad315 (624 - x)
  · exact use_mask false false x c1.1 c1.2.1 c1.2.2 (by simp)
  by_cases c2 : 311 ≤ x ∧ x ≤ 935 ∧ ¬ Bad315 (x - 311) ∧ ¬ Bad315 (935 - x)
  · exact use_mask true false (x - 311) (by omega) c2.2.2.1 (by rw [show 624 - (x - 311) = 935 - x by omega]; exact c2.2.2.2) (by simp; omega)
  by_cases c3 : 933 ≤ x ∧ x ≤ 1557 ∧ ¬ Bad315 (x - 933) ∧ ¬ Bad315 (1557 - x)
  · exact use_mask false true (x - 933) (by omega) c3.2.2.1 (by rw [show 624 - (x - 933) = 1557 - x by omega]; exact c3.2.2.2) (by simp; omega)
  by_cases c4 : 1244 ≤ x ∧ x ≤ 1868 ∧ ¬ Bad315 (x - 1244) ∧ ¬ Bad315 (1868 - x)
  · exact use_mask true true (x - 1244) (by omega) c4.2.2.1 (by rw [show 624 - (x - 1244) = 1868 - x by omega]; exact c4.2.2.2) (by simp; omega)
  exfalso; unfold Bad315 at c1 c2 c3 c4; omega

private lemma gap315_part1_S0 {p5 : ℕ} (hp5 : p5.Prime) (hlo : 313 ≤ p5) (hhi : p5 ≤ 463) :
    Gap315G 0 0 (insert p5 (insert 933 (insert 311 D315))) (1868 + p5) := by
  have hnot_in : p5 ∉ insert 933 (insert 311 D315) := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨by omega, by omega, fun hm => ?_⟩
    exact not_dvd_315_of_prime hp5 (by omega) (d315_mem p5 hm).2
  have hsumB : (insert 933 (insert 311 D315)).sum id = 1868 := by decide
  have hmod3 : p5 % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp5).mp (Nat.dvd_of_mod_eq_zero h); omega
  refine ⟨by rw [Finset.sum_insert hnot_in, id_eq, hsumB, add_comm], ?_⟩
  intro t ht htb htr
  rw [not_badG0_iff] at htb htr
  by_cases hno : t ≤ 1868 ∧
      t ≠ 2 ∧ t ≠ 307 ∧ t ≠ 310 ∧ t ≠ 313 ∧ t ≠ 622 ∧ t ≠ 625 ∧ t ≠ 628 ∧
      t ≠ 1240 ∧ t ≠ 1243 ∧ t ≠ 1246 ∧ t ≠ 1555 ∧ t ≠ 1558 ∧ t ≠ 1561 ∧ t ≠ 1866
  · exact repr_insert_no (part1_base_gap t hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2.1
      hno.2.2.2.2.2.1 hno.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.1
      hno.2.2.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.2.2.2.1
      hno.2.2.2.2.2.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  · have hyes := repr_insert_yes hnot_in (part1_base_gap (t - p5)
      (by unfold Bad315 at htb htr; omega) (by unfold Bad315 at htb htr; omega)
      (by unfold Bad315 at htb htr; omega) (by unfold Bad315 at htb htr; omega)
      (by unfold Bad315 at htb htr; omega) (by unfold Bad315 at htb htr; omega)
      (by unfold Bad315 at htb htr; omega) (by unfold Bad315 at htb htr; omega)
      (by unfold Bad315 at htb htr; omega) (by unfold Bad315 at htb htr; omega)
      (by unfold Bad315 at htb htr; omega) (by unfold Bad315 at htb htr; omega)
      (by unfold Bad315 at htb htr; omega) (by unfold Bad315 at htb htr; omega)
      (by unfold Bad315 at htb htr; omega))
    rwa [show t - p5 + p5 = t by unfold Bad315 at htb htr; omega] at hyes

private def keys1_base : List (ℕ × ℕ) := [
    (1, 0), (3, 0), (5, 0), (7, 0), (9, 0), (15, 0), (21, 0), (35, 0), (45, 0), (63, 0),
    (105, 0), (315, 0), (1, 1), (3, 1), (1, 2)
  ]
private def keys1_rem : List (ℕ × ℕ) := [
    (3, 2), (5, 1), (5, 2), (7, 1), (7, 2), (9, 1), (9, 2), (15, 1), (15, 2), (21, 1),
    (21, 2), (35, 1), (35, 2), (45, 1), (45, 2), (63, 1), (63, 2), (105, 1), (105, 2), (315, 1),
    (315, 2), (1, 3), (3, 3), (5, 3), (7, 3), (9, 3), (15, 3), (21, 3), (35, 3), (45, 3),
    (63, 3), (105, 3)
  ]

private lemma part1_build {p5 : ℕ} (hp5 : p5.Prime) (hlo : 313 ≤ p5) (hhi : p5 ≤ 463) :
    ∃ S1 : Finset ℕ, Gap315G 0 0 S1 (S1.sum id) ∧
      (∀ x ∈ S1, 0 < x ∧ x < 315 * 311 * p5 ∧ x ∣ 315 * 311 * p5) ∧
      99 * (315 * 311 * p5) ≤ 100 * S1.sum id ∧
      16 * 93225 + 2500 ≤ S1.sum id := by
  let S0 : Finset ℕ := insert p5 (insert 933 (insert 311 D315))
  let rem : List ℕ := keys1_rem.map (eval2 311 p5)
  have hS0 : Gap315G 0 0 S0 (1868 + p5) := gap315_part1_S0 hp5 hlo hhi
  have hkeys_ok : ∀ x ∈ keys1_rem, x.1 ∣ 315 ∧ x.2 < 4 := by decide
  have hbkeys_ok : ∀ x ∈ keys1_base, x.1 ∣ 315 ∧ x.2 < 4 := by decide
  have hnd : rem.Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy =>
      eval2_inj (by norm_num) hp5 (by omega) (by omega) (hkeys_ok x hx) (hkeys_ok y hy) hxy)
      (by decide : keys1_rem.Nodup)
  have hS0_keys : ∀ d ∈ S0, ∃ y ∈ keys1_base, eval2 311 p5 y = d := by
    intro d hd
    simp only [S0, Finset.mem_insert] at hd
    rcases hd with rfl | rfl | rfl | hdD
    · exact ⟨(1, 2), by decide, by simp [eval2]⟩
    · exact ⟨(3, 1), by decide, by simp [eval2]⟩
    · exact ⟨(1, 1), by decide, by simp [eval2]⟩
    · exact ⟨(d, 0), by
        have hmem : d ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] : List ℕ) :=
          (by decide : ∀ z ∈ D315, z ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] : List ℕ)) d hdD
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide, by simp [eval2]⟩
  have hnot_S0 : ∀ d ∈ rem, d ∉ S0 := by
    intro d hd hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨y, hy, hyx⟩ := hS0_keys _ hmem
    have hxy := eval2_inj (by norm_num) hp5 (by omega) (by omega) (hkeys_ok x hx) (hbkeys_ok y hy) hyx.symm
    have hdisj : ∀ a ∈ keys1_rem, a ∉ keys1_base := by decide
    exact hdisj x hx (hxy ▸ hy)
  have hch : chain315 (1868 + p5) rem := by
    have hcs : ∀ (L d : ℕ) (rest : List ℕ), 316 ≤ d → d + 635 ≤ L → chain315 (L + d) rest → chain315 L (d :: rest) :=
      fun _ _ _ h1 h2 h3 => ⟨h1, by omega, Or.inl (by omega), h3⟩
    simp only [rem, keys1_rem, eval2, List.map_cons, List.map_nil, Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    exact trivial
  have hG := gap315_foldl rem S0 (1868 + p5) hS0 hnd hnot_S0 hch
  let S1 : Finset ℕ := rem.foldl (fun acc d => insert d acc) S0
  have hsum_rem : 1868 + p5 + rem.sum = 624 * 312 * (p5 + 1) - 315 * 311 * p5 := by
    simp only [rem, keys1_rem, eval2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
    omega
  have hS1_sum : S1.sum id = 624 * 312 * (p5 + 1) - 315 * 311 * p5 := hG.1.trans hsum_rem
  have hval_mem : ∀ x : ℕ × ℕ, x.1 ∣ 315 → x.2 < 4 → x ≠ (315, 3) →
      0 < eval2 311 p5 x ∧ eval2 311 p5 x < 315 * 311 * p5 ∧ eval2 311 p5 x ∣ 315 * 311 * p5 := by
    intro ⟨k, m⟩ hk hm hne
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk (by decide)
    have hkle : k ≤ 315 := Nat.le_of_dvd (by decide) hk
    dsimp [eval2]
    refine ⟨Nat.mul_pos (Nat.mul_pos hkpos (by split_ifs <;> omega)) (by split_ifs <;> omega), ?_, ?_⟩
    · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp; nlinarith
      · simp; nlinarith
      · simp; nlinarith
      · have : k < 315 := by
          by_contra hge; push Not at hge; exact hne (by ext <;> omega)
        simp; nlinarith
    · have hd1 : (k * if m % 2 = 1 then 311 else 1) ∣ 315 * 311 :=
        Nat.mul_dvd_mul hk (by split_ifs <;> [exact dvd_rfl; exact one_dvd _])
      exact Nat.mul_dvd_mul hd1 (by split_ifs <;> [exact dvd_rfl; exact one_dvd _])
  have hS1_mem : ∀ x ∈ S1, 0 < x ∧ x < 315 * 311 * p5 ∧ x ∣ 315 * 311 * p5 := by
    refine foldl_insert_mem rem S0 (fun x => 0 < x ∧ x < 315 * 311 * p5 ∧ x ∣ 315 * 311 * p5) ?_ ?_
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hS0_keys x hx
      have hne : ∀ a ∈ keys1_base, a ≠ (315, 3) := by decide
      exact hval_mem y (hbkeys_ok y hy).1 (hbkeys_ok y hy).2 (hne y hy)
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      have hne : ∀ a ∈ keys1_rem, a ≠ (315, 3) := by decide
      exact hval_mem x (hkeys_ok x hx).1 (hkeys_ok x hx).2 (hne x hx)
  refine ⟨S1, by rwa [← hG.1] at hG, hS1_mem, ?_, ?_⟩
  · rw [hS1_sum]; omega
  · rw [hS1_sum]; omega

private lemma part1_close {e311 p5 e5 p6 e6 p7 e7 : ℕ}
    (he311 : 1 ≤ e311) (hp5_lo : 313 ≤ p5) (hp5_pr : p5.Prime) (hp5_odd : Odd p5) (he5 : 0 < e5)
    (hp56 : p5 + 2 ≤ p6) (hp6_pr : p6.Prime) (hp6_odd : Odd p6) (he6 : 0 < e6)
    (hp67 : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7 : 0 < e7)
    (hlt : 315 * (311 ^ e311 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) < 10 ^ 21)
    (hw : (315 * (311 ^ e311 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)).Weird) : False := by
  have h311_pr : Nat.Prime 311 := by norm_num
  set n := 315 * (311 ^ e311 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)
  have ⟨h2n, _, hinf, hsig⟩ := sigma_Q_bounds h311_pr hp5_pr hp6_pr hp7_pr
    (by omega) (by omega) (by omega) le_rfl (by omega) he5 he6 he7 hw.1
  have hp5_ub : p5 ≤ 463 := by
    by_contra hgt; push Not at hgt
    have hp5_ge : 467 ≤ p5 := by
      have hno : ∀ x : ℕ, 464 ≤ x → x ≤ 466 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p5 (by omega) (by omega) hp5_pr
    have hp6_ge : 479 ≤ p6 := by
      have hno : ∀ x : ℕ, 469 ≤ x → x ≤ 478 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p6 (by omega) (by omega) hp6_pr
    have hm5 := mono_frac hp5_ge (by decide)
    have hm6 := mono_frac hp6_ge (by decide)
    have hm7 := mono_frac (by omega : 481 ≤ p7) (by decide)
    have hcoef : 624 * 311 * (467 * 479 * 481) ≤ 630 * 310 * (466 * 478 * 480) := by norm_num
    have hL := Nat.mul_le_mul_left (624 * 311) (Nat.mul_le_mul (Nat.mul_le_mul hm5 hm6) hm7)
    have hR := Nat.mul_le_mul_right ((p5 - 1) * (p6 - 1) * (p7 - 1)) hcoef
    have hc : 624 * (311 * p5 * p6 * p7) ≤ 630 * (310 * (p5 - 1) * (p6 - 1) * (p7 - 1)) :=
      Nat.le_of_mul_le_mul_right (by linarith only [hL, hR]) (by decide : 0 < 466 * 478 * 480)
    linarith only [hinf, hc]
  have hp6_ub : p6 ≤ 633 := by
    by_contra hgt; push Not at hgt
    have hp6_ge : 641 ≤ p6 := by
      have hno : ∀ x : ℕ, 634 ≤ x → x ≤ 640 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p6 (by omega) (by omega) hp6_pr
    have hm5 := mono_frac hp5_lo (by decide)
    have hm6 := mono_frac hp6_ge (by decide)
    have hm7 := mono_frac (by omega : 643 ≤ p7) (by decide)
    have hcoef : 624 * 311 * (313 * 641 * 643) ≤ 630 * 310 * (312 * 640 * 642) := by norm_num
    have hL := Nat.mul_le_mul_left (624 * 311) (Nat.mul_le_mul (Nat.mul_le_mul hm5 hm6) hm7)
    have hR := Nat.mul_le_mul_right ((p5 - 1) * (p6 - 1) * (p7 - 1)) hcoef
    have hc : 624 * (311 * p5 * p6 * p7) ≤ 630 * (310 * (p5 - 1) * (p6 - 1) * (p7 - 1)) :=
      Nat.le_of_mul_le_mul_right (by linarith only [hL, hR]) (by decide : 0 < 312 * 640 * 642)
    linarith only [hinf, hc]
  have hp7_ub : (p5 = 313 ∧ p6 = 317 ∧ p7 ≤ 1100000) ∨ (p7 ≤ 8123) := by
    by_cases h313_317 : p5 = 313 ∧ p6 = 317
    · left; refine ⟨h313_317.1, h313_317.2, ?_⟩
      rcases h313_317 with ⟨rfl, rfl⟩
      by_contra hgt; push Not at hgt
      have hge2 : ¬ (2 ≤ e311 ∧ 2 ≤ e5) ∧ ¬ (2 ≤ e311 ∧ 2 ≤ e6) ∧ ¬ (2 ≤ e5 ∧ 2 ≤ e6) := by
        refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
        · have : 315 * (311 ^ 2 * 313 ^ 2 * 317 * 1100001) ≤ n := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by decide : 1 ≤ 311) a) (Nat.pow_le_pow_right (by decide : 1 ≤ 313) b))
              (le_self_pow₀ (by decide : 1 ≤ 317) (Nat.ne_of_gt he6))) (le_trans (by omega : 1100001 ≤ p7) (le_self_pow₀ hp7_pr.one_le (Nat.ne_of_gt he7)))
            exact Nat.mul_le_mul_left 315 this
          norm_num at this; omega
        · have : 315 * (311 ^ 2 * 313 * 317 ^ 2 * 1100001) ≤ n := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by decide : 1 ≤ 311) a) (le_self_pow₀ (by decide : 1 ≤ 313) (Nat.ne_of_gt he5)))
              (Nat.pow_le_pow_right (by decide : 1 ≤ 317) b)) (le_trans (by omega : 1100001 ≤ p7) (le_self_pow₀ hp7_pr.one_le (Nat.ne_of_gt he7)))
            exact Nat.mul_le_mul_left 315 this
          norm_num at this; omega
        · have : 315 * (311 * 313 ^ 2 * 317 ^ 2 * 1100001) ≤ n := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (le_self_pow₀ (by decide : 1 ≤ 311) (Nat.ne_of_gt he311)) (Nat.pow_le_pow_right (by decide : 1 ≤ 313) a))
              (Nat.pow_le_pow_right (by decide : 1 ≤ 317) b)) (le_trans (by omega : 1100001 ≤ p7) (le_self_pow₀ hp7_pr.one_le (Nat.ne_of_gt he7)))
            exact Nat.mul_le_mul_left 315 this
          norm_num at this; omega
      have h1_ub : ∀ p : ℕ, p.Prime → σ 1 (p ^ 1) = p + 1 := fun p hp => by
        have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
        simp [Finset.sum_range_succ, add_comm] at this ⊢; exact this
      set Q := 311 ^ e311 * 313 ^ e5 * 317 ^ e6 * p7 ^ e7
      have hsig_Q : σ 1 Q = σ 1 (311 ^ e311) * σ 1 (313 ^ e5) * σ 1 (317 ^ e6) * σ 1 (p7 ^ e7) := by
        have c12 := coprime_pow_of_lt (a := e311) (b := e5) h311_pr (by norm_num : Nat.Prime 313) (by decide)
        have c13 := coprime_pow_of_lt (a := e311) (b := e6) h311_pr (by norm_num : Nat.Prime 317) (by decide)
        have c14 := coprime_pow_of_lt (a := e311) (b := e7) h311_pr hp7_pr (by omega)
        have c23 := coprime_pow_of_lt (a := e5) (b := e6) (by norm_num : Nat.Prime 313) (by norm_num : Nat.Prime 317) (by decide)
        have c24 := coprime_pow_of_lt (a := e5) (b := e7) (by norm_num : Nat.Prime 313) hp7_pr (by omega)
        have c34 := coprime_pow_of_lt (a := e6) (b := e7) (by norm_num : Nat.Prime 317) hp7_pr (by omega)
        rw [show Q = 311 ^ e311 * 313 ^ e5 * 317 ^ e6 * p7 ^ e7 from rfl,
          sigma_coprime_mul ((c14.mul_left c24).mul_left c34),
          sigma_coprime_mul (c13.mul_left c23), sigma_coprime_mul c12]
      have h4_u := (sigma_mul_prime_pow_ge (e := e311) h311_pr).2.le
      have h5_u := (sigma_mul_prime_pow_ge (e := e5) (by norm_num : Nat.Prime 313)).2.le
      have h6_u := (sigma_mul_prime_pow_ge (e := e6) (by norm_num : Nat.Prime 317)).2.le
      have h7_u := (sigma_mul_prime_pow_ge (e := e7) hp7_pr).2.le
      have kill_def : ∀ b4 b5 b6 : ℕ, 0 < b4 → 0 < b5 → 0 < b6 →
          σ 1 (311 ^ e311) * b4 ≤ 311 ^ e311 * (b4 + 1) →
          σ 1 (313 ^ e5) * b5 ≤ 313 ^ e5 * (b5 + 1) →
          σ 1 (317 ^ e6) * b6 ≤ 317 ^ e6 * (b6 + 1) →
          624 * (b4 + 1) * (b5 + 1) * (b6 + 1) * 1100001 ≤ 630 * b4 * b5 * b6 * 1100000 → False := by
        intro b4 b5 b6 hp4' hp5' hp6' hb4 hb5 hb6 hcf
        have h7_lb : σ 1 (p7 ^ e7) * 1100000 ≤ p7 ^ e7 * 1100001 := by
          have hm : 1100000 * p7 ≤ (p7 - 1) * 1100001 := by
            zify [hp7_pr.one_le]; linarith only [hgt]
          exact Nat.le_of_mul_le_mul_right (by
            have h1 := Nat.mul_le_mul_right 1100000 h7_u
            have h2 := Nat.mul_le_mul_left (p7 ^ e7) hm
            calc σ 1 (p7 ^ e7) * 1100000 * (p7 - 1)
                = σ 1 (p7 ^ e7) * (p7 - 1) * 1100000 := by ring
              _ ≤ p7 ^ e7 * p7 * 1100000 := h1
              _ = p7 ^ e7 * (1100000 * p7) := by ring
              _ ≤ p7 ^ e7 * ((p7 - 1) * 1100001) := h2
              _ = p7 ^ e7 * 1100001 * (p7 - 1) := by ring) (by omega : 0 < p7 - 1)
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb4 hb5) hb6) h7_lb
        have h1 : 624 * σ 1 Q * (b4 * b5 * b6 * 1100000) ≤
            624 * (b4 + 1) * (b5 + 1) * (b6 + 1) * 1100001 * Q := by
          rw [hsig_Q]
          calc 624 * (σ 1 (311 ^ e311) * σ 1 (313 ^ e5) * σ 1 (317 ^ e6) * σ 1 (p7 ^ e7)) * (b4 * b5 * b6 * 1100000)
              = 624 * ((σ 1 (311 ^ e311) * b4) * (σ 1 (313 ^ e5) * b5) * (σ 1 (317 ^ e6) * b6) * (σ 1 (p7 ^ e7) * 1100000)) := by ring
            _ ≤ 624 * ((311 ^ e311 * (b4 + 1)) * (313 ^ e5 * (b5 + 1)) * (317 ^ e6 * (b6 + 1)) * (p7 ^ e7 * 1100001)) := Nat.mul_le_mul_left 624 hm
            _ = 624 * (b4 + 1) * (b5 + 1) * (b6 + 1) * 1100001 * Q := by ring
        have h2 := Nat.mul_le_mul_right Q hcf
        have hpos : 0 < b4 * b5 * b6 * 1100000 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp4' hp5') hp6') (by decide)
        have h3 : 624 * σ 1 Q * (b4 * b5 * b6 * 1100000) ≤ 630 * Q * (b4 * b5 * b6 * 1100000) := by
          calc 624 * σ 1 Q * (b4 * b5 * b6 * 1100000)
              ≤ 624 * (b4 + 1) * (b5 + 1) * (b6 + 1) * 1100001 * Q := h1
            _ ≤ 630 * b4 * b5 * b6 * 1100000 * Q := h2
            _ = 630 * Q * (b4 * b5 * b6 * 1100000) := by ring
        exact absurd (Nat.le_of_mul_le_mul_right h3 hpos) (by omega)
      by_cases h1 : e311 = 1 ∧ e5 = 1
      · rw [h1.1] at h4_u; rw [h1.2] at h5_u
        exact kill_def 311 313 316 (by decide) (by decide) (by decide)
          (by rw [h1.1, h1_ub 311 h311_pr]; simp) (by rw [h1.2, h1_ub 313 (by norm_num)]; simp) h6_u (by norm_num)
      by_cases h2 : e311 = 1 ∧ e6 = 1
      · rw [h2.1] at h4_u; rw [h2.2] at h6_u
        exact kill_def 311 312 317 (by decide) (by decide) (by decide)
          (by rw [h2.1, h1_ub 311 h311_pr]; simp) h5_u (by rw [h2.2, h1_ub 317 (by norm_num)]; simp) (by norm_num)
      · have h3 : e5 = 1 ∧ e6 = 1 := by omega
        rw [h3.1] at h5_u; rw [h3.2] at h6_u
        exact kill_def 310 313 317 (by decide) (by decide) (by decide)
          h4_u (by rw [h3.1, h1_ub 313 (by norm_num)]; simp) (by rw [h3.2, h1_ub 317 (by norm_num)]; simp) (by norm_num)
    · right
      by_contra hgt; push Not at hgt
      have hp6_ge : 331 ≤ p6 := by
        by_cases h5 : p5 = 313
        · have hne : p6 ≠ 317 := fun h => h313_317 ⟨h5, h⟩
          have hno : ∀ x : ℕ, 315 ≤ x → x ≤ 330 → x ≠ 317 → ¬ x.Prime := by intro x h1 h2 h3; interval_cases x <;> first | exact absurd rfl h3 | norm_num
          by_contra hlt'; exact hno p6 (by omega) (by omega) hne hp6_pr
        · have h5_ge : 317 ≤ p5 := by
            have hno : ∀ x : ℕ, 314 ≤ x → x ≤ 316 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
            by_contra hlt'; exact hno p5 (by omega) (by omega) hp5_pr
          have hno : ∀ x : ℕ, 319 ≤ x → x ≤ 330 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
          by_contra hlt'; exact hno p6 (by omega) (by omega) hp6_pr
      have hm5 := mono_frac hp5_lo (by decide)
      have hm6 := mono_frac hp6_ge (by decide)
      have hm7 := mono_frac (by omega : 8124 ≤ p7) (by decide)
      have hcoef : 624 * 311 * (313 * 331 * 8124) ≤ 630 * 310 * (312 * 330 * 8123) := by norm_num
      have hL := Nat.mul_le_mul_left (624 * 311) (Nat.mul_le_mul (Nat.mul_le_mul hm5 hm6) hm7)
      have hR := Nat.mul_le_mul_right ((p5 - 1) * (p6 - 1) * (p7 - 1)) hcoef
      have hc : 624 * (311 * p5 * p6 * p7) ≤ 630 * (310 * (p5 - 1) * (p6 - 1) * (p7 - 1)) :=
        Nat.le_of_mul_le_mul_right (by linarith only [hL, hR]) (by decide : 0 < 312 * 330 * 8123)
      linarith only [hinf, hc]
  have hQ_odd : Odd (311 ^ e311 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) :=
    (((Odd.pow (by decide)).mul (Odd.pow hp5_odd)).mul (Odd.pow hp6_odd)).mul (Odd.pow hp7_odd)
  have hΔ_mod : (σ 1 n - 2 * n) % 12 = 6 := by
    rw [hsig, show 2 * n = 630 * (311 ^ e311 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) by ring]
    exact (odd_sigma_diff_mod12 hQ_odd).resolve_right (by omega)
  have hΔ_lt : (σ 1 n - 2 * n) * 100 < n :=
    excess_lt_100_of_lb (b4 := 311) (b5 := 313) (b6 := 315) (b7 := 317)
      h311_pr hp5_pr hp6_pr hp7_pr (by omega) (by omega) (by omega) le_rfl
      (by omega) he5 he6 he7 hw.1 le_rfl hp5_lo (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hp6_lo317 : 317 ≤ p6 := by
    have hno : ∀ x : ℕ, 315 ≤ x → x ≤ 316 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
    by_contra hlt'; exact hno p6 (by omega) (by omega) hp6_pr
  have hp7_lo331 : 331 ≤ p7 := by
    have hno : ∀ x : ℕ, 319 ≤ x → x ≤ 330 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
    by_contra hlt'; exact hno p7 (by omega) (by omega) hp7_pr
  obtain ⟨S1, hS1_gap, hS1_mem, hS1_99, _⟩ := part1_build hp5_pr hp5_lo hp5_ub
  let M1 := 315 * 311 * p5
  have hndvd6 : ¬ p6 ∣ M1 := by
    intro hd
    rcases hp6_pr.dvd_mul.mp hd with h | h
    · rcases hp6_pr.dvd_mul.mp h with h | h
      · exact not_dvd_315_of_prime hp6_pr (by omega) h
      · exact not_dvd_prime_lt hp6_pr h311_pr (by omega) h
    · exact not_dvd_prime_lt hp6_pr hp5_pr (by omega) h
  have hS1_LA6 : 16 * p6 + 2500 ≤ S1.sum id := by
    have : 99 * (315 * 311 * 313) ≤ 100 * S1.sum id :=
      le_trans (Nat.mul_le_mul_left 99 (Nat.mul_le_mul_left (315 * 311) hp5_lo)) hS1_99
    omega
  have hS1_sum_ge : 2317 ≤ S1.sum id := by
    have hmin : 99 * (315 * 311 * 313) ≤ 100 * S1.sum id :=
      le_trans (Nat.mul_le_mul_left 99 (Nat.mul_le_mul_left (315 * 311) hp5_lo)) hS1_99
    omega
  obtain ⟨T6, hT6_gap, hT6_div⟩ := gap315g_mul_pow (Or.inl rfl) (Or.inl rfl)
    hS1_gap (fun x hx => (hS1_mem x hx).2) hp6_pr hndvd6 (by omega) (by rw [← hS1_gap.1]; exact hS1_sum_ge) hS1_LA6 e6
  let M2 := M1 * p6 ^ e6
  have hT6_sum : T6.sum id = S1.sum id * ∑ j ∈ Finset.range (e6 + 1), p6 ^ j := hT6_gap.1
  have hT6_98 : 98 * M2 ≤ 100 * T6.sum id := by rw [hT6_sum]; exact mul_pow_lift_98 hp6_pr hS1_99
  have hT6_LA : 16 * p7 + 2500 ≤ T6.sum id := by
    have hS1_min : 99 * (315 * 311 * 313) ≤ 100 * S1.sum id :=
      le_trans (Nat.mul_le_mul_left 99 (Nat.mul_le_mul_left (315 * 311) hp5_lo)) hS1_99
    rcases hp7_ub with ⟨rfl, rfl, h7hi⟩ | h7hi
    · have hgeom : 317 ≤ ∑ j ∈ Finset.range (e6 + 1), 317 ^ j :=
        le_trans (le_self_pow₀ (by decide) (Nat.ne_of_gt he6)) geom_sum_ge_pow
      have h100 : 100 * (16 * p7 + 2500) ≤ 100 * (S1.sum id * ∑ j ∈ Finset.range (e6 + 1), 317 ^ j) := by
        calc 100 * (16 * p7 + 2500) ≤ 100 * (16 * 1100000 + 2500) := Nat.mul_le_mul_left 100 (by linarith only [h7hi])
          _ ≤ (99 * (315 * 311 * 313)) * 317 := by norm_num
          _ ≤ (100 * S1.sum id) * ∑ j ∈ Finset.range (e6 + 1), 317 ^ j := Nat.mul_le_mul hS1_min hgeom
          _ = 100 * (S1.sum id * ∑ j ∈ Finset.range (e6 + 1), 317 ^ j) := by ring
      rw [hT6_sum]; omega
    · rw [hT6_sum]; exact le_trans (by omega : 16 * p7 + 2500 ≤ S1.sum id)
        (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (pow_pos hp6_pr.pos e6) geom_sum_ge_pow))
  have hndvd7 : ¬ p7 ∣ M2 := by
    intro hd
    rcases hp7_pr.dvd_mul.mp hd with h | h
    · rcases hp7_pr.dvd_mul.mp h with h | h
      · rcases hp7_pr.dvd_mul.mp h with h | h
        · exact not_dvd_315_of_prime hp7_pr (by omega) h
        · exact not_dvd_prime_lt hp7_pr h311_pr (by omega) h
      · exact not_dvd_prime_lt hp7_pr hp5_pr (by omega) h
    · exact not_dvd_prime_lt hp7_pr hp6_pr (by omega) (hp7_pr.dvd_of_dvd_pow h)
  obtain ⟨T7, hT7_gap, hT7_div⟩ := gap315g_mul_pow (Or.inl rfl) (Or.inl rfl)
    hT6_gap hT6_div hp7_pr hndvd7 (by omega) (by rw [← hT6_gap.1]; exact le_trans (by omega : 2317 ≤ 16 * p7 + 2500) hT6_LA) (by rwa [← hT6_gap.1]) e7
  let M3 := M2 * p7 ^ e7
  have hT7_sum : T7.sum id = T6.sum id * ∑ j ∈ Finset.range (e7 + 1), p7 ^ j := by rw [hT7_gap.1, hT6_sum]
  have hT7_98 : 98 * M3 ≤ 100 * T7.sum id := by
    have h1 : 98 * M3 ≤ 98 * M2 * p7 ^ e7 := by dsimp [M3]; linarith only []
    have h2 : 98 * M2 * p7 ^ e7 ≤ 100 * T6.sum id * p7 ^ e7 := Nat.mul_le_mul_right _ hT6_98
    have h3 : 100 * T6.sum id * p7 ^ e7 ≤ 100 * (T6.sum id * ∑ j ∈ Finset.range (e7 + 1), p7 ^ j) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ geom_sum_ge_pow
    rw [hT7_sum]; exact le_trans h1 (le_trans h2 h3)
  have hM3_big : 10 ^ 10 ≤ M3 := by
    calc 10 ^ 10 ≤ 315 * 311 * 313 * 317 * 331 := by norm_num
      _ ≤ M3 := by
        dsimp [M3, M2, M1]
        have h6 : 317 ≤ p6 ^ e6 := le_trans hp6_lo317 (le_self_pow₀ hp6_pr.one_le (Nat.ne_of_gt he6))
        have h7 : 331 ≤ p7 ^ e7 := le_trans hp7_lo331 (le_self_pow₀ hp7_pr.one_le (Nat.ne_of_gt he7))
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (315 * 311) hp5_lo) h6) h7
  have hbase : 315 * 311 * p5 * p6 * p7 ∣ M3 := by
    dsimp [M3, M2, M1]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (dvd_pow_self p6 (Nat.ne_of_gt he6))) (dvd_pow_self p7 (Nat.ne_of_gt he7))
  obtain ⟨U1, hU1_gap, hU1_mem, hU1_ge⟩ :=
    gap315g_boost_pow (g1 := 0) (g2 := 0) (by decide) (by decide) h311_pr hp5_pr hp6_pr hp7_pr
      le_rfl (by decide) (by omega) (by omega) (by omega) hp6_ub (by omega) (by omega)
      (Or.inl (by decide)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (e311 - 1) M3 (T7.sum id) T7 (by rwa [hT7_gap.1]) hT7_div hT7_98 hM3_big
      (dvd_trans ⟨1, by ring⟩ hbase)
  let M4 := 311 ^ (e311 - 1) * M3
  have hM4_big : 10 ^ 10 ≤ M4 := le_trans hM3_big (Nat.le_mul_of_pos_left M3 (pow_pos (by decide) _))
  have hdvd_M4 : 315 * 311 * p6 * p7 * p5 ∣ M4 :=
    dvd_trans (dvd_trans ⟨1, by ring⟩ hbase) (dvd_mul_left M3 _)
  obtain ⟨U2, hU2_gap, hU2_mem, hU2_ge⟩ :=
    gap315g_boost_pow (g1 := 0) (g2 := 0) (by decide) (by decide) hp5_pr h311_pr hp6_pr hp7_pr
      (by omega) (by omega) le_rfl (by decide) (by omega) hp6_ub (by omega) (by omega)
      (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (e5 - 1) M4 (U1.sum id) U1 hU1_gap (fun x hx => (hU1_mem x hx).2) hU1_ge hM4_big hdvd_M4
  have hM_eq : p5 ^ (e5 - 1) * M4 = n := by
    dsimp [M4, M3, M2, M1, n]
    have h1 : 311 ^ e311 = 311 ^ (e311 - 1) * 311 := by rw [← pow_succ]; congr 1; omega
    have h2 : p5 ^ e5 = p5 ^ (e5 - 1) * p5 := by rw [← pow_succ]; congr 1; omega
    rw [h1, h2]; ring
  have hn_big : 10 ^ 10 ≤ n := hM_eq ▸ le_trans hM4_big (Nat.le_mul_of_pos_left M4 (pow_pos hp5_pr.pos _))
  exact finish_from_gap hU2_gap (by simpa only [hM_eq] using hU2_mem)
    (by simpa only [hM_eq] using hU2_ge) hΔ_lt hn_big (by decide) (by decide) (by decide) (by decide)
    hΔ_mod rfl hw

-- ============================================================================
-- PART 2: closes [(3,2,true),(5,1,true),(7,1,true)] 319 4 (10^21)
-- ============================================================================

private lemma gap315_D315_p4 {p4 : ℕ} (hlo : 331 ≤ p4) (hhi : p4 ≤ 401) :
    Gap315G 0 0 (insert p4 D315) (624 + p4) := by
  have hnot : p4 ∉ D315 := not_in_D315_of_gt (by omega)
  refine ⟨by rw [Finset.sum_insert hnot, id_eq, d315_sum, add_comm], ?_⟩
  intro t ht htb htr
  rw [not_badG0_iff] at htb htr
  by_cases h1 : t ≤ 624 ∧ ¬ Bad315 (624 - t)
  · exact repr_insert_no (gap315_D315.2 t h1.1 (not_badG0_iff.mpr htb) (not_badG0_iff.mpr h1.2))
  · have hge : p4 ≤ t := by
      by_contra hlt; push Not at hlt
      exact h1 ⟨by omega, by unfold Bad315 at htb ⊢; omega⟩
    have hnb : ¬ Bad315 (t - p4) := by
      by_cases htL : t ≤ 624
      · push Not at h1
        have hbl := h1 htL
        unfold Bad315 at hbl ⊢; omega
      · unfold Bad315 at htr ⊢; omega
    have hnr : ¬ Bad315 (624 - (t - p4)) := by
      rwa [show 624 - (t - p4) = 624 + p4 - t by omega]
    have hrep := repr_insert_yes hnot (gap315_D315.2 (t - p4) (by omega)
      (not_badG0_iff.mpr hnb) (not_badG0_iff.mpr hnr))
    rwa [show t - p4 + p4 = t by omega] at hrep

private def extraP5 (p4 a t : ℕ) : Prop :=
  (a = 2 ∧ (t = p4 + 312 ∨ t = p4 + 313 ∨ t = p4 + 314)) ∨
  (a = 4 ∧ (t = p4 + 311 ∨ t = p4 + 314 ∨ t = p4 + 317)) ∨
  (a = 6 ∧ (t = p4 + 313 ∨ t = p4 + 317)) ∨
  (a = 10 ∧ t = p4 + 317)

private lemma extraP5_bounds {p4 a t : ℕ} (h : extraP5 p4 a t) :
    p4 + 311 ≤ t ∧ t ≤ p4 + 317 := by
  unfold extraP5 at h; rcases h with ⟨_, h|h|h⟩ | ⟨_, h|h|h⟩ | ⟨_, h|h⟩ | ⟨_, h⟩ <;> omega

private lemma gap315_D315_p4_p5 {p4 p5 : ℕ} (h4_lo : 331 ≤ p4) (h4_hi : p4 ≤ 401)
    (h45 : p4 + 2 ≤ p5) (h5_hi : p5 ≤ 449) (hp4_odd : Odd p4) (hp5_odd : Odd p5) :
    ∀ t ≤ 624 + p4 + p5, ¬ Bad315 t → ¬ Bad315 (624 + p4 + p5 - t) →
      ¬ extraP5 p4 (p5 - p4) t → ¬ extraP5 p4 (p5 - p4) (624 + p4 + p5 - t) →
      Repr (insert p5 (insert p4 D315)) t := by
  have hS1 := gap315_D315_p4 h4_lo h4_hi
  have hnot : p5 ∉ insert p4 D315 := by
    simp only [Finset.mem_insert, not_or]; exact ⟨by omega, not_in_D315_of_gt (by omega)⟩
  have heven : (p5 - p4) % 2 = 0 := by obtain ⟨k1, rfl⟩ := hp4_odd; obtain ⟨k2, rfl⟩ := hp5_odd; omega
  intro t ht htb htr hex1 _
  by_cases h1 : t ≤ 624 + p4 ∧ ¬ Bad315 (624 + p4 - t)
  · exact repr_insert_no (hS1.2 t h1.1 (not_badG0_iff.mpr htb) (not_badG0_iff.mpr h1.2))
  · have hge : p5 ≤ t := by
      by_contra hlt; push Not at hlt
      exact h1 ⟨by omega, not_bad315_of_gt (by omega)⟩
    have hnb : ¬ Bad315 (t - p5) := by
      by_cases htL : t ≤ 624 + p4
      · push Not at h1
        have hbL : Bad315 (624 + p4 - t) := h1 htL
        intro hbT
        have hsum : Bad315Sum (624 + p4 - p5) := by
          have := bad315_add_mem hbL hbT
          rwa [show (624 + p4 - t) + (t - p5) = 624 + p4 - p5 by omega] at this
        have ha : p5 - p4 = 2 ∨ p5 - p4 = 4 ∨ p5 - p4 = 6 ∨ p5 - p4 = 10 := by
          have hb_lo : 506 ≤ 624 + p4 - p5 := by omega
          have hb_hi : 624 + p4 - p5 ≤ 622 := by omega
          unfold Bad315Sum at hsum
          rcases hsum with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
        exfalso; apply hex1
        have hL_c : 624 + p4 - t = 307 ∨ 624 + p4 - t = 310 ∨ 624 + p4 - t = 311 ∨
            624 + p4 - t = 312 ∨ 624 + p4 - t = 313 ∨ 624 + p4 - t = 314 ∨ 624 + p4 - t = 317 := by
          have := bad315_le hbT; unfold Bad315 at hbL; rcases hbL with h|h|h|h|h|h|h|h <;> omega
        have hT_c : t - p5 = 307 ∨ t - p5 = 310 ∨ t - p5 = 311 ∨
            t - p5 = 312 ∨ t - p5 = 313 ∨ t - p5 = 314 ∨ t - p5 = 317 := by
          have := bad315_le hbL; unfold Bad315 at hbT; rcases hbT with h|h|h|h|h|h|h|h <;> omega
        rcases ha with ha | ha | ha | ha
        · left; refine ⟨ha, ?_⟩; rcases hL_c with h|h|h|h|h|h|h <;> rcases hT_c with k|k|k|k|k|k|k <;> omega
        · right; left; refine ⟨ha, ?_⟩; rcases hL_c with h|h|h|h|h|h|h <;> rcases hT_c with k|k|k|k|k|k|k <;> omega
        · right; right; left; refine ⟨ha, ?_⟩; rcases hL_c with h|h|h|h|h|h|h <;> rcases hT_c with k|k|k|k|k|k|k <;> omega
        · right; right; right; refine ⟨ha, ?_⟩; rcases hL_c with h|h|h|h|h|h|h <;> rcases hT_c with k|k|k|k|k|k|k <;> omega
      · intro hbT; have := bad315_le hbT; omega
    have hnr : ¬ Bad315 (624 + p4 - (t - p5)) := by
      rwa [show 624 + p4 - (t - p5) = 624 + p4 + p5 - t by omega]
    have hrep := repr_insert_yes hnot (hS1.2 (t - p5) (by omega)
      (not_badG0_iff.mpr hnb) (not_badG0_iff.mpr hnr))
    rwa [show t - p5 + p5 = t by omega] at hrep

private lemma gap315_part2_S0 {p4 p5 p6 : ℕ} (h4_lo : 331 ≤ p4) (h4_hi : p4 ≤ 401)
    (h45 : p4 + 2 ≤ p5) (h5_hi : p5 ≤ 449) (h56 : p5 + 2 ≤ p6) (h6_hi : p6 ≤ 557)
    (hp4_odd : Odd p4) (hp5_odd : Odd p5) (hp6_odd : Odd p6)
    (hnot_exc : ¬ (p5 - p4 = 2 ∧ p6 - p4 = 4) ∧ ¬ (p5 - p4 = 2 ∧ p6 - p4 = 6) ∧
                ¬ (p5 - p4 = 4 ∧ p6 - p4 = 6) ∧ ¬ (p5 - p4 = 4 ∧ p6 - p4 = 10) ∧
                ¬ (p5 - p4 = 6 ∧ p6 - p4 = 10))
    (hnot_28 : ¬ (p5 - p4 = 2 ∧ p6 - p4 = 8)) :
    Gap315G 0 0 (insert p6 (insert p5 (insert p4 D315))) (624 + p4 + p5 + p6) := by
  have hS2 := gap315_D315_p4_p5 h4_lo h4_hi h45 h5_hi hp4_odd hp5_odd
  have hnot6 : p6 ∉ insert p5 (insert p4 D315) := by
    simp only [Finset.mem_insert, not_or]; exact ⟨by omega, by omega, not_in_D315_of_gt (by omega)⟩
  have hsum2 : (insert p5 (insert p4 D315)).sum id = 624 + p4 + p5 := by
    have hnot5 : p5 ∉ insert p4 D315 := by
      simp only [Finset.mem_insert, not_or]; exact ⟨by omega, not_in_D315_of_gt (by omega)⟩
    rw [Finset.sum_insert hnot5, id_eq, (gap315_D315_p4 h4_lo h4_hi).1, add_comm]
  have hev5 : (p5 - p4) % 2 = 0 := by obtain ⟨k1, rfl⟩ := hp4_odd; obtain ⟨k2, rfl⟩ := hp5_odd; omega
  have hev6 : (p6 - p4) % 2 = 0 := by obtain ⟨k1, rfl⟩ := hp4_odd; obtain ⟨k2, rfl⟩ := hp6_odd; omega
  refine ⟨by rw [Finset.sum_insert hnot6, id_eq, hsum2, add_comm], ?_⟩
  intro t ht htb htr
  rw [not_badG0_iff] at htb htr
  by_cases hno : t ≤ 624 + p4 + p5 ∧ ¬ Bad315 (624 + p4 + p5 - t) ∧
      ¬ extraP5 p4 (p5 - p4) t ∧ ¬ extraP5 p4 (p5 - p4) (624 + p4 + p5 - t)
  · exact repr_insert_no (hS2 t hno.1 htb hno.2.1 hno.2.2.1 hno.2.2.2)
  · have hge : p6 ≤ t := by
      by_contra hlt; push Not at hlt
      have hb1 : ¬ Bad315 (624 + p4 + p5 - t) := not_bad315_of_gt (by omega)
      have hb2 : ¬ extraP5 p4 (p5 - p4) t := fun hx => by have := extraP5_bounds hx; omega
      have hb3 : ¬ extraP5 p4 (p5 - p4) (624 + p4 + p5 - t) := fun hx => by have := extraP5_bounds hx; omega
      exact hno ⟨by omega, hb1, hb2, hb3⟩
    have hok : ¬ Bad315 (t - p6) ∧ ¬ Bad315 (624 + p4 + p5 - (t - p6)) ∧
        ¬ extraP5 p4 (p5 - p4) (t - p6) ∧ ¬ extraP5 p4 (p5 - p4) (624 + p4 + p5 - (t - p6)) := by
      have hnr : ¬ Bad315 (624 + p4 + p5 - (t - p6)) := by
        rwa [show 624 + p4 + p5 - (t - p6) = 624 + p4 + p5 + p6 - t by omega]
      by_cases htL : t ≤ 624 + p4 + p5
      · have hbad : Bad315 (624 + p4 + p5 - t) ∨ extraP5 p4 (p5 - p4) t ∨
            extraP5 p4 (p5 - p4) (624 + p4 + p5 - t) := by
          by_cases a : Bad315 (624 + p4 + p5 - t); · exact Or.inl a
          by_cases b : extraP5 p4 (p5 - p4) t; · exact Or.inr (Or.inl b)
          exact Or.inr (Or.inr (by by_contra c; exact hno ⟨htL, a, b, c⟩))
        have hnr_ex : ¬ extraP5 p4 (p5 - p4) (624 + p4 + p5 + p6 - t) := by
          intro hx; have := extraP5_bounds hx
          rcases hbad with hb | hb | hb
          · unfold Bad315 at hb; unfold extraP5 at hx
            rcases hx with ⟨ha, h|h|h⟩ | ⟨ha, h|h|h⟩ | ⟨ha, h|h⟩ | ⟨ha, h⟩
            all_goals rcases hb with k|k|k|k|k|k|k|k <;> omega
          · have := extraP5_bounds hb; omega
          · have := extraP5_bounds hb; omega
        refine ⟨?_, hnr, ?_, by rwa [show 624 + p4 + p5 - (t - p6) = 624 + p4 + p5 + p6 - t by omega]⟩
        · rcases hbad with hb | hb | hb
          · unfold Bad315 at hb; rcases hb with h|h|h|h|h|h|h|h <;> (unfold Bad315; omega)
          · intro hbt; unfold extraP5 at hb; unfold Bad315 at hbt
            rcases hb with ⟨ha, h|h|h⟩ | ⟨ha, h|h|h⟩ | ⟨ha, h|h⟩ | ⟨ha, h⟩
            all_goals rcases hbt with k|k|k|k|k|k|k|k <;> omega
          · intro hbt; unfold extraP5 at hb; unfold Bad315 at hbt
            rcases hb with ⟨ha, h|h|h⟩ | ⟨ha, h|h|h⟩ | ⟨ha, h|h⟩ | ⟨ha, h⟩
            all_goals rcases hbt with k|k|k|k|k|k|k|k <;> omega
        · intro hx; have := extraP5_bounds hx
          rcases hbad with hb | hb | hb
          · unfold Bad315 at hb; unfold extraP5 at hx
            rcases hx with ⟨ha, h|h|h⟩ | ⟨ha, h|h|h⟩ | ⟨ha, h|h⟩ | ⟨ha, h⟩
            all_goals rcases hb with k|k|k|k|k|k|k|k <;> omega
          · have := extraP5_bounds hb; omega
          · have := extraP5_bounds hb; omega
      · refine ⟨by unfold Bad315; omega, hnr,
          fun hx => by have := extraP5_bounds hx; omega,
          fun hx => by
            rw [show 624 + p4 + p5 - (t - p6) = 624 + p4 + p5 + p6 - t by omega] at hx
            have := extraP5_bounds hx; omega⟩
    have hrep := repr_insert_yes hnot6 (hS2 (t - p6) (by omega) hok.1 hok.2.1 hok.2.2.1 hok.2.2.2)
    rwa [show t - p6 + p6 = t by omega] at hrep

private def keys2_base : List (ℕ × ℕ) := [
    (1, 0), (3, 0), (5, 0), (7, 0), (9, 0), (15, 0), (21, 0), (35, 0), (45, 0), (63, 0),
    (105, 0), (315, 0), (1, 1), (1, 2), (1, 4)
  ]
private def keys2_rem : List (ℕ × ℕ) := [
    (3, 1), (3, 2), (3, 4), (5, 1), (5, 2), (5, 4), (7, 1), (7, 2), (7, 4), (9, 1),
    (9, 2), (9, 4), (15, 1), (15, 2), (15, 4), (21, 1), (21, 2), (21, 4), (35, 1), (35, 2),
    (35, 4), (45, 1), (45, 2), (45, 4), (63, 1), (63, 2), (63, 4), (105, 1), (105, 2), (105, 4),
    (315, 1), (315, 2), (315, 4), (1, 3), (1, 5), (1, 6), (3, 3), (3, 5), (3, 6), (5, 3),
    (5, 5), (5, 6), (7, 3), (7, 5), (7, 6), (9, 3), (9, 5), (9, 6), (15, 3), (15, 5),
    (15, 6), (21, 3), (21, 5), (21, 6), (35, 3), (35, 5), (35, 6), (45, 3), (45, 5), (45, 6),
    (63, 3), (63, 5), (63, 6), (105, 3), (105, 5), (105, 6), (315, 3), (315, 5), (315, 6), (1, 7),
    (3, 7), (5, 7), (7, 7), (9, 7), (15, 7), (21, 7), (35, 7), (45, 7), (63, 7), (105, 7)
  ]

private lemma part2_build {p4 p5 p6 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h4_lo : 331 ≤ p4) (h4_hi : p4 ≤ 401)
    (h45 : p4 + 2 ≤ p5) (h5_hi : p5 ≤ 449) (h56 : p5 + 2 ≤ p6) (h6_hi : p6 ≤ 557)
    (hp4_odd : Odd p4) (hp5_odd : Odd p5) (hp6_odd : Odd p6)
    (hnot_exc : ¬ (p5 - p4 = 2 ∧ p6 - p4 = 4) ∧ ¬ (p5 - p4 = 2 ∧ p6 - p4 = 6) ∧
                ¬ (p5 - p4 = 4 ∧ p6 - p4 = 6) ∧ ¬ (p5 - p4 = 4 ∧ p6 - p4 = 10) ∧
                ¬ (p5 - p4 = 6 ∧ p6 - p4 = 10)) :
    ∃ S1 : Finset ℕ, Gap315G 0 0 S1 (S1.sum id) ∧
      (∀ x ∈ S1, x < 315 * p4 * p5 * p6 ∧ x ∣ 315 * p4 * p5 * p6) ∧
      99 * (315 * p4 * p5 * p6) ≤ 100 * S1.sum id ∧
      16 * 1457 + 2500 ≤ S1.sum id ∧ 10 ^ 10 ≤ 315 * p4 * p5 * p6 := by
  let S0 : Finset ℕ := insert p6 (insert p5 (insert p4 D315))
  let rem : List ℕ := keys2_rem.map (eval3 p4 p5 p6)
  have hnot_28 : ¬ (p5 - p4 = 2 ∧ p6 - p4 = 8) := by
    rintro ⟨ha, hb⟩
    have hp4_l : p4 = 331 ∨ p4 = 337 ∨ p4 = 347 ∨ p4 = 349 ∨ p4 = 353 ∨ p4 = 359 ∨
        p4 = 367 ∨ p4 = 373 ∨ p4 = 379 ∨ p4 = 383 ∨ p4 = 389 ∨ p4 = 397 ∨ p4 = 401 := by
      interval_cases p4 <;> first | (simp; done) | (norm_num at hp4)
    rcases hp4_l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show p5 = 333 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 339 by omega] at hp5; norm_num at hp5
    · rw [show p6 = 355 by omega] at hp6; norm_num at hp6
    · rw [show p5 = 351 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 355 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 361 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 369 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 375 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 381 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 385 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 391 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 399 by omega] at hp5; norm_num at hp5
    · rw [show p5 = 403 by omega] at hp5; norm_num at hp5
  have hS0 := gap315_part2_S0 h4_lo h4_hi h45 h5_hi h56 h6_hi hp4_odd hp5_odd hp6_odd hnot_exc hnot_28
  have hk_ok : ∀ x ∈ keys2_rem, x.1 ∣ 315 ∧ x.2 < 8 := by decide
  have hb_ok : ∀ x ∈ keys2_base, x.1 ∣ 315 ∧ x.2 < 8 := by decide
  have hnd : rem.Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy =>
      eval3_inj hp4 hp5 hp6 (by omega) (by omega) (by omega) (hk_ok x hx) (hk_ok y hy) hxy)
      (by decide : keys2_rem.Nodup)
  have hS0_keys : ∀ d ∈ S0, ∃ y ∈ keys2_base, eval3 p4 p5 p6 y = d := by
    intro d hd; simp only [S0, Finset.mem_insert] at hd
    rcases hd with rfl | rfl | rfl | hdD
    · exact ⟨(1, 4), by decide, by simp [eval3]⟩
    · exact ⟨(1, 2), by decide, by simp [eval3]⟩
    · exact ⟨(1, 1), by decide, by simp [eval3]⟩
    · exact ⟨(d, 0), by
        have : d ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] : List ℕ) := (by decide : ∀ z ∈ D315, z ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] : List ℕ)) d hdD
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide, by simp [eval3]⟩
  have hnot_S0 : ∀ d ∈ rem, d ∉ S0 := by
    intro d hd hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨y, hy, hyx⟩ := hS0_keys _ hmem
    have hxy := eval3_inj hp4 hp5 hp6 (by omega) (by omega) (by omega) (hk_ok x hx) (hb_ok y hy) hyx.symm
    exact (by decide : ∀ a ∈ keys2_rem, a ∉ keys2_base) x hx (hxy ▸ hy)
  have hch : chain315 (624 + p4 + p5 + p6) rem := by
    have hcs : ∀ (L d : ℕ) (rest : List ℕ), 316 ≤ d → d + 635 ≤ L → chain315 (L + d) rest → chain315 L (d :: rest) :=
      fun _ _ _ h1 h2 h3 => ⟨h1, by omega, Or.inl (by omega), h3⟩
    have hcs0 : ∀ (L d : ℕ) (rest : List ℕ), 316 ≤ d → d + 317 ≤ L → (634 < L - d ∨ ¬ Bad315Sum (L - d)) → chain315 (L + d) rest → chain315 L (d :: rest) :=
      fun _ _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
    have hp4_6 : p4 + 6 ≤ p6 := by
      by_contra hlt; push Not at hlt
      obtain ⟨k4, hk4⟩ := hp4_odd; obtain ⟨k5, hk5⟩ := hp5_odd; obtain ⟨k6, hk6⟩ := hp6_odd
      have h5 : p5 = p4 + 2 := by omega
      have h6 : p6 = p4 + 4 := by omega
      have hmod : p4 % 3 = 1 ∨ p4 % 3 = 2 := by
        have : p4 % 3 ≠ 0 := fun h0 => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp4).mp (Nat.dvd_of_mod_eq_zero h0); omega
        omega
      rcases hmod with hm | hm
      · have hd : 3 ∣ p5 := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp5).mp hd; omega
      · have hd : 3 ∣ p6 := by omega
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp6).mp hd; omega
    have h45_ge : 331 * p5 ≤ p4 * p5 := Nat.mul_le_mul_right p5 h4_lo
    have h46_ge : 331 * p6 ≤ p4 * p6 := Nat.mul_le_mul_right p6 h4_lo
    have h56_ge : 331 * p6 ≤ p5 * p6 := Nat.mul_le_mul_right p6 (by omega)
    have h5_lo : 333 ≤ p5 := by omega
    have h6_lo : 337 ≤ p6 := by omega
    have h45_le_46 : p4 * p5 ≤ p4 * p6 := Nat.mul_le_mul_left p4 (by omega)
    have h46_le_56 : p4 * p6 ≤ p5 * p6 := Nat.mul_le_mul_right p6 (by omega)
    have h456_ge : 331 * (p5 * p6) ≤ p4 * (p5 * p6) := Nat.mul_le_mul_right _ h4_lo
    have h456_ub : p4 * (p5 * p6) ≤ 401 * (p5 * p6) := Nat.mul_le_mul_right _ h4_hi
    have h56_ub : p5 * p6 ≤ 449 * p6 := Nat.mul_le_mul_right p6 h5_hi
    have h46_ub : p4 * p6 ≤ 401 * p6 := Nat.mul_le_mul_right p6 h4_hi
    have h45_ub : p4 * p5 ≤ 401 * p5 := Nat.mul_le_mul_right p5 h4_hi
    have h4_le_5 : p4 ≤ p5 := by omega
    have h5_le_6 : p5 ≤ p6 := by omega
    have hp6_hi : p6 ≤ 557 := h6_hi
    have h45_ub' : p4 * p5 ≤ 401 * 449 := le_trans h45_ub (Nat.mul_le_mul_left 401 h5_hi)
    have h46_ub' : p4 * p6 ≤ 401 * 557 := le_trans h46_ub (Nat.mul_le_mul_left 401 h6_hi)
    have h56_ub' : p5 * p6 ≤ 449 * 557 := le_trans h56_ub (Nat.mul_le_mul_left 449 h6_hi)
    have h45_lo' : 331 * 333 ≤ p4 * p5 := le_trans (Nat.mul_le_mul_left 331 h5_lo) h45_ge
    have h46_lo' : 331 * 337 ≤ p4 * p6 := le_trans (Nat.mul_le_mul_left 331 h6_lo) h46_ge
    have h56_lo' : 331 * 337 ≤ p5 * p6 := le_trans (Nat.mul_le_mul_left 331 h6_lo) h56_ge
    simp only [rem, keys2_rem, eval3, List.map_cons, List.map_nil, Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul, mul_assoc]
    apply hcs0 _ _ _ (by omega) (by omega) (by
      by_cases hgt : 634 < (624 + p4 + p5 + p6) - 3 * p4
      · exact Or.inl hgt
      · right
        have hne634 : (624 + p4 + p5 + p6) - 3 * p4 ≠ 634 := by
          intro h634
          obtain ⟨k4, hk4⟩ := hp4_odd; obtain ⟨k5, hk5⟩ := hp5_odd; obtain ⟨k6, hk6⟩ := hp6_odd
          have hcases : (p5 - p4 = 2 ∧ p6 - p4 = 8) ∨ (p5 - p4 = 4 ∧ p6 - p4 = 6) := by omega
          exact hcases.elim hnot_28 hnot_exc.2.2.1
        unfold Bad315Sum; omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    apply hcs _ _ _ (by omega) (by omega)
    exact trivial
  have hG := gap315_foldl rem S0 (624 + p4 + p5 + p6) hS0 hnd hnot_S0 hch
  let S1 : Finset ℕ := rem.foldl (fun acc d => insert d acc) S0
  have hsum_eq : S1.sum id = 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) - 315 * p4 * p5 * p6 := by
    have hsplit : ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, x.2 < 8) →
        (xs.map (eval3 p4 p5 p6)).sum =
        ((xs.filter (fun z => z.2 == 0)).map (·.1)).sum +
        ((xs.filter (fun z => z.2 == 1)).map (·.1)).sum * p4 +
        ((xs.filter (fun z => z.2 == 2)).map (·.1)).sum * p5 +
        ((xs.filter (fun z => z.2 == 3)).map (·.1)).sum * (p4 * p5) +
        ((xs.filter (fun z => z.2 == 4)).map (·.1)).sum * p6 +
        ((xs.filter (fun z => z.2 == 5)).map (·.1)).sum * (p4 * p6) +
        ((xs.filter (fun z => z.2 == 6)).map (·.1)).sum * (p5 * p6) +
        ((xs.filter (fun z => z.2 == 7)).map (·.1)).sum * (p4 * p5 * p6) := by
      intro xs hbd; induction xs with
      | nil => simp
      | cons x xs ih =>
        have hx := hbd x (by simp)
        have hih := ih (fun y hy => hbd y (by simp [hy]))
        have hm : x.2 = 0 ∨ x.2 = 1 ∨ x.2 = 2 ∨ x.2 = 3 ∨ x.2 = 4 ∨ x.2 = 5 ∨ x.2 = 6 ∨ x.2 = 7 := by omega
        rcases hm with h|h|h|h|h|h|h|h
        all_goals
          simp only [List.map_cons, List.sum_cons, List.filter_cons, h, eval3,
            Nat.reduceBEq, Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false,
            Bool.false_eq_true, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul, hih]
          ring
    have heq := hsplit keys2_rem (fun x hx => (hk_ok x hx).2)
    have h0 : ((keys2_rem.filter (fun z => z.2 == 0)).map (·.1)).sum = 0 := by decide
    have h1 : ((keys2_rem.filter (fun z => z.2 == 1)).map (·.1)).sum = 623 := by decide
    have h2 : ((keys2_rem.filter (fun z => z.2 == 2)).map (·.1)).sum = 623 := by decide
    have h3 : ((keys2_rem.filter (fun z => z.2 == 3)).map (·.1)).sum = 624 := by decide
    have h4 : ((keys2_rem.filter (fun z => z.2 == 4)).map (·.1)).sum = 623 := by decide
    have h5 : ((keys2_rem.filter (fun z => z.2 == 5)).map (·.1)).sum = 624 := by decide
    have h6 : ((keys2_rem.filter (fun z => z.2 == 6)).map (·.1)).sum = 624 := by decide
    have h7 : ((keys2_rem.filter (fun z => z.2 == 7)).map (·.1)).sum = 309 := by decide
    rw [h0, h1, h2, h3, h4, h5, h6, h7] at heq
    rw [hG.1, show rem.sum = (keys2_rem.map (eval3 p4 p5 p6)).sum from rfl, heq]
    have hle : 315 * (p4 * p5 * p6) ≤ 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ p4) (Nat.le_succ p5)) (Nat.le_succ p6)
      calc 315 * (p4 * p5 * p6) ≤ 624 * (p4 * p5 * p6) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 624 * ((p4 + 1) * (p5 + 1) * (p6 + 1)) := Nat.mul_le_mul_left 624 hm
        _ = 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) := by ring
    rw [show 315 * p4 * p5 * p6 = 315 * (p4 * p5 * p6) by ring]
    zify [hle]; ring
  have hval_mem : ∀ x : ℕ × ℕ, x.1 ∣ 315 → x.2 < 8 → x ≠ (315, 7) →
      eval3 p4 p5 p6 x < 315 * p4 * p5 * p6 ∧ eval3 p4 p5 p6 x ∣ 315 * p4 * p5 * p6 := by
    intro ⟨k, m⟩ hk hm hne
    have hkle : k ≤ 315 := Nat.le_of_dvd (by decide) hk
    dsimp [eval3]
    refine ⟨?_, Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hk
      (by split_ifs <;> [exact dvd_rfl; exact one_dvd _]))
      (by split_ifs <;> [exact dvd_rfl; exact one_dvd _]))
      (by split_ifs <;> [exact dvd_rfl; exact one_dvd _])⟩
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    have hklt_p : 0 < p4 ∧ 0 < p5 ∧ 0 < p6 := ⟨by omega, by omega, by omega⟩
    have hm1 : 1 < p4 ∧ 1 < p5 ∧ 1 < p6 := ⟨by omega, by omega, by omega⟩
    rcases hm_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      calc k ≤ 315 := hkle
        _ < 315 * p4 := lt_mul_of_one_lt_right (by decide) hm1.1
        _ ≤ 315 * p4 * p5 := Nat.le_mul_of_pos_right _ hklt_p.2.1
        _ ≤ 315 * p4 * p5 * p6 := Nat.le_mul_of_pos_right _ hklt_p.2.2
    · simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      calc k * p4 ≤ 315 * p4 := Nat.mul_le_mul_right _ hkle
        _ < 315 * p4 * p5 := lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hklt_p.1) hm1.2.1
        _ ≤ 315 * p4 * p5 * p6 := Nat.le_mul_of_pos_right _ hklt_p.2.2
    · simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      calc k * p5 ≤ 315 * p5 := Nat.mul_le_mul_right _ hkle
        _ < 315 * p4 * p5 := by
            rw [show 315 * p4 * p5 = (315 * p5) * p4 by ring]
            exact lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hklt_p.2.1) hm1.1
        _ ≤ 315 * p4 * p5 * p6 := Nat.le_mul_of_pos_right _ hklt_p.2.2
    · simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      calc k * p4 * p5 ≤ 315 * p4 * p5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkle)
        _ < 315 * p4 * p5 * p6 := lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (by decide) hklt_p.1) hklt_p.2.1) hm1.2.2
    · simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      calc k * p6 ≤ 315 * p6 := Nat.mul_le_mul_right _ hkle
        _ < 315 * p4 * p5 * p6 := by
            rw [show 315 * p4 * p5 * p6 = (315 * p6) * (p4 * p5) by ring]
            exact lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hklt_p.2.2) (by nlinarith only [hm1.1, hm1.2.1])
    · simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      calc k * p4 * p6 ≤ 315 * p4 * p6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkle)
        _ < 315 * p4 * p5 * p6 := by
            rw [show 315 * p4 * p5 * p6 = (315 * p4 * p6) * p5 by ring]
            exact lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (by decide) hklt_p.1) hklt_p.2.2) hm1.2.1
    · simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      calc k * p5 * p6 ≤ 315 * p5 * p6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkle)
        _ < 315 * p4 * p5 * p6 := by
            rw [show 315 * p4 * p5 * p6 = (315 * p5 * p6) * p4 by ring]
            exact lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (by decide) hklt_p.2.1) hklt_p.2.2) hm1.1
    · have hklt : k < 315 := by by_contra hge; exact hne (by ext <;> omega)
      simp only [Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hklt hklt_p.1) hklt_p.2.1) hklt_p.2.2
  have hS1_mem : ∀ x ∈ S1, x < 315 * p4 * p5 * p6 ∧ x ∣ 315 * p4 * p5 * p6 := by
    refine foldl_insert_mem rem S0 (fun x => x < 315 * p4 * p5 * p6 ∧ x ∣ 315 * p4 * p5 * p6) ?_ ?_
    · intro x hx; obtain ⟨y, hy, rfl⟩ := hS0_keys x hx
      exact hval_mem y (hb_ok y hy).1 (hb_ok y hy).2 ((by decide : ∀ a ∈ keys2_base, a ≠ (315, 7)) y hy)
    · intro d hd; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      exact hval_mem x (hk_ok x hx).1 (hk_ok x hx).2 ((by decide : ∀ a ∈ keys2_rem, a ≠ (315, 7)) x hx)
  have hM_big : 10 ^ 10 ≤ 315 * p4 * p5 * p6 := by
    calc 10 ^ 10 ≤ 315 * 331 * 333 * 335 := by norm_num
      _ ≤ 315 * p4 * p5 * p6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h4_lo) (by omega)) (by omega)
  have hsum_99 : 99 * (315 * p4 * p5 * p6) ≤ 100 * (624 * (p4 + 1) * (p5 + 1) * (p6 + 1) - 315 * p4 * p5 * p6) := by
    have h1 : 315 * (p4 * p5 * p6) ≤ 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ p4) (Nat.le_succ p5)) (Nat.le_succ p6)
      calc 315 * (p4 * p5 * p6) ≤ 624 * (p4 * p5 * p6) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 624 * ((p4 + 1) * (p5 + 1) * (p6 + 1)) := Nat.mul_le_mul_left 624 hm
        _ = 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) := by ring
    have ha : 95 * (p4 * p5 * p6) ≤ 62400 * (p5 * p6) := by
      rw [show 95 * (p4 * p5 * p6) = (95 * p4) * (p5 * p6) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have hb : 95 * (p4 * p5 * p6) ≤ 62400 * (p4 * p6) := by
      rw [show 95 * (p4 * p5 * p6) = (95 * p5) * (p4 * p6) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have hc : 95 * (p4 * p5 * p6) ≤ 62400 * (p4 * p5) := by
      rw [show 95 * (p4 * p5 * p6) = (95 * p6) * (p4 * p5) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have htot : 62685 * (p4 * p5 * p6) ≤ 62400 * (p4 + 1) * (p5 + 1) * (p6 + 1) := by
      have hexp : 62400 * (p4 + 1) * (p5 + 1) * (p6 + 1) =
          62400 * (p4 * p5 * p6) + 62400 * (p5 * p6) + 62400 * (p4 * p6) + 62400 * (p4 * p5) +
          62400 * (p4 + p5 + p6 + 1) := by ring
      omega
    have h100 : 62400 * (p4 + 1) * (p5 + 1) * (p6 + 1) = 100 * (624 * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
    rw [show 315 * p4 * p5 * p6 = 315 * (p4 * p5 * p6) by ring]
    omega
  refine ⟨S1, by rwa [← hG.1] at hG, hS1_mem, by rwa [hsum_eq], by rw [hsum_eq]; omega, hM_big⟩

private lemma part2_lift_and_close {g1 g2 p4 p5 p6 p7 e4 e5 e6 e7 : ℕ} {S1 : Finset ℕ}
    (hg1 : g1 = 0 ∨ (660 ≤ g1 ∧ g1 ≤ 696)) (hg2 : g2 = 0 ∨ (1013 ≤ g2 ∧ g2 ≤ 1079))
    (hg1m : g1 % 12 ≠ 6) (hg2m : g2 % 12 ≠ 6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h4_lo : 331 ≤ p4) (h4_hi : p4 ≤ 401) (h45 : p4 + 2 ≤ p5) (h5_hi : p5 ≤ 449)
    (h56 : p5 + 2 ≤ p6) (h6_hi : p6 ≤ 557) (h67 : p6 + 2 ≤ p7) (h7_hi : p7 ≤ 1457)
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7)
    (hS1_gap : Gap315G g1 g2 S1 (S1.sum id))
    (hS1_mem : ∀ x ∈ S1, x < 315 * p4 * p5 * p6 ∧ x ∣ 315 * p4 * p5 * p6)
    (hS1_99 : 99 * (315 * p4 * p5 * p6) ≤ 100 * S1.sum id)
    (hS1_LA : 16 * 1457 + 2500 ≤ S1.sum id)
    (hΔ_mod : (σ 1 (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)) -
      2 * (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))) % 12 = 6)
    (hΔ_lt : (σ 1 (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)) -
      2 * (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))) * 100 <
      315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hw : (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)).Weird) : False := by
  have hg1_le : g1 ≤ 696 := by rcases hg1 with rfl | ⟨_, h⟩ <;> omega
  have hg2_le : g2 ≤ 1079 := by rcases hg2 with rfl | ⟨_, h⟩ <;> omega
  let M1 := 315 * p4 * p5 * p6
  have hnd7 : ¬ p7 ∣ M1 := coprime_prime_prod_dvd
    (not_dvd_315_of_prime hp7 (by omega)) (not_dvd_prime_lt hp7 hp4 (by omega))
    (not_dvd_prime_lt hp7 hp5 (by omega)) (not_dvd_prime_lt hp7 hp6 (by omega)) hp7
  obtain ⟨T7, hT7_gap, hT7_mem⟩ := gap315g_mul_pow hg1 hg2 hS1_gap hS1_mem hp7 hnd7
    (by omega) (by omega) (by omega) e7
  let M2 := M1 * p7 ^ e7
  have hT7_98 : 98 * M2 ≤ 100 * T7.sum id := by rw [hT7_gap.1]; exact mul_pow_lift_98 hp7 hS1_99
  have hM2_big : 10 ^ 10 ≤ M2 := by
    calc 10 ^ 10 ≤ 315 * 331 * 333 * 335 * 337 := by norm_num
      _ ≤ M2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h4_lo) (by omega)) (by omega))
          (le_trans (by omega) (le_self_pow₀ hp7.one_le (Nat.ne_of_gt he7)))
  have hbase : 315 * p4 * p5 * p6 * p7 ∣ M2 := Nat.mul_dvd_mul_left M1 (dvd_pow_self p7 (Nat.ne_of_gt he7))
  obtain ⟨U1, hU1_gap, hU1_mem, hU1_ge⟩ := gap315g_boost_pow hg1_le hg2_le hp4 hp5 hp6 hp7
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (e4 - 1) M2 (T7.sum id) T7 (by rwa [hT7_gap.1]) hT7_mem hT7_98 hM2_big
    (dvd_trans ⟨1, by ring⟩ hbase)
  let M3 := p4 ^ (e4 - 1) * M2
  have hM3_big : 10 ^ 10 ≤ M3 := le_trans hM2_big (Nat.le_mul_of_pos_left M2 (pow_pos hp4.pos _))
  obtain ⟨U2, hU2_gap, hU2_mem, hU2_ge⟩ := gap315g_boost_pow hg1_le hg2_le hp5 hp4 hp6 hp7
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (e5 - 1) M3 (U1.sum id) U1 hU1_gap (fun x hx => (hU1_mem x hx).2) hU1_ge hM3_big
    (dvd_trans (dvd_trans ⟨1, by ring⟩ hbase) (dvd_mul_left M2 _))
  let M4 := p5 ^ (e5 - 1) * M3
  have hM4_big : 10 ^ 10 ≤ M4 := le_trans hM3_big (Nat.le_mul_of_pos_left M3 (pow_pos hp5.pos _))
  obtain ⟨U3, hU3_gap, hU3_mem, hU3_ge⟩ := gap315g_boost_pow hg1_le hg2_le hp6 hp4 hp5 hp7
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (e6 - 1) M4 (U2.sum id) U2 hU2_gap (fun x hx => (hU2_mem x hx).2) hU2_ge hM4_big
    (dvd_trans (dvd_trans ⟨1, by ring⟩ hbase) (dvd_trans (dvd_mul_left M2 _) (dvd_mul_left M3 _)))
  have hM_eq : p6 ^ (e6 - 1) * M4 = 315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
    dsimp [M4, M3, M2, M1]
    have a4 : p4 ^ e4 = p4 ^ (e4 - 1) * p4 := by rw [← pow_succ]; congr 1; omega
    have a5 : p5 ^ e5 = p5 ^ (e5 - 1) * p5 := by rw [← pow_succ]; congr 1; omega
    have a6 : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by rw [← pow_succ]; congr 1; omega
    rw [a4, a5, a6]; ring
  exact finish_from_gap hU3_gap (by simpa only [hM_eq] using hU3_mem)
    (by simpa only [hM_eq] using hU3_ge) hΔ_lt
    (hM_eq ▸ le_trans hM4_big (Nat.le_mul_of_pos_left M4 (pow_pos hp6.pos _)))
    hg1_le hg2_le hg1m hg2m hΔ_mod rfl hw


private def checkStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && checkStrictSorted (b :: rest)

private lemma pairwise_lt_of_bool : ∀ (xs : List ℕ), checkStrictSorted xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [checkStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_bool (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hrest)

private lemma nodup_of_strictSorted (xs : List ℕ) (h : checkStrictSorted xs = true) : xs.Nodup :=
  (pairwise_lt_of_bool xs h).imp (fun hlt => ne_of_lt hlt)

private def checkAllP (p : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => p x && checkAllP p xs

private lemma allP_of_bool (p : ℕ → Bool) : ∀ (xs : List ℕ), checkAllP p xs = true → ∀ x ∈ xs, p x = true
  | [], _, _, h => by simp at h
  | a :: xs, h, x, hx => by
    simp only [checkAllP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact h.1
    · exact allP_of_bool p xs h.2 x hxs

private def kIdx : ℕ → ℕ
  | 1 => 0 | 3 => 1 | 5 => 2 | 7 => 3 | 9 => 4 | 15 => 5
  | 21 => 6 | 35 => 7 | 45 => 8 | 63 => 9 | 105 => 10 | 315 => 11 | _ => 12

private def checkKeysNodup (mask : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, m) :: rest =>
    let idx := kIdx k * 16 + m
    decide (¬ mask.testBit idx) && checkKeysNodup (mask ||| (1 <<< idx)) rest

private lemma keys_nodup_of_mask : ∀ (xs : List (ℕ × ℕ)) (mask : ℕ),
    checkKeysNodup mask xs = true → xs.Nodup
  | [], _, _ => List.nodup_nil
  | (k, m) :: rest, mask, hchk => by
    simp only [checkKeysNodup, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hset : ∀ (ys : List (ℕ × ℕ)) (mk idx : ℕ), mk.testBit idx = true →
        checkKeysNodup mk ys = true → ∀ y ∈ ys, kIdx y.1 * 16 + y.2 ≠ idx := by
      intro ys; induction ys with
      | nil => intro _ _ _ _ _ hy; simp at hy
      | cons a ys ih =>
        intro mk idx hbit hc y hy
        simp only [checkKeysNodup, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases List.mem_cons.mp hy with rfl | hys
        · intro heq; rw [heq] at hc; exact hc.1 hbit
        · exact ih (mk ||| (1 <<< (kIdx a.1 * 16 + a.2))) idx
            (by rw [Nat.testBit_or, hbit]; simp) hc.2 y hys
    have hcur_bit : (mask ||| (1 <<< (kIdx k * 16 + m))).testBit (kIdx k * 16 + m) = true := by
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp
    refine List.nodup_cons.mpr ⟨?_, keys_nodup_of_mask rest _ hchk.2⟩
    intro hmem
    exact hset rest _ _ hcur_bit hchk.2 (k, m) hmem rfl


-- 4 concrete exception triples!

private def bad315b (x : ℕ) : Bool := x == 2 || x == 307 || x == 310 || x == 311 || x == 312 || x == 313 || x == 314 || x == 317
private lemma bad315b_false_iff (x : ℕ) : bad315b x = false ↔ ¬ Bad315 x := by unfold bad315b Bad315; simp [and_assoc]
private def bad315B (x : ℕ) : Bool :=
  x == 2 || x == 307 || x == 310 || x == 311 || x == 312 || x == 313 || x == 314 || x == 317

private def badGB (g1 g2 x : ℕ) : Bool :=
  bad315B x || (g1 != 0 && x == g1) || (g2 != 0 && x == g2)

private lemma badG_of_badGB {g1 g2 x : ℕ} (h : badGB g1 g2 x = true) : BadG g1 g2 x := by
  unfold badGB bad315B at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  unfold BadG Bad315
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h) | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private lemma split_iv_of_bool (tbl : List (ℕ × ℕ × ℕ × ℕ)) (ivs : List (ℕ × ℕ)) (g1 g2 L : ℕ)
    (h : ivs.all (fun x => tbl.any (fun e => e.1 == x.1 && e.2.1 == x.2) || (x.1 == x.2 && (badGB g1 g2 x.1 || badGB g1 g2 (L - x.1)))) = true) :
    ∀ x ∈ ivs, (∃ e ∈ tbl, e.1 = x.1 ∧ e.2.1 = x.2) ∨ (x.1 = x.2 ∧ (BadG g1 g2 x.1 ∨ BadG g1 g2 (L - x.1))) := by
  intro x hx
  have hx' := List.all_eq_true.mp h x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hx'
  rcases hx' with ⟨e, he, h1, h2⟩ | ⟨heq, hb⟩
  · exact Or.inl ⟨e, he, h1, h2⟩
  · exact Or.inr ⟨heq, hb.elim (fun h1 => Or.inl (badG_of_badGB h1)) (fun h2 => Or.inr (badG_of_badGB h2))⟩

private lemma fold_eq_of_bool (ivs : List (ℕ × ℕ)) (target : ℕ)
    (h : (ivs.foldl (fun cur e => if e.1 ≤ cur then max cur (e.2 + 1) else cur) 0 == target) = true) :
    ivs.foldl (fun cur e => if e.1 ≤ cur then max cur (e.2 + 1) else cur) 0 = target :=
  beq_iff_eq.mp h

private lemma tbl_ok_of_bool (sm : ℕ → ℕ) (tbl : List (ℕ × ℕ × ℕ × ℕ))
    (h : tbl.all (fun e =>
      e.2.2.2 == sm e.2.2.1 &&
      decide (e.2.2.2 ≤ e.1) &&
      decide (e.2.1 ≤ e.2.2.2 + 624) &&
      ([2, 307, 310, 311, 312, 313, 314, 317] : List ℕ).all (fun b =>
        decide (¬ (e.1 ≤ e.2.2.2 + b ∧ e.2.2.2 + b ≤ e.2.1))) &&
      ([2, 307, 310, 311, 312, 313, 314, 317] : List ℕ).all (fun b =>
        decide (¬ (e.1 ≤ e.2.2.2 + (624 - b) ∧ e.2.2.2 + (624 - b) ≤ e.2.1)))) = true) :
    ∀ e ∈ tbl, e.2.2.2 = sm e.2.2.1 ∧ e.2.2.2 ≤ e.1 ∧ e.2.1 ≤ e.2.2.2 + 624 ∧
      (∀ b ∈ ([2, 307, 310, 311, 312, 313, 314, 317] : List ℕ), ¬ (e.1 ≤ e.2.2.2 + b ∧ e.2.2.2 + b ≤ e.2.1)) ∧
      (∀ b ∈ ([2, 307, 310, 311, 312, 313, 314, 317] : List ℕ), ¬ (e.1 ≤ e.2.2.2 + (624 - b) ∧ e.2.2.2 + (624 - b) ≤ e.2.1)) := by
  intro e he
  have h' := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h'
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private def sm6_347_349_353 (m : ℕ) : ℕ := (if (m / 1) % 2 == 1 then 347 else 0) + (if (m / 2) % 2 == 1 then 349 else 0) + (if (m / 4) % 2 == 1 then 353 else 0) + (if (m / 8) % 2 == 1 then 1041 else 0) + (if (m / 16) % 2 == 1 then 1047 else 0) + (if (m / 32) % 2 == 1 then 1059 else 0)
private def tbl_347_349_353 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 0, 0), (3, 306, 0, 0), (308, 309, 0, 0), (315, 316, 0, 0), (318, 621, 0, 0), (622, 659, 4, 353), (661, 662, 4, 353), (663, 663, 1, 347), (664, 665, 2, 349), (666, 968, 1, 347), (969, 1008, 6, 702), (1009, 1009, 5, 700), (1010, 1011, 6, 702), (1012, 1012, 3, 696), (1014, 1317, 3, 696), (1318, 1355, 7, 1049), (1356, 1357, 8, 1041), (1358, 1358, 7, 1049), (1359, 1662, 8, 1041), (1663, 1702, 18, 1396), (1703, 1704, 9, 1388), (1705, 1705, 18, 1396), (1706, 2009, 9, 1388), (2010, 2055, 22, 1749), (2056, 2358, 11, 1737), (2359, 2414, 39, 2108), (2415, 2711, 15, 2090), (2712, 2753, 41, 2447), (2754, 3056, 25, 2435), (3057, 3102, 43, 2796), (3103, 3405, 27, 2784), (3406, 3455, 47, 3149), (3456, 3758, 31, 3137), (3759, 3806, 60, 3500), (3808, 3809, 60, 3500), (3810, 3810, 57, 3494), (3811, 3812, 58, 3496), (3813, 4115, 57, 3494), (4116, 4155, 62, 3849), (4156, 4156, 61, 3847), (4157, 4158, 62, 3849), (4159, 4159, 59, 3843), (4161, 4464, 59, 3843), (4465, 4502, 63, 4196), (4504, 4505, 63, 4196), (4511, 4512, 63, 4196), (4514, 4817, 63, 4196), (4819, 4820, 63, 4196)]
private lemma base_347_349_353 : Gap315G 660 1013 (insert 1059 (insert 1047 (insert 1041 (insert 353 (insert 349 (insert 347 (D315))))))) 4820 := by
  have hsum : (insert 1059 (insert 1047 (insert 1041 (insert 353 (insert 349 (insert 347 (D315))))))).sum id = 4820 := by
    rw [Finset.sum_insert (by decide : (1059 : ℕ) ∉ insert 1047 (insert 1041 (insert 353 (insert 349 (insert 347 (D315)))))), id_eq]
    rw [Finset.sum_insert (by decide : (1047 : ℕ) ∉ insert 1041 (insert 353 (insert 349 (insert 347 (D315))))), id_eq]
    rw [Finset.sum_insert (by decide : (1041 : ℕ) ∉ insert 353 (insert 349 (insert 347 (D315)))), id_eq]
    rw [Finset.sum_insert (by decide : (353 : ℕ) ∉ insert 349 (insert 347 (D315))), id_eq]
    rw [Finset.sum_insert (by decide : (349 : ℕ) ∉ insert 347 (D315)), id_eq]
    rw [Finset.sum_insert (by decide : (347 : ℕ) ∉ D315), id_eq]
    rw [d315_sum]; norm_num
  refine ⟨hsum, ?_⟩
  have hlift : ∀ (m u : ℕ), Repr D315 u →
      Repr (insert 1059 (insert 1047 (insert 1041 (insert 353 (insert 349 (insert 347 (D315))))))) (u + sm6_347_349_353 m) := by
    intro m u hu
    have h0 : Repr (insert 347 D315) (u + (if (m / 1) % 2 == 1 then 347 else 0)) := by
      by_cases hb : (m / 1) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 347) (by decide) hu
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no hu
    have h1 : Repr (insert 349 (insert 347 (D315))) (u + (if (m / 1) % 2 == 1 then 347 else 0) + (if (m / 2) % 2 == 1 then 349 else 0)) := by
      by_cases hb : (m / 2) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 349) (by decide) h0
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h0
    have h2 : Repr (insert 353 (insert 349 (insert 347 (D315)))) (u + (if (m / 1) % 2 == 1 then 347 else 0) + (if (m / 2) % 2 == 1 then 349 else 0) + (if (m / 4) % 2 == 1 then 353 else 0)) := by
      by_cases hb : (m / 4) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 353) (by decide) h1
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h1
    have h3 : Repr (insert 1041 (insert 353 (insert 349 (insert 347 (D315))))) (u + (if (m / 1) % 2 == 1 then 347 else 0) + (if (m / 2) % 2 == 1 then 349 else 0) + (if (m / 4) % 2 == 1 then 353 else 0) + (if (m / 8) % 2 == 1 then 1041 else 0)) := by
      by_cases hb : (m / 8) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1041) (by decide) h2
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h2
    have h4 : Repr (insert 1047 (insert 1041 (insert 353 (insert 349 (insert 347 (D315)))))) (u + (if (m / 1) % 2 == 1 then 347 else 0) + (if (m / 2) % 2 == 1 then 349 else 0) + (if (m / 4) % 2 == 1 then 353 else 0) + (if (m / 8) % 2 == 1 then 1041 else 0) + (if (m / 16) % 2 == 1 then 1047 else 0)) := by
      by_cases hb : (m / 16) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1047) (by decide) h3
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h3
    have h5 : Repr (insert 1059 (insert 1047 (insert 1041 (insert 353 (insert 349 (insert 347 (D315))))))) (u + (if (m / 1) % 2 == 1 then 347 else 0) + (if (m / 2) % 2 == 1 then 349 else 0) + (if (m / 4) % 2 == 1 then 353 else 0) + (if (m / 8) % 2 == 1 then 1041 else 0) + (if (m / 16) % 2 == 1 then 1047 else 0) + (if (m / 32) % 2 == 1 then 1059 else 0)) := by
      by_cases hb : (m / 32) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1059) (by decide) h4
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h4
    simpa only [sm6_347_349_353, add_assoc] using h5
  have htbl_ok := tbl_ok_of_bool sm6_347_349_353 tbl_347_349_353 (by decide)
  have hcov_list : ∀ (rs : List (ℕ × ℕ × ℕ × ℕ)) (lo t : ℕ),
      (∀ e ∈ rs, True) →
      rs.foldl (fun cur e => if cur = e.1 then e.2.1 + 1 else cur) lo = lo → True := fun _ _ _ _ _ => trivial
  intro t ht htb htr
  have hbad_t : ∀ b ∈ ([2, 307, 310, 311, 312, 313, 314, 317] : List ℕ), t ≠ b ∧ t ≠ 4820 - b := by
    intro b hb; unfold BadG Bad315 at htb htr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hfind : ∃ e ∈ tbl_347_349_353, e.1 ≤ t ∧ t ≤ e.2.1 := by
    have hg : ∀ (rs : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ),
        (rs.foldl (fun cur e => if e.1 ≤ cur then max cur (e.2.1 + 1) else cur) a) ≥ t + 1 →
        a ≤ t → ∃ e ∈ rs, e.1 ≤ t ∧ t ≤ e.2.1 := by
      intro rs; induction rs with
      | nil => intro a h1 h2; simp at h1; omega
      | cons e es ih =>
        intro a h1 h2; simp only [List.foldl_cons] at h1
        by_cases he : e.1 ≤ a
        · rw [if_pos he] at h1
          by_cases ht_e : t ≤ e.2.1
          · exact ⟨e, by simp, by omega, ht_e⟩
          · obtain ⟨e', hmem, hlo, hhi⟩ := ih (max a (e.2.1 + 1)) h1 (by omega)
            exact ⟨e', by simp [hmem], hlo, hhi⟩
        · rw [if_neg he] at h1
          obtain ⟨e', hmem, hlo, hhi⟩ := ih a h1 h2
          exact ⟨e', by simp [hmem], hlo, hhi⟩
    have hg_bad : ∀ (rs : List (ℕ × ℕ)) (a : ℕ),
        (rs.foldl (fun cur e => if e.1 ≤ cur then max cur (e.2 + 1) else cur) a) = 4821 →
        a ≤ t → t ≤ 4820 → ∃ e ∈ rs, e.1 ≤ t ∧ t ≤ e.2 := by
      intro rs; induction rs with
      | nil => intro a h1 h2 h3; simp at h1; omega
      | cons e es ih =>
        intro a h1 h2 h3; simp only [List.foldl_cons] at h1
        by_cases he : e.1 ≤ a
        · rw [if_pos he] at h1
          by_cases ht_e : t ≤ e.2
          · exact ⟨e, by simp, by omega, ht_e⟩
          · obtain ⟨e', hmem, hlo, hhi⟩ := ih (max a (e.2 + 1)) h1 (by omega) h3
            exact ⟨e', by simp [hmem], hlo, hhi⟩
        · rw [if_neg he] at h1
          obtain ⟨e', hmem, hlo, hhi⟩ := ih a h1 h2 h3
          exact ⟨e', by simp [hmem], hlo, hhi⟩
    have hfold := fold_eq_of_bool ([(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 659), (660, 660), (661, 662), (663, 663), (664, 665), (666, 968), (969, 1008), (1009, 1009), (1010, 1011), (1012, 1012), (1013, 1013), (1014, 1317), (1318, 1355), (1356, 1357), (1358, 1358), (1359, 1662), (1663, 1702), (1703, 1704), (1705, 1705), (1706, 2009), (2010, 2055), (2056, 2358), (2359, 2414), (2415, 2711), (2712, 2753), (2754, 3056), (3057, 3102), (3103, 3405), (3406, 3455), (3456, 3758), (3759, 3806), (3807, 3807), (3808, 3809), (3810, 3810), (3811, 3812), (3813, 4115), (4116, 4155), (4156, 4156), (4157, 4158), (4159, 4159), (4160, 4160), (4161, 4464), (4465, 4502), (4503, 4503), (4504, 4505), (4506, 4506), (4507, 4507), (4508, 4508), (4509, 4509), (4510, 4510), (4511, 4512), (4513, 4513), (4514, 4817), (4818, 4818), (4819, 4820)] : List (ℕ × ℕ)) 4821 (by simp only [List.foldl_cons, List.foldl_nil]; norm_num)
    obtain ⟨⟨lo, hi⟩, hm, hlo, hhi⟩ := hg_bad [(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 659), (660, 660), (661, 662), (663, 663), (664, 665), (666, 968), (969, 1008), (1009, 1009), (1010, 1011), (1012, 1012), (1013, 1013), (1014, 1317), (1318, 1355), (1356, 1357), (1358, 1358), (1359, 1662), (1663, 1702), (1703, 1704), (1705, 1705), (1706, 2009), (2010, 2055), (2056, 2358), (2359, 2414), (2415, 2711), (2712, 2753), (2754, 3056), (3057, 3102), (3103, 3405), (3406, 3455), (3456, 3758), (3759, 3806), (3807, 3807), (3808, 3809), (3810, 3810), (3811, 3812), (3813, 4115), (4116, 4155), (4156, 4156), (4157, 4158), (4159, 4159), (4160, 4160), (4161, 4464), (4465, 4502), (4503, 4503), (4504, 4505), (4506, 4506), (4507, 4507), (4508, 4508), (4509, 4509), (4510, 4510), (4511, 4512), (4513, 4513), (4514, 4817), (4818, 4818), (4819, 4820)] 0 hfold (Nat.zero_le t) ht
    have hsplit_iv := split_iv_of_bool tbl_347_349_353 ([(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 659), (660, 660), (661, 662), (663, 663), (664, 665), (666, 968), (969, 1008), (1009, 1009), (1010, 1011), (1012, 1012), (1013, 1013), (1014, 1317), (1318, 1355), (1356, 1357), (1358, 1358), (1359, 1662), (1663, 1702), (1703, 1704), (1705, 1705), (1706, 2009), (2010, 2055), (2056, 2358), (2359, 2414), (2415, 2711), (2712, 2753), (2754, 3056), (3057, 3102), (3103, 3405), (3406, 3455), (3456, 3758), (3759, 3806), (3807, 3807), (3808, 3809), (3810, 3810), (3811, 3812), (3813, 4115), (4116, 4155), (4156, 4156), (4157, 4158), (4159, 4159), (4160, 4160), (4161, 4464), (4465, 4502), (4503, 4503), (4504, 4505), (4506, 4506), (4507, 4507), (4508, 4508), (4509, 4509), (4510, 4510), (4511, 4512), (4513, 4513), (4514, 4817), (4818, 4818), (4819, 4820)] : List (ℕ × ℕ)) 660 1013 4820 (by decide)
    rcases hsplit_iv (lo, hi) hm with ⟨e, he, hl, hh⟩ | ⟨heq, hb⟩
    · exact ⟨e, he, by omega, by omega⟩
    · have : t = lo := by omega
      subst this; exact (hb.elim (fun h => (htb h).elim) (fun h => (htr h).elim))
  obtain ⟨e, he, hle, hge⟩ := hfind
  obtain ⟨hsm, hs0_le, hhi_le, hno1, hno2⟩ := htbl_ok e he
  have hnb1 : ¬ Bad315 (t - e.2.2.2) := by
    intro hb; unfold Bad315 at hb
    rcases hb with h|h|h|h|h|h|h|h
    all_goals first | exact hno1 2 (by decide) ⟨by omega, by omega⟩ | exact hno1 307 (by decide) ⟨by omega, by omega⟩ | exact hno1 310 (by decide) ⟨by omega, by omega⟩ | exact hno1 311 (by decide) ⟨by omega, by omega⟩ | exact hno1 312 (by decide) ⟨by omega, by omega⟩ | exact hno1 313 (by decide) ⟨by omega, by omega⟩ | exact hno1 314 (by decide) ⟨by omega, by omega⟩ | exact hno1 317 (by decide) ⟨by omega, by omega⟩
  have hnb2 : ¬ Bad315 (624 - (t - e.2.2.2)) := by
    intro hb; unfold Bad315 at hb
    rcases hb with h|h|h|h|h|h|h|h
    all_goals first | exact hno2 2 (by decide) ⟨by omega, by omega⟩ | exact hno2 307 (by decide) ⟨by omega, by omega⟩ | exact hno2 310 (by decide) ⟨by omega, by omega⟩ | exact hno2 311 (by decide) ⟨by omega, by omega⟩ | exact hno2 312 (by decide) ⟨by omega, by omega⟩ | exact hno2 313 (by decide) ⟨by omega, by omega⟩ | exact hno2 314 (by decide) ⟨by omega, by omega⟩ | exact hno2 317 (by decide) ⟨by omega, by omega⟩
  have hrep := hlift e.2.2.1 (t - e.2.2.2) (gap315_D315.2 (t - e.2.2.2) (by omega) (not_badG0_iff.mpr hnb1) (not_badG0_iff.mpr hnb2))
  rw [← hsm, Nat.sub_add_cancel (by omega)] at hrep
  exact hrep

private def rem_347_349_353 : List ℕ := [
    1735, 1745, 1765, 2429, 2443, 2471, 3123, 3141, 3177, 5205,
    5235, 5295, 7287, 7329, 7413, 12145, 12215, 12355, 15615, 15705,
    15885, 21861, 21987, 22239, 36435, 36645, 37065, 109305, 109935, 111195,
    121103, 122491, 123197, 363309, 367473, 369591, 605515, 612455, 615985, 847721,
    857437, 862379, 1089927, 1102419, 1108773, 1816545, 1837365, 1847955, 2543163, 2572311,
    2587137, 4238605, 4287185, 4311895, 5449635, 5512095, 5543865, 7629489, 7716933, 7761411,
    12715815, 12861555, 12935685, 38147445, 38584665, 38807055, 42749359, 128248077, 213746795, 299245513,
    384744231, 641240385, 897736539, 1496227565, 1923721155, 2693209617, 4488682695
  ]

private lemma build_347_349_353 :
    ∃ S1 : Finset ℕ, Gap315G 660 1013 S1 13439084715 ∧
      (∀ x ∈ S1, x < 13466048085 ∧ x ∣ 13466048085) := by
  let S0 : Finset ℕ := insert 1059 (insert 1047 (insert 1041 (insert 353 (insert 349 (insert 347 (D315))))))
  have hnd : rem_347_349_353.Nodup := nodup_of_strictSorted rem_347_349_353 (by decide)
  have hnot_S0 : ∀ d ∈ rem_347_349_353, d ∉ S0 := by
    have hgt : ∀ x ∈ rem_347_349_353, decide (1060 ≤ x) = true :=
      allP_of_bool (fun x => decide (1060 ≤ x)) rem_347_349_353 (by decide)
    intro d hd hmem
    have hdg : 1060 ≤ d := of_decide_eq_true (hgt d hd)
    have hle : d ≤ 1059 := by
      simp only [S0, Finset.mem_insert] at hmem
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|hD
      all_goals first | omega | (have := Nat.le_of_dvd (by decide) (d315_mem d hD).2; omega)
    omega
  have hG := gap315g_foldl_big 660 1013 rem_347_349_353 S0 4820
    (by decide) (by decide) base_347_349_353 hnd hnot_S0
    (chain315G_of_bool rem_347_349_353 4820 (by decide))
  have hsum : 4820 + rem_347_349_353.sum = 13439084715 := by decide
  rw [hsum] at hG
  refine ⟨rem_347_349_353.foldl (fun acc d => insert d acc) S0, hG, ?_⟩
  refine foldl_insert_mem rem_347_349_353 S0 (fun x => x < 13466048085 ∧ x ∣ 13466048085) (by decide) ?_
  have hok : ∀ x ∈ rem_347_349_353, decide (x < 13466048085 ∧ 13466048085 % x = 0) = true :=
    allP_of_bool (fun x => decide (x < 13466048085 ∧ 13466048085 % x = 0)) rem_347_349_353 (by decide)
  intro x hx
  have h := of_decide_eq_true (hok x hx)
  exact ⟨h.1, Nat.dvd_of_mod_eq_zero h.2⟩

private def sm6_379_383_389 (m : ℕ) : ℕ := (if (m / 1) % 2 == 1 then 379 else 0) + (if (m / 2) % 2 == 1 then 383 else 0) + (if (m / 4) % 2 == 1 then 389 else 0) + (if (m / 8) % 2 == 1 then 1137 else 0) + (if (m / 16) % 2 == 1 then 1149 else 0) + (if (m / 32) % 2 == 1 then 1167 else 0)
private def tbl_379_383_389 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 0, 0), (3, 306, 0, 0), (308, 309, 0, 0), (315, 316, 0, 0), (318, 621, 0, 0), (622, 695, 4, 389), (697, 1000, 1, 379), (1001, 1078, 6, 772), (1080, 1383, 3, 762), (1384, 1457, 7, 1151), (1458, 1758, 8, 1137), (1759, 1834, 17, 1528), (1835, 2137, 9, 1516), (2138, 2217, 19, 1911), (2218, 2520, 11, 1899), (2521, 2606, 23, 2300), (2607, 2909, 15, 2288), (2910, 2989, 41, 2683), (2990, 3286, 25, 2665), (3287, 3372, 43, 3066), (3373, 3669, 27, 3048), (3670, 3761, 47, 3455), (3762, 4058, 31, 3437), (4059, 4148, 60, 3842), (4150, 4453, 57, 3832), (4454, 4531, 62, 4225), (4533, 4836, 59, 4215), (4837, 4910, 63, 4604), (4912, 4913, 63, 4604), (4919, 4920, 63, 4604), (4922, 5225, 63, 4604), (5227, 5228, 63, 4604)]
private lemma base_379_383_389 : Gap315G 696 1079 (insert 1167 (insert 1149 (insert 1137 (insert 389 (insert 383 (insert 379 (D315))))))) 5228 := by
  have hsum : (insert 1167 (insert 1149 (insert 1137 (insert 389 (insert 383 (insert 379 (D315))))))).sum id = 5228 := by
    rw [Finset.sum_insert (by decide : (1167 : ℕ) ∉ insert 1149 (insert 1137 (insert 389 (insert 383 (insert 379 (D315)))))), id_eq]
    rw [Finset.sum_insert (by decide : (1149 : ℕ) ∉ insert 1137 (insert 389 (insert 383 (insert 379 (D315))))), id_eq]
    rw [Finset.sum_insert (by decide : (1137 : ℕ) ∉ insert 389 (insert 383 (insert 379 (D315)))), id_eq]
    rw [Finset.sum_insert (by decide : (389 : ℕ) ∉ insert 383 (insert 379 (D315))), id_eq]
    rw [Finset.sum_insert (by decide : (383 : ℕ) ∉ insert 379 (D315)), id_eq]
    rw [Finset.sum_insert (by decide : (379 : ℕ) ∉ D315), id_eq]
    rw [d315_sum]; norm_num
  refine ⟨hsum, ?_⟩
  have hlift : ∀ (m u : ℕ), Repr D315 u →
      Repr (insert 1167 (insert 1149 (insert 1137 (insert 389 (insert 383 (insert 379 (D315))))))) (u + sm6_379_383_389 m) := by
    intro m u hu
    have h0 : Repr (insert 379 D315) (u + (if (m / 1) % 2 == 1 then 379 else 0)) := by
      by_cases hb : (m / 1) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 379) (by decide) hu
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no hu
    have h1 : Repr (insert 383 (insert 379 (D315))) (u + (if (m / 1) % 2 == 1 then 379 else 0) + (if (m / 2) % 2 == 1 then 383 else 0)) := by
      by_cases hb : (m / 2) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 383) (by decide) h0
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h0
    have h2 : Repr (insert 389 (insert 383 (insert 379 (D315)))) (u + (if (m / 1) % 2 == 1 then 379 else 0) + (if (m / 2) % 2 == 1 then 383 else 0) + (if (m / 4) % 2 == 1 then 389 else 0)) := by
      by_cases hb : (m / 4) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 389) (by decide) h1
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h1
    have h3 : Repr (insert 1137 (insert 389 (insert 383 (insert 379 (D315))))) (u + (if (m / 1) % 2 == 1 then 379 else 0) + (if (m / 2) % 2 == 1 then 383 else 0) + (if (m / 4) % 2 == 1 then 389 else 0) + (if (m / 8) % 2 == 1 then 1137 else 0)) := by
      by_cases hb : (m / 8) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1137) (by decide) h2
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h2
    have h4 : Repr (insert 1149 (insert 1137 (insert 389 (insert 383 (insert 379 (D315)))))) (u + (if (m / 1) % 2 == 1 then 379 else 0) + (if (m / 2) % 2 == 1 then 383 else 0) + (if (m / 4) % 2 == 1 then 389 else 0) + (if (m / 8) % 2 == 1 then 1137 else 0) + (if (m / 16) % 2 == 1 then 1149 else 0)) := by
      by_cases hb : (m / 16) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1149) (by decide) h3
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h3
    have h5 : Repr (insert 1167 (insert 1149 (insert 1137 (insert 389 (insert 383 (insert 379 (D315))))))) (u + (if (m / 1) % 2 == 1 then 379 else 0) + (if (m / 2) % 2 == 1 then 383 else 0) + (if (m / 4) % 2 == 1 then 389 else 0) + (if (m / 8) % 2 == 1 then 1137 else 0) + (if (m / 16) % 2 == 1 then 1149 else 0) + (if (m / 32) % 2 == 1 then 1167 else 0)) := by
      by_cases hb : (m / 32) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1167) (by decide) h4
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h4
    simpa only [sm6_379_383_389, add_assoc] using h5
  have htbl_ok := tbl_ok_of_bool sm6_379_383_389 tbl_379_383_389 (by decide)
  have hcov_list : ∀ (rs : List (ℕ × ℕ × ℕ × ℕ)) (lo t : ℕ),
      (∀ e ∈ rs, True) →
      rs.foldl (fun cur e => if cur = e.1 then e.2.1 + 1 else cur) lo = lo → True := fun _ _ _ _ _ => trivial
  intro t ht htb htr
  have hbad_t : ∀ b ∈ ([2, 307, 310, 311, 312, 313, 314, 317] : List ℕ), t ≠ b ∧ t ≠ 5228 - b := by
    intro b hb; unfold BadG Bad315 at htb htr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hfind : ∃ e ∈ tbl_379_383_389, e.1 ≤ t ∧ t ≤ e.2.1 := by
    have hg : ∀ (rs : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ),
        (rs.foldl (fun cur e => if e.1 ≤ cur then max cur (e.2.1 + 1) else cur) a) ≥ t + 1 →
        a ≤ t → ∃ e ∈ rs, e.1 ≤ t ∧ t ≤ e.2.1 := by
      intro rs; induction rs with
      | nil => intro a h1 h2; simp at h1; omega
      | cons e es ih =>
        intro a h1 h2; simp only [List.foldl_cons] at h1
        by_cases he : e.1 ≤ a
        · rw [if_pos he] at h1
          by_cases ht_e : t ≤ e.2.1
          · exact ⟨e, by simp, by omega, ht_e⟩
          · obtain ⟨e', hmem, hlo, hhi⟩ := ih (max a (e.2.1 + 1)) h1 (by omega)
            exact ⟨e', by simp [hmem], hlo, hhi⟩
        · rw [if_neg he] at h1
          obtain ⟨e', hmem, hlo, hhi⟩ := ih a h1 h2
          exact ⟨e', by simp [hmem], hlo, hhi⟩
    have hg_bad : ∀ (rs : List (ℕ × ℕ)) (a : ℕ),
        (rs.foldl (fun cur e => if e.1 ≤ cur then max cur (e.2 + 1) else cur) a) = 5229 →
        a ≤ t → t ≤ 5228 → ∃ e ∈ rs, e.1 ≤ t ∧ t ≤ e.2 := by
      intro rs; induction rs with
      | nil => intro a h1 h2 h3; simp at h1; omega
      | cons e es ih =>
        intro a h1 h2 h3; simp only [List.foldl_cons] at h1
        by_cases he : e.1 ≤ a
        · rw [if_pos he] at h1
          by_cases ht_e : t ≤ e.2
          · exact ⟨e, by simp, by omega, ht_e⟩
          · obtain ⟨e', hmem, hlo, hhi⟩ := ih (max a (e.2 + 1)) h1 (by omega) h3
            exact ⟨e', by simp [hmem], hlo, hhi⟩
        · rw [if_neg he] at h1
          obtain ⟨e', hmem, hlo, hhi⟩ := ih a h1 h2 h3
          exact ⟨e', by simp [hmem], hlo, hhi⟩
    have hfold := fold_eq_of_bool ([(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 695), (696, 696), (697, 1000), (1001, 1078), (1079, 1079), (1080, 1383), (1384, 1457), (1458, 1758), (1759, 1834), (1835, 2137), (2138, 2217), (2218, 2520), (2521, 2606), (2607, 2909), (2910, 2989), (2990, 3286), (3287, 3372), (3373, 3669), (3670, 3761), (3762, 4058), (4059, 4148), (4149, 4149), (4150, 4453), (4454, 4531), (4532, 4532), (4533, 4836), (4837, 4910), (4911, 4911), (4912, 4913), (4914, 4914), (4915, 4915), (4916, 4916), (4917, 4917), (4918, 4918), (4919, 4920), (4921, 4921), (4922, 5225), (5226, 5226), (5227, 5228)] : List (ℕ × ℕ)) 5229 (by simp only [List.foldl_cons, List.foldl_nil]; norm_num)
    obtain ⟨⟨lo, hi⟩, hm, hlo, hhi⟩ := hg_bad [(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 695), (696, 696), (697, 1000), (1001, 1078), (1079, 1079), (1080, 1383), (1384, 1457), (1458, 1758), (1759, 1834), (1835, 2137), (2138, 2217), (2218, 2520), (2521, 2606), (2607, 2909), (2910, 2989), (2990, 3286), (3287, 3372), (3373, 3669), (3670, 3761), (3762, 4058), (4059, 4148), (4149, 4149), (4150, 4453), (4454, 4531), (4532, 4532), (4533, 4836), (4837, 4910), (4911, 4911), (4912, 4913), (4914, 4914), (4915, 4915), (4916, 4916), (4917, 4917), (4918, 4918), (4919, 4920), (4921, 4921), (4922, 5225), (5226, 5226), (5227, 5228)] 0 hfold (Nat.zero_le t) ht
    have hsplit_iv := split_iv_of_bool tbl_379_383_389 ([(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 695), (696, 696), (697, 1000), (1001, 1078), (1079, 1079), (1080, 1383), (1384, 1457), (1458, 1758), (1759, 1834), (1835, 2137), (2138, 2217), (2218, 2520), (2521, 2606), (2607, 2909), (2910, 2989), (2990, 3286), (3287, 3372), (3373, 3669), (3670, 3761), (3762, 4058), (4059, 4148), (4149, 4149), (4150, 4453), (4454, 4531), (4532, 4532), (4533, 4836), (4837, 4910), (4911, 4911), (4912, 4913), (4914, 4914), (4915, 4915), (4916, 4916), (4917, 4917), (4918, 4918), (4919, 4920), (4921, 4921), (4922, 5225), (5226, 5226), (5227, 5228)] : List (ℕ × ℕ)) 696 1079 5228 (by decide)
    rcases hsplit_iv (lo, hi) hm with ⟨e, he, hl, hh⟩ | ⟨heq, hb⟩
    · exact ⟨e, he, by omega, by omega⟩
    · have : t = lo := by omega
      subst this; exact (hb.elim (fun h => (htb h).elim) (fun h => (htr h).elim))
  obtain ⟨e, he, hle, hge⟩ := hfind
  obtain ⟨hsm, hs0_le, hhi_le, hno1, hno2⟩ := htbl_ok e he
  have hnb1 : ¬ Bad315 (t - e.2.2.2) := by
    intro hb; unfold Bad315 at hb
    rcases hb with h|h|h|h|h|h|h|h
    all_goals first | exact hno1 2 (by decide) ⟨by omega, by omega⟩ | exact hno1 307 (by decide) ⟨by omega, by omega⟩ | exact hno1 310 (by decide) ⟨by omega, by omega⟩ | exact hno1 311 (by decide) ⟨by omega, by omega⟩ | exact hno1 312 (by decide) ⟨by omega, by omega⟩ | exact hno1 313 (by decide) ⟨by omega, by omega⟩ | exact hno1 314 (by decide) ⟨by omega, by omega⟩ | exact hno1 317 (by decide) ⟨by omega, by omega⟩
  have hnb2 : ¬ Bad315 (624 - (t - e.2.2.2)) := by
    intro hb; unfold Bad315 at hb
    rcases hb with h|h|h|h|h|h|h|h
    all_goals first | exact hno2 2 (by decide) ⟨by omega, by omega⟩ | exact hno2 307 (by decide) ⟨by omega, by omega⟩ | exact hno2 310 (by decide) ⟨by omega, by omega⟩ | exact hno2 311 (by decide) ⟨by omega, by omega⟩ | exact hno2 312 (by decide) ⟨by omega, by omega⟩ | exact hno2 313 (by decide) ⟨by omega, by omega⟩ | exact hno2 314 (by decide) ⟨by omega, by omega⟩ | exact hno2 317 (by decide) ⟨by omega, by omega⟩
  have hrep := hlift e.2.2.1 (t - e.2.2.2) (gap315_D315.2 (t - e.2.2.2) (by omega) (not_badG0_iff.mpr hnb1) (not_badG0_iff.mpr hnb2))
  rw [← hsm, Nat.sub_add_cancel (by omega)] at hrep
  exact hrep

private def rem_379_383_389 : List ℕ := [
    1895, 1915, 1945, 2653, 2681, 2723, 3411, 3447, 3501, 5685,
    5745, 5835, 7959, 8043, 8169, 13265, 13405, 13615, 17055, 17235,
    17505, 23877, 24129, 24507, 39795, 40215, 40845, 119385, 120645, 122535,
    145157, 147431, 148987, 435471, 442293, 446961, 725785, 737155, 744935, 1016099,
    1032017, 1042909, 1306413, 1326879, 1340883, 2177355, 2211465, 2234805, 3048297, 3096051,
    3128727, 5080495, 5160085, 5214545, 6532065, 6634395, 6704415, 9144891, 9288153, 9386181,
    15241485, 15480255, 15643635, 45724455, 46440765, 46930905, 56466073, 169398219, 282330365, 395262511,
    508194657, 846991095, 1185787533, 1976312555, 2540973285, 3557362599, 5928937665
  ]

private lemma build_379_383_389 :
    ∃ S1 : Finset ℕ, Gap315G 696 1079 S1 17724278205 ∧
      (∀ x ∈ S1, x < 17786812995 ∧ x ∣ 17786812995) := by
  let S0 : Finset ℕ := insert 1167 (insert 1149 (insert 1137 (insert 389 (insert 383 (insert 379 (D315))))))
  have hnd : rem_379_383_389.Nodup := nodup_of_strictSorted rem_379_383_389 (by decide)
  have hnot_S0 : ∀ d ∈ rem_379_383_389, d ∉ S0 := by
    have hgt : ∀ x ∈ rem_379_383_389, decide (1168 ≤ x) = true :=
      allP_of_bool (fun x => decide (1168 ≤ x)) rem_379_383_389 (by decide)
    intro d hd hmem
    have hdg : 1168 ≤ d := of_decide_eq_true (hgt d hd)
    have hle : d ≤ 1167 := by
      simp only [S0, Finset.mem_insert] at hmem
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|hD
      all_goals first | omega | (have := Nat.le_of_dvd (by decide) (d315_mem d hD).2; omega)
    omega
  have hG := gap315g_foldl_big 696 1079 rem_379_383_389 S0 5228
    (by decide) (by decide) base_379_383_389 hnd hnot_S0
    (chain315G_of_bool rem_379_383_389 5228 (by decide))
  have hsum : 5228 + rem_379_383_389.sum = 17724278205 := by decide
  rw [hsum] at hG
  refine ⟨rem_379_383_389.foldl (fun acc d => insert d acc) S0, hG, ?_⟩
  refine foldl_insert_mem rem_379_383_389 S0 (fun x => x < 17786812995 ∧ x ∣ 17786812995) (by decide) ?_
  have hok : ∀ x ∈ rem_379_383_389, decide (x < 17786812995 ∧ 17786812995 % x = 0) = true :=
    allP_of_bool (fun x => decide (x < 17786812995 ∧ 17786812995 % x = 0)) rem_379_383_389 (by decide)
  intro x hx
  have h := of_decide_eq_true (hok x hx)
  exact ⟨h.1, Nat.dvd_of_mod_eq_zero h.2⟩

private def sm6_349_353_359 (m : ℕ) : ℕ := (if (m / 1) % 2 == 1 then 349 else 0) + (if (m / 2) % 2 == 1 then 353 else 0) + (if (m / 4) % 2 == 1 then 359 else 0) + (if (m / 8) % 2 == 1 then 1047 else 0) + (if (m / 16) % 2 == 1 then 1059 else 0) + (if (m / 32) % 2 == 1 then 1077 else 0)
private def tbl_349_353_359 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 0, 0), (3, 306, 0, 0), (308, 309, 0, 0), (315, 316, 0, 0), (318, 621, 0, 0), (622, 665, 4, 359), (667, 970, 1, 349), (971, 1018, 6, 712), (1020, 1323, 3, 702), (1324, 1367, 7, 1061), (1368, 1668, 8, 1047), (1669, 1742, 36, 1436), (1743, 2017, 9, 1396), (2018, 2067, 19, 1761), (2068, 2370, 11, 1749), (2371, 2426, 23, 2120), (2427, 2729, 15, 2108), (2730, 2801, 52, 2495), (2802, 3076, 25, 2455), (3077, 3132, 43, 2826), (3133, 3429, 27, 2808), (3430, 3491, 47, 3185), (3492, 3788, 31, 3167), (3789, 3848, 60, 3542), (3850, 4153, 57, 3532), (4154, 4201, 62, 3895), (4203, 4506, 59, 3885), (4507, 4550, 63, 4244), (4552, 4553, 63, 4244), (4559, 4560, 63, 4244), (4562, 4865, 63, 4244), (4867, 4868, 63, 4244)]
private lemma base_349_353_359 : Gap315G 666 1019 (insert 1077 (insert 1059 (insert 1047 (insert 359 (insert 353 (insert 349 (D315))))))) 4868 := by
  have hsum : (insert 1077 (insert 1059 (insert 1047 (insert 359 (insert 353 (insert 349 (D315))))))).sum id = 4868 := by
    rw [Finset.sum_insert (by decide : (1077 : ℕ) ∉ insert 1059 (insert 1047 (insert 359 (insert 353 (insert 349 (D315)))))), id_eq]
    rw [Finset.sum_insert (by decide : (1059 : ℕ) ∉ insert 1047 (insert 359 (insert 353 (insert 349 (D315))))), id_eq]
    rw [Finset.sum_insert (by decide : (1047 : ℕ) ∉ insert 359 (insert 353 (insert 349 (D315)))), id_eq]
    rw [Finset.sum_insert (by decide : (359 : ℕ) ∉ insert 353 (insert 349 (D315))), id_eq]
    rw [Finset.sum_insert (by decide : (353 : ℕ) ∉ insert 349 (D315)), id_eq]
    rw [Finset.sum_insert (by decide : (349 : ℕ) ∉ D315), id_eq]
    rw [d315_sum]; norm_num
  refine ⟨hsum, ?_⟩
  have hlift : ∀ (m u : ℕ), Repr D315 u →
      Repr (insert 1077 (insert 1059 (insert 1047 (insert 359 (insert 353 (insert 349 (D315))))))) (u + sm6_349_353_359 m) := by
    intro m u hu
    have h0 : Repr (insert 349 D315) (u + (if (m / 1) % 2 == 1 then 349 else 0)) := by
      by_cases hb : (m / 1) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 349) (by decide) hu
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no hu
    have h1 : Repr (insert 353 (insert 349 (D315))) (u + (if (m / 1) % 2 == 1 then 349 else 0) + (if (m / 2) % 2 == 1 then 353 else 0)) := by
      by_cases hb : (m / 2) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 353) (by decide) h0
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h0
    have h2 : Repr (insert 359 (insert 353 (insert 349 (D315)))) (u + (if (m / 1) % 2 == 1 then 349 else 0) + (if (m / 2) % 2 == 1 then 353 else 0) + (if (m / 4) % 2 == 1 then 359 else 0)) := by
      by_cases hb : (m / 4) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 359) (by decide) h1
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h1
    have h3 : Repr (insert 1047 (insert 359 (insert 353 (insert 349 (D315))))) (u + (if (m / 1) % 2 == 1 then 349 else 0) + (if (m / 2) % 2 == 1 then 353 else 0) + (if (m / 4) % 2 == 1 then 359 else 0) + (if (m / 8) % 2 == 1 then 1047 else 0)) := by
      by_cases hb : (m / 8) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1047) (by decide) h2
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h2
    have h4 : Repr (insert 1059 (insert 1047 (insert 359 (insert 353 (insert 349 (D315)))))) (u + (if (m / 1) % 2 == 1 then 349 else 0) + (if (m / 2) % 2 == 1 then 353 else 0) + (if (m / 4) % 2 == 1 then 359 else 0) + (if (m / 8) % 2 == 1 then 1047 else 0) + (if (m / 16) % 2 == 1 then 1059 else 0)) := by
      by_cases hb : (m / 16) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1059) (by decide) h3
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h3
    have h5 : Repr (insert 1077 (insert 1059 (insert 1047 (insert 359 (insert 353 (insert 349 (D315))))))) (u + (if (m / 1) % 2 == 1 then 349 else 0) + (if (m / 2) % 2 == 1 then 353 else 0) + (if (m / 4) % 2 == 1 then 359 else 0) + (if (m / 8) % 2 == 1 then 1047 else 0) + (if (m / 16) % 2 == 1 then 1059 else 0) + (if (m / 32) % 2 == 1 then 1077 else 0)) := by
      by_cases hb : (m / 32) % 2 == 1
      · simp only [hb, ite_true]; exact repr_insert_yes (d := 1077) (by decide) h4
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero]; exact repr_insert_no h4
    simpa only [sm6_349_353_359, add_assoc] using h5
  have htbl_ok := tbl_ok_of_bool sm6_349_353_359 tbl_349_353_359 (by decide)
  have hcov_list : ∀ (rs : List (ℕ × ℕ × ℕ × ℕ)) (lo t : ℕ),
      (∀ e ∈ rs, True) →
      rs.foldl (fun cur e => if cur = e.1 then e.2.1 + 1 else cur) lo = lo → True := fun _ _ _ _ _ => trivial
  intro t ht htb htr
  have hbad_t : ∀ b ∈ ([2, 307, 310, 311, 312, 313, 314, 317] : List ℕ), t ≠ b ∧ t ≠ 4868 - b := by
    intro b hb; unfold BadG Bad315 at htb htr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hfind : ∃ e ∈ tbl_349_353_359, e.1 ≤ t ∧ t ≤ e.2.1 := by
    have hg : ∀ (rs : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ),
        (rs.foldl (fun cur e => if e.1 ≤ cur then max cur (e.2.1 + 1) else cur) a) ≥ t + 1 →
        a ≤ t → ∃ e ∈ rs, e.1 ≤ t ∧ t ≤ e.2.1 := by
      intro rs; induction rs with
      | nil => intro a h1 h2; simp at h1; omega
      | cons e es ih =>
        intro a h1 h2; simp only [List.foldl_cons] at h1
        by_cases he : e.1 ≤ a
        · rw [if_pos he] at h1
          by_cases ht_e : t ≤ e.2.1
          · exact ⟨e, by simp, by omega, ht_e⟩
          · obtain ⟨e', hmem, hlo, hhi⟩ := ih (max a (e.2.1 + 1)) h1 (by omega)
            exact ⟨e', by simp [hmem], hlo, hhi⟩
        · rw [if_neg he] at h1
          obtain ⟨e', hmem, hlo, hhi⟩ := ih a h1 h2
          exact ⟨e', by simp [hmem], hlo, hhi⟩
    have hg_bad : ∀ (rs : List (ℕ × ℕ)) (a : ℕ),
        (rs.foldl (fun cur e => if e.1 ≤ cur then max cur (e.2 + 1) else cur) a) = 4869 →
        a ≤ t → t ≤ 4868 → ∃ e ∈ rs, e.1 ≤ t ∧ t ≤ e.2 := by
      intro rs; induction rs with
      | nil => intro a h1 h2 h3; simp at h1; omega
      | cons e es ih =>
        intro a h1 h2 h3; simp only [List.foldl_cons] at h1
        by_cases he : e.1 ≤ a
        · rw [if_pos he] at h1
          by_cases ht_e : t ≤ e.2
          · exact ⟨e, by simp, by omega, ht_e⟩
          · obtain ⟨e', hmem, hlo, hhi⟩ := ih (max a (e.2 + 1)) h1 (by omega) h3
            exact ⟨e', by simp [hmem], hlo, hhi⟩
        · rw [if_neg he] at h1
          obtain ⟨e', hmem, hlo, hhi⟩ := ih a h1 h2 h3
          exact ⟨e', by simp [hmem], hlo, hhi⟩
    have hfold := fold_eq_of_bool ([(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 665), (666, 666), (667, 970), (971, 1018), (1019, 1019), (1020, 1323), (1324, 1367), (1368, 1668), (1669, 1742), (1743, 2017), (2018, 2067), (2068, 2370), (2371, 2426), (2427, 2729), (2730, 2801), (2802, 3076), (3077, 3132), (3133, 3429), (3430, 3491), (3492, 3788), (3789, 3848), (3849, 3849), (3850, 4153), (4154, 4201), (4202, 4202), (4203, 4506), (4507, 4550), (4551, 4551), (4552, 4553), (4554, 4554), (4555, 4555), (4556, 4556), (4557, 4557), (4558, 4558), (4559, 4560), (4561, 4561), (4562, 4865), (4866, 4866), (4867, 4868)] : List (ℕ × ℕ)) 4869 (by simp only [List.foldl_cons, List.foldl_nil]; norm_num)
    obtain ⟨⟨lo, hi⟩, hm, hlo, hhi⟩ := hg_bad [(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 665), (666, 666), (667, 970), (971, 1018), (1019, 1019), (1020, 1323), (1324, 1367), (1368, 1668), (1669, 1742), (1743, 2017), (2018, 2067), (2068, 2370), (2371, 2426), (2427, 2729), (2730, 2801), (2802, 3076), (3077, 3132), (3133, 3429), (3430, 3491), (3492, 3788), (3789, 3848), (3849, 3849), (3850, 4153), (4154, 4201), (4202, 4202), (4203, 4506), (4507, 4550), (4551, 4551), (4552, 4553), (4554, 4554), (4555, 4555), (4556, 4556), (4557, 4557), (4558, 4558), (4559, 4560), (4561, 4561), (4562, 4865), (4866, 4866), (4867, 4868)] 0 hfold (Nat.zero_le t) ht
    have hsplit_iv := split_iv_of_bool tbl_349_353_359 ([(0, 1), (2, 2), (3, 306), (307, 307), (308, 309), (310, 310), (311, 311), (312, 312), (313, 313), (314, 314), (315, 316), (317, 317), (318, 621), (622, 665), (666, 666), (667, 970), (971, 1018), (1019, 1019), (1020, 1323), (1324, 1367), (1368, 1668), (1669, 1742), (1743, 2017), (2018, 2067), (2068, 2370), (2371, 2426), (2427, 2729), (2730, 2801), (2802, 3076), (3077, 3132), (3133, 3429), (3430, 3491), (3492, 3788), (3789, 3848), (3849, 3849), (3850, 4153), (4154, 4201), (4202, 4202), (4203, 4506), (4507, 4550), (4551, 4551), (4552, 4553), (4554, 4554), (4555, 4555), (4556, 4556), (4557, 4557), (4558, 4558), (4559, 4560), (4561, 4561), (4562, 4865), (4866, 4866), (4867, 4868)] : List (ℕ × ℕ)) 666 1019 4868 (by decide)
    rcases hsplit_iv (lo, hi) hm with ⟨e, he, hl, hh⟩ | ⟨heq, hb⟩
    · exact ⟨e, he, by omega, by omega⟩
    · have : t = lo := by omega
      subst this; exact (hb.elim (fun h => (htb h).elim) (fun h => (htr h).elim))
  obtain ⟨e, he, hle, hge⟩ := hfind
  obtain ⟨hsm, hs0_le, hhi_le, hno1, hno2⟩ := htbl_ok e he
  have hnb1 : ¬ Bad315 (t - e.2.2.2) := by
    intro hb; unfold Bad315 at hb
    rcases hb with h|h|h|h|h|h|h|h
    all_goals first | exact hno1 2 (by decide) ⟨by omega, by omega⟩ | exact hno1 307 (by decide) ⟨by omega, by omega⟩ | exact hno1 310 (by decide) ⟨by omega, by omega⟩ | exact hno1 311 (by decide) ⟨by omega, by omega⟩ | exact hno1 312 (by decide) ⟨by omega, by omega⟩ | exact hno1 313 (by decide) ⟨by omega, by omega⟩ | exact hno1 314 (by decide) ⟨by omega, by omega⟩ | exact hno1 317 (by decide) ⟨by omega, by omega⟩
  have hnb2 : ¬ Bad315 (624 - (t - e.2.2.2)) := by
    intro hb; unfold Bad315 at hb
    rcases hb with h|h|h|h|h|h|h|h
    all_goals first | exact hno2 2 (by decide) ⟨by omega, by omega⟩ | exact hno2 307 (by decide) ⟨by omega, by omega⟩ | exact hno2 310 (by decide) ⟨by omega, by omega⟩ | exact hno2 311 (by decide) ⟨by omega, by omega⟩ | exact hno2 312 (by decide) ⟨by omega, by omega⟩ | exact hno2 313 (by decide) ⟨by omega, by omega⟩ | exact hno2 314 (by decide) ⟨by omega, by omega⟩ | exact hno2 317 (by decide) ⟨by omega, by omega⟩
  have hrep := hlift e.2.2.1 (t - e.2.2.2) (gap315_D315.2 (t - e.2.2.2) (by omega) (not_badG0_iff.mpr hnb1) (not_badG0_iff.mpr hnb2))
  rw [← hsm, Nat.sub_add_cancel (by omega)] at hrep
  exact hrep

private def rem_349_353_359 : List ℕ := [
    1745, 1765, 1795, 2443, 2471, 2513, 3141, 3177, 3231, 5235,
    5295, 5385, 7329, 7413, 7539, 12215, 12355, 12565, 15705, 15885,
    16155, 21987, 22239, 22617, 36645, 37065, 37695, 109935, 111195, 113085,
    123197, 125291, 126727, 369591, 375873, 380181, 615985, 626455, 633635, 862379,
    877037, 887089, 1108773, 1127619, 1140543, 1847955, 1879365, 1900905, 2587137, 2631111,
    2661267, 4311895, 4385185, 4435445, 5543865, 5638095, 5702715, 7761411, 7893333, 7983801,
    12935685, 13155555, 13306335, 38807055, 39466665, 39919005, 44227723, 132683169, 221138615, 309594061,
    398049507, 663415845, 928782183, 1547970305, 1990247535, 2786346549, 4643910915
  ]

private lemma build_349_353_359 :
    ∃ S1 : Finset ℕ, Gap315G 666 1019 S1 13901163255 ∧
      (∀ x ∈ S1, x < 13931732745 ∧ x ∣ 13931732745) := by
  let S0 : Finset ℕ := insert 1077 (insert 1059 (insert 1047 (insert 359 (insert 353 (insert 349 (D315))))))
  have hnd : rem_349_353_359.Nodup := nodup_of_strictSorted rem_349_353_359 (by decide)
  have hnot_S0 : ∀ d ∈ rem_349_353_359, d ∉ S0 := by
    have hgt : ∀ x ∈ rem_349_353_359, decide (1078 ≤ x) = true :=
      allP_of_bool (fun x => decide (1078 ≤ x)) rem_349_353_359 (by decide)
    intro d hd hmem
    have hdg : 1078 ≤ d := of_decide_eq_true (hgt d hd)
    have hle : d ≤ 1077 := by
      simp only [S0, Finset.mem_insert] at hmem
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|hD
      all_goals first | omega | (have := Nat.le_of_dvd (by decide) (d315_mem d hD).2; omega)
    omega
  have hG := gap315g_foldl_big 666 1019 rem_349_353_359 S0 4868
    (by decide) (by decide) base_349_353_359 hnd hnot_S0
    (chain315G_of_bool rem_349_353_359 4868 (by decide))
  have hsum : 4868 + rem_349_353_359.sum = 13901163255 := by decide
  rw [hsum] at hG
  refine ⟨rem_349_353_359.foldl (fun acc d => insert d acc) S0, hG, ?_⟩
  refine foldl_insert_mem rem_349_353_359 S0 (fun x => x < 13931732745 ∧ x ∣ 13931732745) (by decide) ?_
  have hok : ∀ x ∈ rem_349_353_359, decide (x < 13931732745 ∧ 13931732745 % x = 0) = true :=
    allP_of_bool (fun x => decide (x < 13931732745 ∧ 13931732745 % x = 0)) rem_349_353_359 (by decide)
  intro x hx
  have h := of_decide_eq_true (hok x hx)
  exact ⟨h.1, Nat.dvd_of_mod_eq_zero h.2⟩

private def keys3_base : List (ℕ × ℕ) := [
    (1, 0), (3, 0), (5, 0), (7, 0), (9, 0), (15, 0), (21, 0), (35, 0), (45, 0), (63, 0),
    (105, 0), (315, 0), (1, 1), (1, 2), (1, 4), (1, 8)
  ]
private def keys3_a : List (ℕ × ℕ) := [(3, 1), (3, 2), (3, 4), (3, 8), (5, 1), (5, 2), (5, 4), (5, 8), (7, 1), (7, 2), (7, 4), (7, 8), (9, 1), (9, 2), (9, 4), (9, 8), (15, 1), (15, 2), (15, 4), (15, 8), (21, 1), (21, 2), (21, 4), (21, 8), (35, 1), (35, 2), (35, 4), (35, 8), (45, 1), (45, 2), (45, 4), (45, 8), (63, 1), (63, 2), (63, 4), (63, 8), (105, 1), (105, 2), (105, 4), (105, 8), (315, 1), (315, 2), (315, 4), (315, 8), (1, 3), (1, 5), (1, 9), (1, 6), (1, 10), (1, 12), (3, 3), (3, 5), (3, 9), (3, 6), (3, 10), (3, 12), (5, 3), (5, 5), (5, 9), (5, 6)]
private def keys3_b : List (ℕ × ℕ) := [(5, 10), (5, 12), (7, 3), (7, 5), (7, 9), (7, 6), (7, 10), (7, 12), (9, 3), (9, 5), (9, 9), (9, 6), (9, 10), (9, 12), (15, 3), (15, 5), (15, 9), (15, 6), (15, 10), (15, 12), (21, 3), (21, 5), (21, 9), (21, 6), (21, 10), (21, 12), (35, 3), (35, 5), (35, 9), (35, 6), (35, 10), (35, 12), (45, 3), (45, 5), (45, 9), (45, 6), (45, 10), (45, 12), (63, 3), (63, 5), (63, 9), (63, 6), (63, 10), (63, 12), (105, 3), (105, 5), (105, 9), (105, 6), (105, 10), (105, 12), (315, 3), (315, 5), (315, 9), (315, 6), (315, 10), (315, 12), (1, 7), (1, 11), (1, 13), (1, 14)]
private def keys3_c : List (ℕ × ℕ) := [(3, 7), (3, 11), (3, 13), (3, 14), (5, 7), (5, 11), (5, 13), (5, 14), (7, 7), (7, 11), (7, 13), (7, 14), (9, 7), (9, 11), (9, 13), (9, 14), (15, 7), (15, 11), (15, 13), (15, 14), (21, 7), (21, 11), (21, 13), (21, 14), (35, 7), (35, 11), (35, 13), (35, 14), (45, 7), (45, 11), (45, 13), (45, 14), (63, 7), (63, 11), (63, 13), (63, 14), (105, 7), (105, 11), (105, 13), (105, 14), (315, 7), (315, 11), (315, 13), (315, 14), (1, 15), (3, 15), (5, 15), (7, 15), (9, 15), (15, 15), (21, 15), (35, 15), (45, 15), (63, 15), (105, 15)]
private def keys3_rem : List (ℕ × ℕ) := keys3_a ++ keys3_b ++ keys3_c

private def nodupNatB : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !(x == y)) && nodupNatB xs

private lemma nodup_of_nodupNatB : ∀ xs : List ℕ, nodupNatB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNatB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 x hm rfl, nodup_of_nodupNatB xs h.2⟩

private lemma nodup_of_buckets (xs : List (ℕ × ℕ))
    (hb : ∀ z ∈ xs, z.2 < 16)
    (h : (List.range 16).all (fun m => nodupNatB ((xs.filter (fun z => z.2 == m)).map (·.1))) = true) :
    xs.Nodup := by
  have hall : ∀ m < 16, ((xs.filter (fun z => z.2 == m)).map (·.1)).Nodup := by
    intro m hm
    exact nodup_of_nodupNatB _ (List.all_eq_true.mp h m (List.mem_range.mpr hm))
  clear h
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hx := hb x (by simp)
    refine List.nodup_cons.mpr ⟨?_, ih (fun z hz => hb z (by simp [hz])) (fun m hm => ?_)⟩
    · intro hmem
      have hnd := hall x.2 hx
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hmem, beq_self_eq_true x.2⟩, rfl⟩)
    · have hnd := hall m hm
      simp only [List.filter_cons] at hnd
      split_ifs at hnd
      · exact (List.nodup_cons.mp hnd).2
      · exact hnd

private lemma keys3_rem_nodup : keys3_rem.Nodup := by
  apply nodup_of_buckets keys3_rem
  · have h : keys3_rem.all (fun x => decide (x.2 < 16)) = true := by decide
    intro z hz; exact of_decide_eq_true (List.all_eq_true.mp h z hz)
  · decide

private def basis4 (p4 p5 p6 p7 : ℕ) (m : ℕ) : ℕ :=
  (if m % 2 = 1 then p4 else 1) * (if (m / 2) % 2 = 1 then p5 else 1) *
    (if (m / 4) % 2 = 1 then p6 else 1) * (if (m / 8) % 2 = 1 then p7 else 1)

private def maskSum (xs : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  match xs with
  | [] => 0
  | z :: rest => (if z.2 == m then z.1 else 0) + maskSum rest m

private lemma eval4_sum_eq (p4 p5 p6 p7 : ℕ) (xs : List (ℕ × ℕ))
    (hb : ∀ z ∈ xs, z.2 < 16) :
    (xs.map (eval4 p4 p5 p6 p7)).sum =
      ((List.range 16).map (fun m => maskSum xs m * basis4 p4 p5 p6 p7 m)).sum := by
  induction xs with
  | nil => simp [maskSum]
  | cons z rest ih =>
    have hz : z.2 < 16 := hb z (by simp)
    have hrest := ih (fun w hw => hb w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, hrest]
    have hsplit : ∀ (ys : List ℕ), ys.Nodup →
        (ys.map (fun m => ((if z.2 == m then z.1 else 0) + maskSum rest m) * basis4 p4 p5 p6 p7 m)).sum =
        (if z.2 ∈ ys then z.1 * basis4 p4 p5 p6 p7 z.2 else 0) +
        (ys.map (fun m => maskSum rest m * basis4 p4 p5 p6 p7 m)).sum := by
      intro ys; induction ys with
      | nil => intro _; simp
      | cons a ys ihy =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul, ihy hnd.2]
        by_cases hza : z.2 = a
        · subst hza
          have hnm : z.2 ∉ ys := hnd.1
          simp only [beq_self_eq_true, ite_true, List.mem_cons, true_or, hnm, ite_false, zero_add]
          ring
        · have hne : (z.2 == a) = false := beq_false_of_ne hza
          by_cases hmem : z.2 ∈ ys
          · simp only [hne, hmem, ite_true, ite_false, Bool.false_eq_true, List.mem_cons, hza, or_true, zero_add, zero_mul]; ring
          · simp only [hne, hmem, ite_false, Bool.false_eq_true, List.mem_cons, hza, or_false, zero_add, zero_mul]
    have hL : ((List.range 16).map (fun m => maskSum (z :: rest) m * basis4 p4 p5 p6 p7 m)).sum =
        z.1 * basis4 p4 p5 p6 p7 z.2 + ((List.range 16).map (fun m => maskSum rest m * basis4 p4 p5 p6 p7 m)).sum := by
      have hh := hsplit (List.range 16) List.nodup_range
      simpa only [maskSum, List.mem_range.mpr hz, ite_true] using hh
    rw [hL]; dsimp only [eval4, basis4]; ring

private lemma maskSum_append (xs ys : List (ℕ × ℕ)) (m : ℕ) :
    maskSum (xs ++ ys) m = maskSum xs m + maskSum ys m := by
  induction xs with
  | nil => simp [maskSum]
  | cons z rest ih => simp only [List.cons_append, maskSum, ih]; ring

private lemma maskSums_keys3_rem :
    (List.range 16).map (maskSum keys3_rem) =
      [0, 623, 623, 624, 623, 624, 624, 624, 623, 624, 624, 624, 624, 624, 624, 309] := by
  have ha : (List.range 16).map (maskSum keys3_a) = [0, 623, 623, 9, 623, 9, 9, 0, 623, 9, 4, 0, 4, 0, 0, 0] := by decide
  have hb : (List.range 16).map (maskSum keys3_b) = [0, 0, 0, 615, 0, 615, 615, 1, 0, 615, 620, 1, 620, 1, 1, 0] := by decide
  have hc : (List.range 16).map (maskSum keys3_c) = [0, 0, 0, 0, 0, 0, 0, 623, 0, 0, 0, 623, 0, 623, 623, 309] := by decide
  have hget : ∀ (xs : List (ℕ × ℕ)) (vs : List ℕ), (List.range 16).map (maskSum xs) = vs →
      ∀ i (hi : i < 16) (hvi : i < vs.length), maskSum xs i = vs[i]'hvi := by
    intro xs vs heq i hi hvi
    have := congrArg (fun l => l[i]?) heq
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_eq_getElem hvi] at this
    exact Option.some.inj this
  have htot : ∀ i (hi : i < 16), maskSum keys3_rem i =
      ([0, 623, 623, 9, 623, 9, 9, 0, 623, 9, 4, 0, 4, 0, 0, 0] : List ℕ)[i]'(by omega) + ([0, 0, 0, 615, 0, 615, 615, 1, 0, 615, 620, 1, 620, 1, 1, 0] : List ℕ)[i]'(by omega) + ([0, 0, 0, 0, 0, 0, 0, 623, 0, 0, 0, 623, 0, 623, 623, 309] : List ℕ)[i]'(by omega) := by
    intro i hi
    rw [keys3_rem, maskSum_append, maskSum_append, hget keys3_a _ ha i hi (by simp; omega), hget keys3_b _ hb i hi (by simp; omega), hget keys3_c _ hc i hi (by simp; omega)]
  rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
  simp only [List.map_cons, List.map_nil,
    htot 0 (by decide), htot 1 (by decide), htot 2 (by decide), htot 3 (by decide),
    htot 4 (by decide), htot 5 (by decide), htot 6 (by decide), htot 7 (by decide),
    htot 8 (by decide), htot 9 (by decide), htot 10 (by decide), htot 11 (by decide),
    htot 12 (by decide), htot 13 (by decide), htot 14 (by decide), htot 15 (by decide),
    List.getElem_cons_zero, List.getElem_cons_succ]

private def chain315LinearB (a0 b0 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, m) :: rest =>
    let da := k * (if m % 2 = 1 then 373 else 1) * (if (m / 2) % 2 = 1 then 379 else 1) * (if (m / 4) % 2 = 1 then 383 else 1)
    if (m / 8) % 2 = 1 then
      let ca := 0; let cb := da
      decide (316 ≤ ca + cb * 385) &&
      decide (ca + cb * 385 + 635 ≤ a0 + b0 * 385) &&
      decide (ca + cb * 613 + 635 ≤ a0 + b0 * 613) &&
      chain315LinearB (a0 + ca) (b0 + cb) rest
    else
      let ca := da; let cb := 0
      decide (316 ≤ ca) &&
      decide (ca + 635 ≤ a0 + b0 * 385) &&
      decide (ca + 635 ≤ a0 + b0 * 613) &&
      chain315LinearB (a0 + ca) (b0 + cb) rest

private def chain315LinGenB (p4 p5 p6 lo hi a0 b0 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, m) :: rest =>
    let da := k * (if m % 2 = 1 then p4 else 1) * (if (m / 2) % 2 = 1 then p5 else 1) * (if (m / 4) % 2 = 1 then p6 else 1)
    if (m / 8) % 2 = 1 then
      decide (316 ≤ da * lo) &&
      decide (da * lo + 635 ≤ a0 + b0 * lo) &&
      decide (da * hi + 635 ≤ a0 + b0 * hi) &&
      chain315LinGenB p4 p5 p6 lo hi a0 (b0 + da) rest
    else
      decide (316 ≤ da) &&
      decide (da + 635 ≤ a0 + b0 * lo) &&
      decide (da + 635 ≤ a0 + b0 * hi) &&
      chain315LinGenB p4 p5 p6 lo hi (a0 + da) b0 rest

private lemma lin_endpoint_le {ca cb a0 b0 lo hi x : ℕ}
    (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h1 : ca + cb * lo + 635 ≤ a0 + b0 * lo)
    (h2 : ca + cb * hi + 635 ≤ a0 + b0 * hi) :
    ca + cb * x + 635 ≤ a0 + b0 * x := by
  by_cases hcb : cb ≤ b0
  · have hstep : (b0 - cb) * lo ≤ (b0 - cb) * x := Nat.mul_le_mul_left (b0 - cb) hlo
    have h1' : ca + 635 ≤ a0 + (b0 - cb) * lo := by
      have : cb * lo + (b0 - cb) * lo = b0 * lo := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have : cb * x + (b0 - cb) * x = b0 * x := by rw [← Nat.add_mul]; congr 1; omega
    omega
  · have hstep : (cb - b0) * x ≤ (cb - b0) * hi := Nat.mul_le_mul_left (cb - b0) hhi
    have h2' : ca + (cb - b0) * hi + 635 ≤ a0 := by
      have : b0 * hi + (cb - b0) * hi = cb * hi := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have : b0 * x + (cb - b0) * x = cb * x := by rw [← Nat.add_mul]; congr 1; omega
    omega

private lemma chain315_of_linGenB (p4 p5 p6 lo hi p7 : ℕ) (hlo : lo ≤ p7) (hhi : p7 ≤ hi) :
    ∀ (xs : List (ℕ × ℕ)) (a0 b0 : ℕ),
      chain315LinGenB p4 p5 p6 lo hi a0 b0 xs = true →
      chain315 (a0 + b0 * p7) (xs.map (eval4 p4 p5 p6 p7))
  | [], _, _, _ => trivial
  | (k, m) :: rest, a0, b0, h => by
    unfold chain315LinGenB at h
    set da := k * (if m % 2 = 1 then p4 else 1) * (if (m / 2) % 2 = 1 then p5 else 1) * (if (m / 4) % 2 = 1 then p6 else 1)
    by_cases h8 : (m / 8) % 2 = 1
    · simp only [h8, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have hd_eq : eval4 p4 p5 p6 p7 (k, m) = da * p7 := by dsimp [eval4, da]; simp [h8]
      simp only [List.map_cons, hd_eq]
      refine ⟨le_trans h.1.1.1 (Nat.mul_le_mul_left da hlo), ?_, Or.inl ?_, ?_⟩
      · have hle := lin_endpoint_le (ca := 0) (cb := da) hlo hhi
          (by simpa only [zero_add] using h.1.1.2) (by simpa only [zero_add] using h.1.2)
        omega
      · have hle := lin_endpoint_le (ca := 0) (cb := da) hlo hhi
          (by simpa only [zero_add] using h.1.1.2) (by simpa only [zero_add] using h.1.2)
        omega
      · have hrec := chain315_of_linGenB p4 p5 p6 lo hi p7 hlo hhi rest a0 (b0 + da) h.2
        rwa [show a0 + (b0 + da) * p7 = a0 + b0 * p7 + da * p7 by ring] at hrec
    · simp only [h8, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      have hd_eq : eval4 p4 p5 p6 p7 (k, m) = da := by dsimp [eval4, da]; simp [h8]
      simp only [List.map_cons, hd_eq]
      refine ⟨h.1.1.1, ?_, Or.inl ?_, ?_⟩
      · have hle := lin_endpoint_le (ca := da) (cb := 0) hlo hhi
          (by simpa only [zero_mul, add_zero] using h.1.1.2) (by simpa only [zero_mul, add_zero] using h.1.2)
        omega
      · have hle := lin_endpoint_le (ca := da) (cb := 0) hlo hhi
          (by simpa only [zero_mul, add_zero] using h.1.1.2) (by simpa only [zero_mul, add_zero] using h.1.2)
        omega
      · have hrec := chain315_of_linGenB p4 p5 p6 lo hi p7 hlo hhi rest (a0 + da) b0 h.2
        rwa [show a0 + da + b0 * p7 = a0 + b0 * p7 + da by ring] at hrec


private lemma chain315_append : ∀ (xs ys : List ℕ) (L : ℕ),
    chain315 L xs → chain315 (L + xs.sum) ys → chain315 L (xs ++ ys)
  | [], ys, L, _, h2 => by simpa using h2
  | x :: xs, ys, L, h1, h2 => by
    refine ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
    apply chain315_append xs ys (L + x) h1.2.2.2
    simpa only [List.sum_cons, add_assoc] using h2

private lemma lin_sum_keys (p4 p5 p6 p7 : ℕ) (xs : List (ℕ × ℕ)) (da db : ℕ)
    (h : xs.foldl (fun acc z =>
      let d := z.1 * (if z.2 % 2 = 1 then p4 else 1) * (if (z.2 / 2) % 2 = 1 then p5 else 1) * (if (z.2 / 4) % 2 = 1 then p6 else 1)
      if (z.2 / 8) % 2 = 1 then (acc.1, acc.2 + d) else (acc.1 + d, acc.2)) (0, 0) = (da, db)) :
    (xs.map (eval4 p4 p5 p6 p7)).sum = da + db * p7 := by
  have hgen : ∀ (ys : List (ℕ × ℕ)) (a b : ℕ),
      let r := ys.foldl (fun acc z =>
        let d := z.1 * (if z.2 % 2 = 1 then p4 else 1) * (if (z.2 / 2) % 2 = 1 then p5 else 1) * (if (z.2 / 4) % 2 = 1 then p6 else 1)
        if (z.2 / 8) % 2 = 1 then (acc.1, acc.2 + d) else (acc.1 + d, acc.2)) (a, b)
      a + b * p7 + (ys.map (eval4 p4 p5 p6 p7)).sum = r.1 + r.2 * p7 := by
    intro ys; induction ys with
    | nil => intro a b; simp
    | cons z zs ih =>
      intro a b
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases h8 : (z.2 / 8) % 2 = 1
      · simp only [h8, ite_true]
        set d := z.1 * (if z.2 % 2 = 1 then p4 else 1) * (if (z.2 / 2) % 2 = 1 then p5 else 1) * (if (z.2 / 4) % 2 = 1 then p6 else 1)
        have hh := ih a (b + d)
        have hev : eval4 p4 p5 p6 p7 z = d * p7 := by dsimp [eval4, d]; simp [h8]
        rw [hev]; linarith only [hh, show (b + d) * p7 = b * p7 + d * p7 by ring]
      · simp only [h8, ite_false]
        set d := z.1 * (if z.2 % 2 = 1 then p4 else 1) * (if (z.2 / 2) % 2 = 1 then p5 else 1) * (if (z.2 / 4) % 2 = 1 then p6 else 1)
        have hh := ih (a + d) b
        have hev : eval4 p4 p5 p6 p7 z = d := by dsimp [eval4, d]; simp [h8]
        rw [hev]; linarith only [hh]
  have hh := hgen xs 0 0
  simp only [h, zero_mul, add_zero, zero_add] at hh
  exact hh

private lemma exc_small_p7_close {p4 p5 p6 p7 e4 e5 e6 e7 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h4_lo : 349 ≤ p4) (h4_hi : p4 ≤ 373) (h5_hi : p5 ≤ 379) (h6_hi : p6 ≤ 383)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 + 2 ≤ p7) (h7_hi : p7 ≤ 661)
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7)
    (hS0 : Gap315G 0 0 (insert p7 (insert p6 (insert p5 (insert p4 D315)))) (624 + p4 + p5 + p6 + p7))
    (hch : chain315 (624 + p4 + p5 + p6 + p7) (keys3_rem.map (eval4 p4 p5 p6 p7)))
    (hΔ_mod : (σ 1 (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)) -
      2 * (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))) % 12 = 6)
    (hΔ_lt : (σ 1 (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)) -
      2 * (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))) * 100 <
      315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7))
    (hw : (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)).Weird) : False := by
  let S0 : Finset ℕ := insert p7 (insert p6 (insert p5 (insert p4 D315)))
  let rem : List ℕ := keys3_rem.map (eval4 p4 p5 p6 p7)
  have hk_ok : ∀ x ∈ keys3_rem, x.1 ∣ 315 ∧ x.2 < 16 := by
    have h : ∀ ys : List (ℕ × ℕ), ys.all (fun x => decide (315 % x.1 = 0 ∧ x.2 < 16)) = true → ∀ x ∈ ys, x.1 ∣ 315 ∧ x.2 < 16 := by
      intro ys; induction ys with
      | nil => intro _ _ hx; simp at hx
      | cons a ys ih => intro hy x hx; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hy; rcases List.mem_cons.mp hx with rfl|hxs; exact ⟨Nat.dvd_of_mod_eq_zero hy.1.1, hy.1.2⟩; exact ih hy.2 x hxs
    exact h keys3_rem (by decide)
  have hb_ok : ∀ x ∈ keys3_base, x.1 ∣ 315 ∧ x.2 < 16 := by decide
  have hnd : rem.Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy =>
      eval4_inj hp4 hp5 hp6 hp7 (by omega) h45 h56 (by omega) (hk_ok x hx) (hk_ok y hy) hxy)
      keys3_rem_nodup
  have hS0_keys : ∀ d ∈ S0, ∃ y ∈ keys3_base, eval4 p4 p5 p6 p7 y = d := by
    intro d hd; simp only [S0, Finset.mem_insert] at hd
    rcases hd with rfl | rfl | rfl | rfl | hdD
    · exact ⟨(1, 8), by decide, by simp [eval4]⟩
    · exact ⟨(1, 4), by decide, by simp [eval4]⟩
    · exact ⟨(1, 2), by decide, by simp [eval4]⟩
    · exact ⟨(1, 1), by decide, by simp [eval4]⟩
    · exact ⟨(d, 0), by
        have : d ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] : List ℕ) := (by decide : ∀ z ∈ D315, z ∈ ([1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315] : List ℕ)) d hdD
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide, by simp [eval4]⟩
  have hnot_S0 : ∀ d ∈ rem, d ∉ S0 := by
    intro d hd hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨y, hy, hyx⟩ := hS0_keys _ hmem
    have hxy := eval4_inj hp4 hp5 hp6 hp7 (by omega) h45 h56 (by omega) (hk_ok x hx) (hb_ok y hy) hyx.symm
    have hdisj : ∀ ys : List (ℕ × ℕ), ys.all (fun a => decide (a ∉ keys3_base)) = true → ∀ a ∈ ys, a ∉ keys3_base := by
      intro ys; induction ys with
      | nil => intro _ _ hm; simp at hm
      | cons a ys ih => intro hall b hb; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall; rcases List.mem_cons.mp hb with rfl|hbs; exact hall.1; exact ih hall.2 b hbs
    exact hdisj keys3_rem (by decide) x hx (hxy ▸ hy)
  have hG := gap315_foldl rem S0 (624 + p4 + p5 + p6 + p7) hS0 hnd hnot_S0 hch
  let S1 : Finset ℕ := rem.foldl (fun acc d => insert d acc) S0
  let M1 := 315 * p4 * p5 * p6 * p7
  have hsum_eq : S1.sum id = 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) - M1 := by
    have hrem_sum : rem.sum =
        623 * p4 + 623 * p5 + 624 * (p4 * p5) + 623 * p6 + 624 * (p4 * p6) + 624 * (p5 * p6) +
        624 * (p4 * p5 * p6) + 623 * p7 + 624 * (p4 * p7) + 624 * (p5 * p7) +
        624 * (p4 * p5 * p7) + 624 * (p6 * p7) + 624 * (p4 * p6 * p7) + 624 * (p5 * p6 * p7) +
        309 * (p4 * p5 * p6 * p7) := by
      rw [show rem.sum = (keys3_rem.map (eval4 p4 p5 p6 p7)).sum from rfl,
          eval4_sum_eq p4 p5 p6 p7 keys3_rem (fun z hz => (hk_ok z hz).2)]
      have hm := maskSums_keys3_rem
      have hm_at : ∀ i (hi : i < 16), maskSum keys3_rem i =
          ([0, 623, 623, 624, 623, 624, 624, 624, 623, 624, 624, 624, 624, 624, 624, 309] : List ℕ)[i]'(by omega) := by
        intro i hi
        have := congrArg (fun l => l[i]?) hm
        simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_eq_getElem (by omega : i < ([0, 623, 623, 624, 623, 624, 624, 624, 623, 624, 624, 624, 624, 624, 624, 309] : List ℕ).length)] at this
        exact Option.some.inj this
      rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hm_at 0 (by decide), hm_at 1 (by decide), hm_at 2 (by decide), hm_at 3 (by decide),
        hm_at 4 (by decide), hm_at 5 (by decide), hm_at 6 (by decide), hm_at 7 (by decide),
        hm_at 8 (by decide), hm_at 9 (by decide), hm_at 10 (by decide), hm_at 11 (by decide),
        hm_at 12 (by decide), hm_at 13 (by decide), hm_at 14 (by decide), hm_at 15 (by decide),
        List.getElem_cons_zero, List.getElem_cons_succ, basis4,
        Nat.reduceMod, Nat.reduceDiv, ite_true, ite_false, show (0 : ℕ) ≠ 1 by decide, mul_one, one_mul]
      ring
    rw [hG.1, hrem_sum]
    dsimp [M1]
    have hle : 315 * p4 * p5 * p6 * p7 ≤ 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ p4) (Nat.le_succ p5)) (Nat.le_succ p6)) (Nat.le_succ p7)
      calc 315 * p4 * p5 * p6 * p7 = 315 * (p4 * p5 * p6 * p7) := by ring
        _ ≤ 624 * (p4 * p5 * p6 * p7) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 624 * ((p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1)) := Nat.mul_le_mul_left 624 hm
        _ = 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) := by ring
    zify [hle]; ring
  have hval_mem : ∀ x : ℕ × ℕ, x.1 ∣ 315 → x.2 < 16 → x ≠ (315, 15) →
      eval4 p4 p5 p6 p7 x < M1 ∧ eval4 p4 p5 p6 p7 x ∣ M1 := by
    intro ⟨k, m⟩ hk hm hne
    have hkle : k ≤ 315 := Nat.le_of_dvd (by decide) hk
    dsimp [eval4, M1]
    refine ⟨?_, Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hk
      (by split_ifs <;> [exact dvd_rfl; exact one_dvd _]))
      (by split_ifs <;> [exact dvd_rfl; exact one_dvd _]))
      (by split_ifs <;> [exact dvd_rfl; exact one_dvd _]))
      (by split_ifs <;> [exact dvd_rfl; exact one_dvd _])⟩
    have hm_le : (if m % 2 = 1 then p4 else 1) * (if (m / 2) % 2 = 1 then p5 else 1) *
        (if (m / 4) % 2 = 1 then p6 else 1) * (if (m / 8) % 2 = 1 then p7 else 1) ≤ p4 * p5 * p6 * p7 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by split_ifs <;> omega) (by split_ifs <;> omega))
        (by split_ifs <;> omega)) (by split_ifs <;> omega)
    by_cases hm15 : m = 15
    · subst hm15
      have hklt : k < 315 := by by_contra hge; exact hne (by ext <;> omega)
      simp only [show 15 % 2 = 1 by decide, show (15 / 2) % 2 = 1 by decide,
        show (15 / 4) % 2 = 1 by decide, show (15 / 8) % 2 = 1 by decide, ite_true]
      have hpos : 0 < p4 * p5 * p6 * p7 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp4.pos hp5.pos) hp6.pos) hp7.pos
      linarith only [Nat.mul_lt_mul_of_pos_right hklt hpos]
    · have hlt_m : (if m % 2 = 1 then p4 else 1) * (if (m / 2) % 2 = 1 then p5 else 1) *
          (if (m / 4) % 2 = 1 then p6 else 1) * (if (m / 8) % 2 = 1 then p7 else 1) < p4 * p5 * p6 * p7 := by
        have hbits : m % 2 = 0 ∨ (m / 2) % 2 = 0 ∨ (m / 4) % 2 = 0 ∨ (m / 8) % 2 = 0 := by omega
        rcases hbits with h0|h1|h2|h3
        · simp only [h0, show ¬ (0 = 1) by decide, ite_false, one_mul]
          calc _ ≤ p5 * p6 * p7 := Nat.mul_le_mul (Nat.mul_le_mul (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega)
            _ < p4 * (p5 * p6 * p7) := lt_mul_of_one_lt_left (Nat.mul_pos (Nat.mul_pos hp5.pos hp6.pos) hp7.pos) (by omega)
            _ = _ := by ring
        · simp only [h1, show ¬ (0 = 1) by decide, ite_false, mul_one]
          calc _ ≤ p4 * p6 * p7 := Nat.mul_le_mul (Nat.mul_le_mul (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega)
            _ < p5 * (p4 * p6 * p7) := lt_mul_of_one_lt_left (Nat.mul_pos (Nat.mul_pos hp4.pos hp6.pos) hp7.pos) (by omega)
            _ = _ := by ring
        · simp only [h2, show ¬ (0 = 1) by decide, ite_false, mul_one]
          calc _ ≤ p4 * p5 * p7 := Nat.mul_le_mul (Nat.mul_le_mul (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega)
            _ < p6 * (p4 * p5 * p7) := lt_mul_of_one_lt_left (Nat.mul_pos (Nat.mul_pos hp4.pos hp5.pos) hp7.pos) (by omega)
            _ = _ := by ring
        · simp only [h3, show ¬ (0 = 1) by decide, ite_false, mul_one]
          calc _ ≤ p4 * p5 * p6 := Nat.mul_le_mul (Nat.mul_le_mul (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega)
            _ < p7 * (p4 * p5 * p6) := lt_mul_of_one_lt_left (Nat.mul_pos (Nat.mul_pos hp4.pos hp5.pos) hp6.pos) (by omega)
            _ = _ := by ring
      have h1 : k * ((if m % 2 = 1 then p4 else 1) * (if (m / 2) % 2 = 1 then p5 else 1) *
          (if (m / 4) % 2 = 1 then p6 else 1) * (if (m / 8) % 2 = 1 then p7 else 1)) ≤
          315 * ((if m % 2 = 1 then p4 else 1) * (if (m / 2) % 2 = 1 then p5 else 1) *
          (if (m / 4) % 2 = 1 then p6 else 1) * (if (m / 8) % 2 = 1 then p7 else 1)) := Nat.mul_le_mul_right _ hkle
      have h2 := Nat.mul_lt_mul_of_pos_left hlt_m (by decide : 0 < 315)
      linarith only [h1, h2]
  have hne_15 : ∀ z ∈ keys3_rem, z ≠ (315, 15) := by
    have h : ∀ ys : List (ℕ × ℕ), ys.all (fun z => decide (z ≠ (315, 15))) = true → ∀ z ∈ ys, z ≠ (315, 15) := by
      intro ys; induction ys with
      | nil => intro _ _ hm; simp at hm
      | cons b bs ih => intro hall z hz; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall; rcases List.mem_cons.mp hz with rfl|hb; exact hall.1; exact ih hall.2 z hb
    exact h keys3_rem (by decide)
  have hS1_mem : ∀ x ∈ S1, x < M1 ∧ x ∣ M1 := by
    refine foldl_insert_mem rem S0 _ ?_ ?_
    · intro x hx; obtain ⟨y, hy, rfl⟩ := hS0_keys x hx
      exact hval_mem y (hb_ok y hy).1 (hb_ok y hy).2 ((by decide : ∀ a ∈ keys3_base, a ≠ (315, 15)) y hy)
    · intro d hd; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      exact hval_mem x (hk_ok x hx).1 (hk_ok x hx).2 (hne_15 x hx)
  have hS1_98 : 98 * M1 ≤ 100 * S1.sum id := by
    rw [hsum_eq]
    have h1 : 624 * (p4 * p5 * p6 * p7) ≤ 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ p4) (Nat.le_succ p5)) (Nat.le_succ p6)) (Nat.le_succ p7)
      calc 624 * (p4 * p5 * p6 * p7) ≤ 624 * ((p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1)) := Nat.mul_le_mul_left 624 hm
        _ = 624 * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1) := by ring
    dsimp only [M1]
    have hm1 : 315 * p4 * p5 * p6 * p7 = 315 * (p4 * p5 * p6 * p7) := by ring
    omega
  have hM1_big : 10 ^ 10 ≤ M1 := by
    calc 10 ^ 10 ≤ 315 * 349 * 350 * 351 * 353 := by norm_num
      _ ≤ M1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h4_lo) (by omega)) (by omega)) (by omega)
  have hbase : 315 * p4 * p5 * p6 * p7 ∣ M1 := dvd_rfl
  obtain ⟨U1, hU1_gap, hU1_mem, hU1_ge⟩ := gap315g_boost_pow
    (g1 := 0) (g2 := 0) (q := p4) (a := p5) (b := p6) (c := p7)
    (by decide) (by decide) hp4 hp5 hp6 hp7
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp7.pos
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (e4 - 1) M1 (S1.sum id) S1 (by rwa [← hG.1] at hG) hS1_mem hS1_98 hM1_big (dvd_trans ⟨1, by ring⟩ hbase)
  let M2 := p4 ^ (e4 - 1) * M1
  have hM2_big : 10 ^ 10 ≤ M2 := le_trans hM1_big (Nat.le_mul_of_pos_left M1 (pow_pos hp4.pos _))
  obtain ⟨U2, hU2_gap, hU2_mem, hU2_ge⟩ := gap315g_boost_pow
    (g1 := 0) (g2 := 0) (q := p5) (a := p4) (b := p6) (c := p7)
    (by decide) (by decide) hp5 hp4 hp6 hp7
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp7.pos
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (e5 - 1) M2 (U1.sum id) U1 hU1_gap (fun x hx => (hU1_mem x hx).2) hU1_ge hM2_big
    (dvd_trans (dvd_trans ⟨1, by ring⟩ hbase) (dvd_mul_left M1 _))
  let M3 := p5 ^ (e5 - 1) * M2
  have hM3_big : 10 ^ 10 ≤ M3 := le_trans hM2_big (Nat.le_mul_of_pos_left M2 (pow_pos hp5.pos _))
  obtain ⟨U3, hU3_gap, hU3_mem, hU3_ge⟩ := gap315g_boost_pow
    (g1 := 0) (g2 := 0) (q := p6) (a := p4) (b := p5) (c := p7)
    (by decide) (by decide) hp6 hp4 hp5 hp7
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hp7.pos
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (e6 - 1) M3 (U2.sum id) U2 hU2_gap (fun x hx => (hU2_mem x hx).2) hU2_ge hM3_big
    (dvd_trans (dvd_trans ⟨1, by ring⟩ hbase) (dvd_trans (dvd_mul_left M1 _) (dvd_mul_left M2 _)))
  let M4 := p6 ^ (e6 - 1) * M3
  have hM4_big : 10 ^ 10 ≤ M4 := le_trans hM3_big (Nat.le_mul_of_pos_left M3 (pow_pos hp6.pos _))
  obtain ⟨U4, hU4_gap, hU4_mem, hU4_ge⟩ := gap315g_boost_pow
    (g1 := 0) (g2 := 0) (q := p7) (a := p4) (b := p5) (c := p6)
    (by decide) (by decide) hp7 hp4 hp5 hp6
    (by omega) h7_hi (by omega) (by omega) (by omega) (by omega) (by omega) hp6.pos
    (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (e7 - 1) M4 (U3.sum id) U3 hU3_gap (fun x hx => (hU3_mem x hx).2) hU3_ge hM4_big
    (dvd_trans (dvd_trans ⟨1, by ring⟩ hbase) (dvd_trans (dvd_mul_left M1 _) (dvd_trans (dvd_mul_left M2 _) (dvd_mul_left M3 _))))
  have hM_eq : p7 ^ (e7 - 1) * M4 = 315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
    dsimp [M4, M3, M2, M1]
    have a4 : p4 ^ e4 = p4 ^ (e4 - 1) * p4 := by rw [← pow_succ, Nat.sub_add_cancel he4]
    have a5 : p5 ^ e5 = p5 ^ (e5 - 1) * p5 := by rw [← pow_succ, Nat.sub_add_cancel he5]
    have a6 : p6 ^ e6 = p6 ^ (e6 - 1) * p6 := by rw [← pow_succ, Nat.sub_add_cancel he6]
    have a7 : p7 ^ e7 = p7 ^ (e7 - 1) * p7 := by rw [← pow_succ, Nat.sub_add_cancel he7]
    rw [a4, a5, a6, a7]; ring
  exact finish_from_gap hU4_gap (by simpa only [hM_eq] using hU4_mem)
    (by simpa only [hM_eq] using hU4_ge) hΔ_lt
    (hM_eq ▸ le_trans hM4_big (Nat.le_mul_of_pos_left M4 (pow_pos hp7.pos _)))
    (by decide) (by decide) (by decide) (by decide) hΔ_mod rfl hw

private lemma base_373_379_383_gap : ∀ t ≤ 1759,
    ¬ Bad315 t → ¬ Bad315 (1759 - t) → t ≠ 690 → t ≠ 1069 →
    Repr (insert 383 (insert 379 (insert 373 D315))) t := by
  have hS2 := gap315_D315_p4_p5 (p4 := 373) (p5 := 379) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot : (383 : ℕ) ∉ insert 379 (insert 373 D315) := by decide
  intro t ht htb htr h1 h2
  by_cases hno : t ≤ 1376 ∧ ¬ Bad315 (1376 - t) ∧ ¬ extraP5 373 6 t ∧ ¬ extraP5 373 6 (1376 - t)
  · exact repr_insert_no (hS2 t hno.1 htb hno.2.1 hno.2.2.1 hno.2.2.2)
  · have hge : 383 ≤ t := by
      by_contra hlt; push Not at hlt
      have hb1 : ¬ Bad315 (1376 - t) := not_bad315_of_gt (by omega)
      have hb2 : ¬ extraP5 373 6 t := fun hx => by have := extraP5_bounds hx; omega
      have hb3 : ¬ extraP5 373 6 (1376 - t) := fun hx => by have := extraP5_bounds hx; omega
      exact hno ⟨by omega, hb1, hb2, hb3⟩
    have hnb : ¬ Bad315 (t - 383) ∧ ¬ Bad315 (1376 - (t - 383)) ∧
        ¬ extraP5 373 6 (t - 383) ∧ ¬ extraP5 373 6 (1376 - (t - 383)) := by
      have hnr : ¬ Bad315 (1376 - (t - 383)) := by rwa [show 1376 - (t - 383) = 1759 - t by omega]
      by_cases htL : t ≤ 1376
      · have hbad : Bad315 (1376 - t) ∨ extraP5 373 6 t ∨ extraP5 373 6 (1376 - t) := by
          by_cases x : Bad315 (1376 - t); · exact Or.inl x
          by_cases y : extraP5 373 6 t; · exact Or.inr (Or.inl y)
          exact Or.inr (Or.inr (by by_contra z; exact hno ⟨htL, x, y, z⟩))
        have hnrx : ¬ extraP5 373 6 (1376 - (t - 383)) := by
          rw [show 1376 - (t - 383) = 1759 - t by omega]; intro hx; have := extraP5_bounds hx
          rcases hbad with hb|hb|hb
          · unfold Bad315 at hb; unfold extraP5 at hx; omega
          · have := extraP5_bounds hb; omega
          · have := extraP5_bounds hb; omega
        refine ⟨?_, hnr, ?_, hnrx⟩
        · rcases hbad with hb|hb|hb
          · unfold Bad315 at hb; rcases hb with h|h|h|h|h|h|h|h <;> (unfold Bad315; omega)
          · unfold extraP5 at hb; unfold Bad315; omega
          · have := extraP5_bounds hb; unfold Bad315; omega
        · intro hx; have := extraP5_bounds hx
          rcases hbad with hb|hb|hb
          · unfold Bad315 at hb; rcases hb with h|h|h|h|h|h|h|h <;> omega
          · have := extraP5_bounds hb; omega
          · have := extraP5_bounds hb; omega
      · refine ⟨by unfold Bad315; omega, hnr,
          fun hx => by have := extraP5_bounds hx; omega,
          fun hx => by rw [show 1376 - (t - 383) = 1759 - t by omega] at hx; have := extraP5_bounds hx; omega⟩
    have hrep := repr_insert_yes hnot (hS2 (t - 383) (by omega) hnb.1 hnb.2.1 hnb.2.2.1 hnb.2.2.2)
    rwa [show t - 383 + 383 = t by omega] at hrep

private lemma s0_373_379_383_p7 {p7 : ℕ} (hlo : 385 ≤ p7) (hhi : p7 ≤ 613) :
    Gap315G 0 0 (insert p7 (insert 383 (insert 379 (insert 373 D315)))) (624 + 373 + 379 + 383 + p7) := by
  have hnot : p7 ∉ insert 383 (insert 379 (insert 373 D315)) := by
    simp only [Finset.mem_insert, not_or]; exact ⟨by omega, by omega, by omega, not_in_D315_of_gt (by omega)⟩
  refine ⟨by rw [Finset.sum_insert hnot, id_eq, show (insert 383 (insert 379 (insert 373 D315))).sum id = 1759 by decide]; omega, ?_⟩
  intro t ht htb htr; rw [not_badG0_iff] at htb htr
  by_cases hno : t ≤ 1759 ∧ ¬ Bad315 (1759 - t) ∧ t ≠ 690 ∧ t ≠ 1069
  · exact repr_insert_no (base_373_379_383_gap t hno.1 htb hno.2.1 hno.2.2.1 hno.2.2.2)
  · have hge : p7 ≤ t := by
      by_contra hlt; push Not at hlt
      exact hno ⟨by omega, not_bad315_of_gt (by omega), by omega, by omega⟩
    have hnb : ¬ Bad315 (t - p7) ∧ ¬ Bad315 (1759 - (t - p7)) ∧ t - p7 ≠ 690 ∧ t - p7 ≠ 1069 := by
      have hnr : ¬ Bad315 (1759 - (t - p7)) := by rwa [show 1759 - (t - p7) = 624 + 373 + 379 + 383 + p7 - t by omega]
      by_cases htL : t ≤ 1759
      · have hbad : Bad315 (1759 - t) ∨ t = 690 ∨ t = 1069 := by
          by_cases x : Bad315 (1759 - t); · exact Or.inl x
          by_cases y : t = 690; · exact Or.inr (Or.inl y)
          exact Or.inr (Or.inr (by by_contra z; exact hno ⟨htL, x, y, z⟩))
        rcases hbad with hb | rfl | rfl
        · unfold Bad315 at hb; rcases hb with h|h|h|h|h|h|h|h <;> exact ⟨by unfold Bad315; omega, hnr, by omega, by omega⟩
        · exact ⟨by unfold Bad315; omega, hnr, by omega, by omega⟩
        · exact ⟨by unfold Bad315; omega, hnr, by omega, by omega⟩
      · exact ⟨by unfold Bad315; omega, hnr, by omega, by omega⟩
    have hrep := repr_insert_yes hnot (base_373_379_383_gap (t - p7) (by omega) hnb.1 hnb.2.1 hnb.2.2.1 hnb.2.2.2)
    rwa [show t - p7 + p7 = t by omega] at hrep

private lemma base_349_353_359_gap : ∀ t ≤ 1685,
    ¬ Bad315 t → ¬ Bad315 (1685 - t) → t ≠ 666 → t ≠ 1019 →
    Repr (insert 359 (insert 353 (insert 349 D315))) t := by
  have hS2 := gap315_D315_p4_p5 (p4 := 349) (p5 := 353) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot : (359 : ℕ) ∉ insert 353 (insert 349 D315) := by decide
  intro t ht htb htr h1 h2
  by_cases hno : t ≤ 1326 ∧ ¬ Bad315 (1326 - t) ∧ ¬ extraP5 349 4 t ∧ ¬ extraP5 349 4 (1326 - t)
  · exact repr_insert_no (hS2 t hno.1 htb hno.2.1 hno.2.2.1 hno.2.2.2)
  · have hge : 359 ≤ t := by
      by_contra hlt; push Not at hlt
      have hb1 : ¬ Bad315 (1326 - t) := not_bad315_of_gt (by omega)
      have hb2 : ¬ extraP5 349 4 t := fun hx => by have := extraP5_bounds hx; omega
      have hb3 : ¬ extraP5 349 4 (1326 - t) := fun hx => by have := extraP5_bounds hx; omega
      exact hno ⟨by omega, hb1, hb2, hb3⟩
    have hnb : ¬ Bad315 (t - 359) ∧ ¬ Bad315 (1326 - (t - 359)) ∧
        ¬ extraP5 349 4 (t - 359) ∧ ¬ extraP5 349 4 (1326 - (t - 359)) := by
      have hnr : ¬ Bad315 (1326 - (t - 359)) := by rwa [show 1326 - (t - 359) = 1685 - t by omega]
      by_cases htL : t ≤ 1326
      · have hbad : Bad315 (1326 - t) ∨ extraP5 349 4 t ∨ extraP5 349 4 (1326 - t) := by
          by_cases x : Bad315 (1326 - t); · exact Or.inl x
          by_cases y : extraP5 349 4 t; · exact Or.inr (Or.inl y)
          exact Or.inr (Or.inr (by by_contra z; exact hno ⟨htL, x, y, z⟩))
        have hnrx : ¬ extraP5 349 4 (1326 - (t - 359)) := by
          rw [show 1326 - (t - 359) = 1685 - t by omega]; intro hx; have := extraP5_bounds hx
          rcases hbad with hb|hb|hb
          · unfold Bad315 at hb; unfold extraP5 at hx; omega
          · have := extraP5_bounds hb; omega
          · have := extraP5_bounds hb; omega
        refine ⟨?_, hnr, ?_, hnrx⟩
        · rcases hbad with hb|hb|hb
          · unfold Bad315 at hb; rcases hb with h|h|h|h|h|h|h|h <;> (unfold Bad315; omega)
          · unfold extraP5 at hb; unfold Bad315; omega
          · have := extraP5_bounds hb; unfold Bad315; omega
        · intro hx; have := extraP5_bounds hx
          rcases hbad with hb|hb|hb
          · unfold Bad315 at hb; rcases hb with h|h|h|h|h|h|h|h <;> omega
          · have := extraP5_bounds hb; omega
          · have := extraP5_bounds hb; omega
      · refine ⟨by unfold Bad315; omega, hnr,
          fun hx => by have := extraP5_bounds hx; omega,
          fun hx => by rw [show 1326 - (t - 359) = 1685 - t by omega] at hx; have := extraP5_bounds hx; omega⟩
    have hrep := repr_insert_yes hnot (hS2 (t - 359) (by omega) hnb.1 hnb.2.1 hnb.2.2.1 hnb.2.2.2)
    rwa [show t - 359 + 359 = t by omega] at hrep

private lemma s0_349_353_359_p7 {p7 : ℕ} (hlo : 361 ≤ p7) (hhi : p7 ≤ 661) :
    Gap315G 0 0 (insert p7 (insert 359 (insert 353 (insert 349 D315)))) (624 + 349 + 353 + 359 + p7) := by
  have hnot : p7 ∉ insert 359 (insert 353 (insert 349 D315)) := by
    simp only [Finset.mem_insert, not_or]; exact ⟨by omega, by omega, by omega, not_in_D315_of_gt (by omega)⟩
  refine ⟨by rw [Finset.sum_insert hnot, id_eq, show (insert 359 (insert 353 (insert 349 D315))).sum id = 1685 by decide]; omega, ?_⟩
  intro t ht htb htr; rw [not_badG0_iff] at htb htr
  by_cases hno : t ≤ 1685 ∧ ¬ Bad315 (1685 - t) ∧ t ≠ 666 ∧ t ≠ 1019
  · exact repr_insert_no (base_349_353_359_gap t hno.1 htb hno.2.1 hno.2.2.1 hno.2.2.2)
  · have hge : p7 ≤ t := by
      by_contra hlt; push Not at hlt
      exact hno ⟨by omega, not_bad315_of_gt (by omega), by omega, by omega⟩
    have hnb : ¬ Bad315 (t - p7) ∧ ¬ Bad315 (1685 - (t - p7)) ∧ t - p7 ≠ 666 ∧ t - p7 ≠ 1019 := by
      have hnr : ¬ Bad315 (1685 - (t - p7)) := by rwa [show 1685 - (t - p7) = 624 + 349 + 353 + 359 + p7 - t by omega]
      by_cases htL : t ≤ 1685
      · have hbad : Bad315 (1685 - t) ∨ t = 666 ∨ t = 1019 := by
          by_cases x : Bad315 (1685 - t); · exact Or.inl x
          by_cases y : t = 666; · exact Or.inr (Or.inl y)
          exact Or.inr (Or.inr (by by_contra z; exact hno ⟨htL, x, y, z⟩))
        rcases hbad with hb | rfl | rfl
        · unfold Bad315 at hb; rcases hb with h|h|h|h|h|h|h|h <;> exact ⟨by unfold Bad315; omega, hnr, by omega, by omega⟩
        · exact ⟨by unfold Bad315; omega, hnr, by omega, by omega⟩
        · exact ⟨by unfold Bad315; omega, hnr, by omega, by omega⟩
      · exact ⟨by unfold Bad315; omega, hnr, by omega, by omega⟩
    have hrep := repr_insert_yes hnot (base_349_353_359_gap (t - p7) (by omega) hnb.1 hnb.2.1 hnb.2.2.1 hnb.2.2.2)
    rwa [show t - p7 + p7 = t by omega] at hrep

private lemma delta_ne_666_349_353_359 {p7 e4 e5 e6 e7 : ℕ}
    (hp7 : p7.Prime) (hlo : 673 ≤ p7) (hhi : p7 ≤ 929)
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7)
    (hAb : (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)).Abundant) :
    σ 1 (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)) -
      2 * (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)) ≠ 666 := by
  have hp4 : Nat.Prime 349 := by norm_num
  have hp5 : Nat.Prime 353 := by norm_num
  have hp6 : Nat.Prime 359 := by norm_num
  set Q := 349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7
  have hQ_def : Q = 349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7 := rfl
  have ⟨h2n, _, _, hsig⟩ := sigma_Q_bounds hp4 hp5 hp6 hp7 (by decide) (by decide) (by omega)
    (by decide) he4 he5 he6 he7 hAb
  have hsig_Q : σ 1 Q = σ 1 (349 ^ e4) * σ 1 (353 ^ e5) * σ 1 (359 ^ e6) * σ 1 (p7 ^ e7) := by
    have c12 := coprime_pow_of_lt (a := e4) (b := e5) hp4 hp5 (by decide)
    have c13 := coprime_pow_of_lt (a := e4) (b := e6) hp4 hp6 (by decide)
    have c14 := coprime_pow_of_lt (a := e4) (b := e7) hp4 hp7 (by omega)
    have c23 := coprime_pow_of_lt (a := e5) (b := e6) hp5 hp6 (by decide)
    have c24 := coprime_pow_of_lt (a := e5) (b := e7) hp5 hp7 (by omega)
    have c34 := coprime_pow_of_lt (a := e6) (b := e7) hp6 hp7 (by omega)
    rw [hQ_def, sigma_coprime_mul ((c14.mul_left c24).mul_left c34),
      sigma_coprime_mul (c13.mul_left c23), sigma_coprime_mul c12]
  have hge_pow : ∀ (p e e0 : ℕ), p.Prime → e0 ≤ e →
      (∑ j ∈ Finset.range (e0 + 1), p ^ j) * p ^ (e - e0) ≤ σ 1 (p ^ e) := by
    intro p e e0 hp he0
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    calc (∑ j ∈ Finset.range (e0 + 1), p ^ j) * p ^ (e - e0)
        = ∑ j ∈ Finset.range (e0 + 1), p ^ (j + (e - e0)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => (pow_add p j (e - e0)).symm
      _ ≤ ∑ j ∈ Finset.range (e + 1), p ^ j := by
            have hsub : (Finset.range (e0 + 1)).image (· + (e - e0)) ⊆ Finset.range (e + 1) := by
              intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
              rw [Finset.mem_range] at hj ⊢; omega
            rw [← Finset.sum_image (fun x _ y _ hxy => by omega)]
            exact Finset.sum_le_sum_of_subset hsub
  have hQ_ge : 349 * 353 * 359 * p7 ≤ Q :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_self_pow₀ (by decide) (Nat.ne_of_gt he4))
      (le_self_pow₀ (by decide) (Nat.ne_of_gt he5))) (le_self_pow₀ (by decide) (Nat.ne_of_gt he6)))
      (le_self_pow₀ hp7.one_le (Nat.ne_of_gt he7))
  have h1_lb : ∀ (p e : ℕ), p.Prime → 1 ≤ e → (p + 1) * p ^ e ≤ σ 1 (p ^ e) * p := by
    intro p e hp he
    have := hge_pow p e 1 hp he
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at this
    calc (p + 1) * p ^ e = (1 + p) * p ^ (e - 1) * p := by
            have : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ]; congr 1; omega
            rw [this]; ring
      _ ≤ σ 1 (p ^ e) * p := Nat.mul_le_mul_right p this
  have h2_lb : ∀ (p e : ℕ), p.Prime → 2 ≤ e → (1 + p + p ^ 2) * p ^ e ≤ σ 1 (p ^ e) * p ^ 2 := by
    intro p e hp he
    have := hge_pow p e 2 hp he
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at this
    calc (1 + p + p ^ 2) * p ^ e = (1 + p + p ^ 2) * p ^ (e - 2) * p ^ 2 := by
            have : p ^ e = p ^ (e - 2) * p ^ 2 := by rw [← pow_add]; congr 1; omega
            rw [this]; ring
      _ ≤ σ 1 (p ^ e) * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) this
  have h1_ub : ∀ (p : ℕ), p.Prime → σ 1 (p ^ 1) = p + 1 := fun p hp => by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simp [Finset.sum_range_succ, add_comm] at this ⊢; exact this
  -- Clean exact ratio check for p7 ≤ 907, p7 = 911, p7 = 919, p7 = 929!
  have kill_direct : ∀ (c4 c5 c6 c7 d4 d5 d6 d7 : ℕ),
      c4 * 349 ^ e4 ≤ σ 1 (349 ^ e4) * d4 →
      c5 * 353 ^ e5 ≤ σ 1 (353 ^ e5) * d5 →
      c6 * 359 ^ e6 ≤ σ 1 (359 ^ e6) * d6 →
      c7 * p7 ^ e7 ≤ σ 1 (p7 ^ e7) * d7 →
      (630 * (d4 * d5 * d6 * d7) + 1000 ≤ 624 * (c4 * c5 * c6 * c7)) →
      666 * (d4 * d5 * d6 * d7) < 1000 * Q →
      σ 1 (315 * Q) - 2 * (315 * Q) ≠ 666 := by
    intro c4 c5 c6 c7 d4 d5 d6 d7 h4 h5 h6 h7 hcmp hqbig heq
    have hmul : (c4 * c5 * c6 * c7) * Q ≤ σ 1 Q * (d4 * d5 * d6 * d7) := by
      rw [hsig_Q, hQ_def]
      calc (c4 * c5 * c6 * c7) * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)
          = (c4 * 349 ^ e4) * (c5 * 353 ^ e5) * (c6 * 359 ^ e6) * (c7 * p7 ^ e7) := by ring
        _ ≤ (σ 1 (349 ^ e4) * d4) * (σ 1 (353 ^ e5) * d5) * (σ 1 (359 ^ e6) * d6) * (σ 1 (p7 ^ e7) * d7) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h5) h6) h7
        _ = (σ 1 (349 ^ e4) * σ 1 (353 ^ e5) * σ 1 (359 ^ e6) * σ 1 (p7 ^ e7)) * (d4 * d5 * d6 * d7) := by ring
    rw [hsig, show 2 * (315 * Q) = 630 * Q by ring] at heq
    have h2n' : 630 * Q < 624 * σ 1 Q := h2n
    have hsig_eq : 624 * σ 1 Q = 630 * Q + 666 := by have := Nat.sub_add_cancel (le_of_lt h2n'); linarith only [this, heq]
    have h1 : 624 * (c4 * c5 * c6 * c7) * Q ≤ (630 * Q + 666) * (d4 * d5 * d6 * d7) := by
      calc 624 * (c4 * c5 * c6 * c7) * Q = 624 * ((c4 * c5 * c6 * c7) * Q) := by ring
        _ ≤ 624 * (σ 1 Q * (d4 * d5 * d6 * d7)) := Nat.mul_le_mul_left 624 hmul
        _ = (624 * σ 1 Q) * (d4 * d5 * d6 * d7) := by ring
        _ = (630 * Q + 666) * (d4 * d5 * d6 * d7) := by rw [hsig_eq]
    have h2 : (630 * (d4 * d5 * d6 * d7) + 1000) * Q ≤ 624 * (c4 * c5 * c6 * c7) * Q :=
      Nat.mul_le_mul_right Q hcmp
    linarith only [h1, h2, hqbig]
  have hdef_kill : ∀ (b4 b5 b6 b7 : ℕ),
      σ 1 (349 ^ e4) * b4 ≤ 349 ^ e4 * (b4 + 1) →
      σ 1 (353 ^ e5) * b5 ≤ 353 ^ e5 * (b5 + 1) →
      σ 1 (359 ^ e6) * b6 ≤ 359 ^ e6 * (b6 + 1) →
      σ 1 (p7 ^ e7) * b7 ≤ p7 ^ e7 * (b7 + 1) →
      624 * ((b4 + 1) * (b5 + 1) * (b6 + 1) * (b7 + 1)) ≤ 630 * (b4 * b5 * b6 * b7) → False := by
    intro b4 b5 b6 b7 h4 h5 h6 h7 hc
    have hm : σ 1 Q * (b4 * b5 * b6 * b7) ≤ Q * ((b4 + 1) * (b5 + 1) * (b6 + 1) * (b7 + 1)) := by
      rw [hsig_Q, hQ_def]
      calc _ = (σ 1 (349 ^ e4) * b4) * (σ 1 (353 ^ e5) * b5) * (σ 1 (359 ^ e6) * b6) * (σ 1 (p7 ^ e7) * b7) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h5) h6) h7
        _ = _ := by ring
    have h1 := Nat.mul_le_mul_left 624 hm
    have h2 := Nat.mul_le_mul_left Q hc
    have hpos : 0 < b4 * b5 * b6 * b7 := by
      by_contra h0; push Not at h0
      have : b4 * b5 * b6 * b7 = 0 := by omega
      rw [this] at hc; simp at hc
    have h3 : 624 * σ 1 Q * (b4 * b5 * b6 * b7) ≤ 630 * Q * (b4 * b5 * b6 * b7) := by linarith only [h1, h2]
    have h4 : 624 * σ 1 Q ≤ 630 * Q := Nat.le_of_mul_le_mul_right h3 hpos
    have h5 : 630 * Q < 624 * σ 1 Q := h2n
    exact absurd h4 (by omega)
  by_cases hp7_le907 : p7 ≤ 907
  · have h7' : (908 : ℕ) * p7 ^ e7 ≤ σ 1 (p7 ^ e7) * 907 := by
      have hm := mono_frac (by omega : p7 ≤ 907) (by omega)
      have hb := h1_lb p7 e7 hp7 he7
      have h1 : 908 * p7 ^ e7 * p7 ≤ (p7 + 1) * 907 * p7 ^ e7 := by
        have : 908 * p7 ≤ (p7 + 1) * 907 := by omega
        calc _ = (908 * p7) * p7 ^ e7 := by ring
          _ ≤ ((p7 + 1) * 907) * p7 ^ e7 := Nat.mul_le_mul_right _ this
          _ = _ := by ring
      have h2 := Nat.mul_le_mul_right 907 hb
      exact Nat.le_of_mul_le_mul_right (by linarith only [h1, h2]) hp7.pos
    have hq_big : 666 * (349 * 353 * 359 * 907) < 1000 * Q := by
      calc 666 * (349 * 353 * 359 * 907) < 1000 * (349 * 353 * 359 * 673) := by norm_num
        _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (le_trans (Nat.mul_le_mul_left _ hlo) hQ_ge)
    exact kill_direct 350 354 360 908 349 353 359 907
      (h1_lb 349 e4 hp4 he4) (h1_lb 353 e5 hp5 he5) (h1_lb 359 e6 hp6 he6) h7'
      (by norm_num) (by
        -- check 666*349*353*359*907 = 26735975177778 vs 349*353*359*673 = 29763599581 < wait: 26.7B > 29.7B? No! 29,763,599,581 > 26,735,975,177!
        exact hq_big)
  · have hp7_cases : p7 = 911 ∨ p7 = 919 ∨ p7 = 929 := by
      have hno : ∀ x : ℕ, 908 ≤ x → x ≤ 928 → x ≠ 911 → x ≠ 919 → ¬ x.Prime := by intro x h1 h2 h3 h4; interval_cases x <;> first | exact absurd rfl h3 | exact absurd rfl h4 | norm_num
      by_contra hnot; push Not at hnot
      exact hno p7 (by omega) (by omega) hnot.1 hnot.2.1 hp7
    have h4_1 := h1_lb 349 e4 hp4 he4
    have h5_1 := h1_lb 353 e5 hp5 he5
    have h6_1 := h1_lb 359 e6 hp6 he6
    have h4_u := (sigma_mul_prime_pow_ge (e := e4) hp4).2.le
    have h5_u := (sigma_mul_prime_pow_ge (e := e5) hp5).2.le
    have h6_u := (sigma_mul_prime_pow_ge (e := e6) hp6).2.le
    have h7_u := (sigma_mul_prime_pow_ge (e := e7) hp7).2.le
    rcases hp7_cases with rfl | rfl | rfl
    · -- p7 = 911: all e_i = 1 deficient; any e_i ≥ 2 kills!
      have h7_1 := h1_lb 911 e7 hp7 he7
      by_cases he4_2 : 2 ≤ e4
      · exact kill_direct (1 + 349 + 349 ^ 2) 354 360 912 (349 ^ 2) 353 359 911
          (h2_lb 349 e4 hp4 he4_2) h5_1 h6_1 h7_1 (by norm_num)
          (by calc 666 * (349 ^ 2 * 353 * 359 * 911) < 1000 * (349 ^ 2 * 353 * 359 * 911) := by norm_num
                _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he4_2) (le_self_pow₀ (by decide) (Nat.ne_of_gt he5))) (le_self_pow₀ (by decide) (Nat.ne_of_gt he6))) (le_self_pow₀ (by decide) (Nat.ne_of_gt he7))))
      by_cases he5_2 : 2 ≤ e5
      · exact kill_direct 350 (1 + 353 + 353 ^ 2) 360 912 349 (353 ^ 2) 359 911
          h4_1 (h2_lb 353 e5 hp5 he5_2) h6_1 h7_1 (by norm_num)
          (by calc 666 * (349 * 353 ^ 2 * 359 * 911) < 1000 * (349 * 353 ^ 2 * 359 * 911) := by norm_num
                _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_self_pow₀ (by decide) (Nat.ne_of_gt he4)) (Nat.pow_le_pow_right (by decide) he5_2)) (le_self_pow₀ (by decide) (Nat.ne_of_gt he6))) (le_self_pow₀ (by decide) (Nat.ne_of_gt he7))))
      by_cases he6_2 : 2 ≤ e6
      · exact kill_direct 350 354 (1 + 359 + 359 ^ 2) 912 349 353 (359 ^ 2) 911
          h4_1 h5_1 (h2_lb 359 e6 hp6 he6_2) h7_1 (by norm_num)
          (by calc 666 * (349 * 353 * 359 ^ 2 * 911) < 1000 * (349 * 353 * 359 ^ 2 * 911) := by norm_num
                _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_self_pow₀ (by decide) (Nat.ne_of_gt he4)) (le_self_pow₀ (by decide) (Nat.ne_of_gt he5))) (Nat.pow_le_pow_right (by decide) he6_2)) (le_self_pow₀ (by decide) (Nat.ne_of_gt he7))))
      by_cases he7_2 : 2 ≤ e7
      · exact kill_direct 350 354 360 (1 + 911 + 911 ^ 2) 349 353 359 (911 ^ 2)
          h4_1 h5_1 h6_1 (h2_lb 911 e7 hp7 he7_2) (by norm_num)
          (by calc 666 * (349 * 353 * 359 * 911 ^ 2) < 1000 * (349 * 353 * 359 * 911 ^ 2) := by norm_num
                _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_self_pow₀ (by decide) (Nat.ne_of_gt he4)) (le_self_pow₀ (by decide) (Nat.ne_of_gt he5))) (le_self_pow₀ (by decide) (Nat.ne_of_gt he6))) (Nat.pow_le_pow_right (by decide) he7_2)))
      · have h1s : e4 = 1 ∧ e5 = 1 ∧ e6 = 1 ∧ e7 = 1 := by omega
        rcases h1s with ⟨rfl, rfl, rfl, rfl⟩
        exact False.elim (hdef_kill 349 353 359 911 (by rw [h1_ub 349 hp4]; simp [mul_comm]) (by rw [h1_ub 353 hp5]; simp [mul_comm])
          (by rw [h1_ub 359 hp6]; simp [mul_comm]) (by rw [h1_ub 911 hp7]; simp [mul_comm]) (by norm_num))
    · -- p7 = 919: ≤1 of {e4,e5,e6} ≥ 2 deficient; ≥2 kills!
      have h7_1 := h1_lb 919 e7 hp7 he7
      by_cases h45 : 2 ≤ e4 ∧ 2 ≤ e5
      · exact kill_direct (1 + 349 + 349 ^ 2) (1 + 353 + 353 ^ 2) 360 920 (349 ^ 2) (353 ^ 2) 359 919
          (h2_lb 349 e4 hp4 h45.1) (h2_lb 353 e5 hp5 h45.2) h6_1 h7_1 (by norm_num)
          (by calc 666 * (349 ^ 2 * 353 ^ 2 * 359 * 919) < 1000 * (349 ^ 2 * 353 ^ 2 * 359 * 919) := by norm_num
                _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h45.1) (Nat.pow_le_pow_right (by decide) h45.2)) (le_self_pow₀ (by decide) (Nat.ne_of_gt he6))) (le_self_pow₀ (by decide) (Nat.ne_of_gt he7))))
      by_cases h46 : 2 ≤ e4 ∧ 2 ≤ e6
      · exact kill_direct (1 + 349 + 349 ^ 2) 354 (1 + 359 + 359 ^ 2) 920 (349 ^ 2) 353 (359 ^ 2) 919
          (h2_lb 349 e4 hp4 h46.1) h5_1 (h2_lb 359 e6 hp6 h46.2) h7_1 (by norm_num)
          (by calc 666 * (349 ^ 2 * 353 * 359 ^ 2 * 919) < 1000 * (349 ^ 2 * 353 * 359 ^ 2 * 919) := by norm_num
                _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h46.1) (le_self_pow₀ (by decide) (Nat.ne_of_gt he5))) (Nat.pow_le_pow_right (by decide) h46.2)) (le_self_pow₀ (by decide) (Nat.ne_of_gt he7))))
      by_cases h56 : 2 ≤ e5 ∧ 2 ≤ e6
      · exact kill_direct 350 (1 + 353 + 353 ^ 2) (1 + 359 + 359 ^ 2) 920 349 (353 ^ 2) (359 ^ 2) 919
          h4_1 (h2_lb 353 e5 hp5 h56.1) (h2_lb 359 e6 hp6 h56.2) h7_1 (by norm_num)
          (by calc 666 * (349 * 353 ^ 2 * 359 ^ 2 * 919) < 1000 * (349 * 353 ^ 2 * 359 ^ 2 * 919) := by norm_num
                _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_self_pow₀ (by decide) (Nat.ne_of_gt he4)) (Nat.pow_le_pow_right (by decide) h56.1)) (Nat.pow_le_pow_right (by decide) h56.2)) (le_self_pow₀ (by decide) (Nat.ne_of_gt he7))))
      · by_cases h4e : e4 = 1
        · by_cases h5e : e5 = 1
          · exact False.elim (hdef_kill 349 353 358 918 (by rw [h4e, h1_ub 349 hp4]; simp [mul_comm]) (by rw [h5e, h1_ub 353 hp5]; simp [mul_comm]) h6_u h7_u (by norm_num))
          · have h6e : e6 = 1 := by omega
            exact False.elim (hdef_kill 349 352 359 918 (by rw [h4e, h1_ub 349 hp4]; simp [mul_comm]) h5_u (by rw [h6e, h1_ub 359 hp6]; simp [mul_comm]) h7_u (by norm_num))
        · have h5e : e5 = 1 := by omega
          have h6e : e6 = 1 := by omega
          exact False.elim (hdef_kill 348 353 359 918 h4_u (by rw [h5e, h1_ub 353 hp5]; simp [mul_comm]) (by rw [h6e, h1_ub 359 hp6]; simp [mul_comm]) h7_u (by norm_num))
    · -- p7 = 929: any of {e4,e5,e6} = 1 deficient; all 3 ≥ 2 kills!
      have h7_1 := h1_lb 929 e7 hp7 he7
      by_cases hall : 2 ≤ e4 ∧ 2 ≤ e5 ∧ 2 ≤ e6
      · exact kill_direct (1 + 349 + 349 ^ 2) (1 + 353 + 353 ^ 2) (1 + 359 + 359 ^ 2) 930
          (349 ^ 2) (353 ^ 2) (359 ^ 2) 929
          (h2_lb 349 e4 hp4 hall.1) (h2_lb 353 e5 hp5 hall.2.1) (h2_lb 359 e6 hp6 hall.2.2) h7_1
          (by norm_num)
          (by calc 666 * (349 ^ 2 * 353 ^ 2 * 359 ^ 2 * 929) < 1000 * (349 ^ 2 * 353 ^ 2 * 359 ^ 2 * 929) := by norm_num
                _ ≤ 1000 * Q := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hall.1) (Nat.pow_le_pow_right (by decide) hall.2.1)) (Nat.pow_le_pow_right (by decide) hall.2.2)) (le_self_pow₀ (by decide) (Nat.ne_of_gt he7))))
      · by_cases h4e : e4 = 1
        · exact False.elim (hdef_kill 349 352 358 928 (by rw [h4e, h1_ub 349 hp4]; simp [mul_comm]) h5_u h6_u h7_u (by norm_num))
        by_cases h5e : e5 = 1
        · exact False.elim (hdef_kill 348 353 358 928 h4_u (by rw [h5e, h1_ub 353 hp5]; simp [mul_comm]) h6_u h7_u (by norm_num))
        · have h6e : e6 = 1 := by omega
          exact False.elim (hdef_kill 348 352 359 928 h4_u h5_u (by rw [h6e, h1_ub 359 hp6]; simp [mul_comm]) h7_u (by norm_num))

private lemma exc_373_379_383_close {p7 e4 e5 e6 e7 : ℕ}
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : 385 ≤ p7)
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7)
    (hΔ_mod : (σ 1 (315 * (373 ^ e4 * 379 ^ e5 * 383 ^ e6 * p7 ^ e7)) -
      2 * (315 * (373 ^ e4 * 379 ^ e5 * 383 ^ e6 * p7 ^ e7))) % 12 = 6)
    (hΔ_lt : (σ 1 (315 * (373 ^ e4 * 379 ^ e5 * 383 ^ e6 * p7 ^ e7)) -
      2 * (315 * (373 ^ e4 * 379 ^ e5 * 383 ^ e6 * p7 ^ e7))) * 100 <
      315 * (373 ^ e4 * 379 ^ e5 * 383 ^ e6 * p7 ^ e7))
    (hw : (315 * (373 ^ e4 * 379 ^ e5 * 383 ^ e6 * p7 ^ e7)).Weird) : False := by
  have ⟨_, _, hinf, _⟩ := sigma_Q_bounds (by norm_num) (by norm_num) (by norm_num) hp7
    (by decide) (by decide) (by omega) (by decide) he4 he5 he6 he7 hw.1
  have h7_hi : p7 ≤ 613 := by
    by_contra hgt; push Not at hgt
    have h7_ge : 617 ≤ p7 := by
      have hno : ∀ x : ℕ, 614 ≤ x → x ≤ 616 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p7 (by omega) (by omega) hp7
    have hm7 := mono_frac h7_ge (by decide)
    have hcoef : 624 * 373 * 379 * 383 * 617 ≤ 630 * 372 * 378 * 382 * 616 := by norm_num
    have hL := Nat.mul_le_mul_left (624 * 373 * 379 * 383) hm7
    have hR := Nat.mul_le_mul_right (p7 - 1) hcoef
    have hc : 624 * (373 * 379 * 383 * p7) ≤ 630 * (372 * 378 * 382 * (p7 - 1)) :=
      Nat.le_of_mul_le_mul_right (by linarith only [hL, hR]) (by decide : 0 < 616)
    linarith only [hinf, hc]
  have hch : chain315 (624 + 373 + 379 + 383 + p7) (keys3_rem.map (eval4 373 379 383 p7)) := by
    have ha := chain315_of_linGenB 373 379 383 385 613 p7 h67 h7_hi keys3_a (624 + 373 + 379 + 383) 1 (by decide)
    have hb := chain315_of_linGenB 373 379 383 385 613 p7 h67 h7_hi keys3_b (624 + 373 + 379 + 383 + 4571552) (1 + 7028) (by decide)
    have hc := chain315_of_linGenB 373 379 383 385 613 p7 h67 h7_hi keys3_c (624 + 373 + 379 + 383 + 322785658) (1 + 1138246) (by decide)
    have hsa := lin_sum_keys 373 379 383 p7 keys3_a 4571552 7028 (by decide)
    have hsb := lin_sum_keys 373 379 383 p7 keys3_b 318214106 1131218 (by decide)
    rw [keys3_rem, List.map_append, List.map_append]
    apply chain315_append _ _ _ (chain315_append _ _ _ (by simpa only [one_mul] using ha) (by rw [hsa]; rwa [show 624 + 373 + 379 + 383 + p7 + (4571552 + 7028 * p7) = 624 + 373 + 379 + 383 + 4571552 + (1 + 7028) * p7 by ring]))
    rw [List.sum_append, hsa, hsb]
    rwa [show 624 + 373 + 379 + 383 + p7 + (4571552 + 7028 * p7 + (318214106 + 1131218 * p7)) = 624 + 373 + 379 + 383 + 322785658 + (1 + 1138246) * p7 by ring]
  exact exc_small_p7_close (by norm_num) (by norm_num) (by norm_num) hp7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h67 (by omega)
    he4 he5 he6 he7 (s0_373_379_383_p7 h67 h7_hi) hch hΔ_mod hΔ_lt hw

private lemma exc_349_353_359_close {p7 e4 e5 e6 e7 : ℕ}
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : 361 ≤ p7)
    (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7)
    (hΔ_mod : (σ 1 (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)) -
      2 * (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7))) % 12 = 6)
    (hΔ_lt : (σ 1 (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)) -
      2 * (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7))) * 100 <
      315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7))
    (hw : (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)).Weird) : False := by
  by_cases hsmall : p7 ≤ 661
  · have hch : chain315 (624 + 349 + 353 + 359 + p7) (keys3_rem.map (eval4 349 353 359 p7)) := by
      have ha := chain315_of_linGenB 349 353 359 361 661 p7 h67 hsmall keys3_a (624 + 349 + 353 + 359) 1 (by decide)
      have hb := chain315_of_linGenB 349 353 359 361 661 p7 h67 hsmall keys3_b (624 + 349 + 353 + 359 + 4037938) (1 + 6612) (by decide)
      have hc := chain315_of_linGenB 349 353 359 361 661 p7 h67 hsmall keys3_c (624 + 349 + 353 + 359 + 279022886) (1 + 1037902) (by decide)
      have hsa := lin_sum_keys 349 353 359 p7 keys3_a 4037938 6612 (by decide)
      have hsb := lin_sum_keys 349 353 359 p7 keys3_b 274984948 1031290 (by decide)
      rw [keys3_rem, List.map_append, List.map_append]
      apply chain315_append _ _ _ (chain315_append _ _ _ (by simpa only [one_mul] using ha) (by rw [hsa]; rwa [show 624 + 349 + 353 + 359 + p7 + (4037938 + 6612 * p7) = 624 + 349 + 353 + 359 + 4037938 + (1 + 6612) * p7 by ring]))
      rw [List.sum_append, hsa, hsb]
      rwa [show 624 + 349 + 353 + 359 + p7 + (4037938 + 6612 * p7 + (274984948 + 1031290 * p7)) = 624 + 349 + 353 + 359 + 279022886 + (1 + 1037902) * p7 by ring]
    exact exc_small_p7_close (by norm_num) (by norm_num) (by norm_num) hp7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h67 hsmall
      he4 he5 he6 he7 (s0_349_353_359_p7 h67 hsmall) hch hΔ_mod hΔ_lt hw
  · have h7_lo : 673 ≤ p7 := by
      have hno : ∀ x : ℕ, 662 ≤ x → x ≤ 672 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt; exact hno p7 (by omega) (by omega) hp7
    have ⟨_, _, hinf, _⟩ := sigma_Q_bounds (by norm_num) (by norm_num) (by norm_num) hp7
      (by decide) (by decide) (by omega) (by decide) he4 he5 he6 he7 hw.1
    have h7_hi : p7 ≤ 929 := by
      by_contra hgt; push Not at hgt
      have h7_ge : 937 ≤ p7 := by
        have hno : ∀ x : ℕ, 930 ≤ x → x ≤ 936 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
        by_contra hlt'; exact hno p7 (by omega) (by omega) hp7
      have hm7 := mono_frac h7_ge (by decide)
      have hcoef : 624 * 349 * 353 * 359 * 937 ≤ 630 * 348 * 352 * 358 * 936 := by norm_num
      have hL := Nat.mul_le_mul_left (624 * 349 * 353 * 359) hm7
      have hR := Nat.mul_le_mul_right (p7 - 1) hcoef
      have hc : 624 * (349 * 353 * 359 * p7) ≤ 630 * (348 * 352 * 358 * (p7 - 1)) :=
        Nat.le_of_mul_le_mul_right (by linarith only [hL, hR]) (by decide : 0 < 936)
      linarith only [hinf, hc]
    obtain ⟨S1, hS1_gap, hS1_mem⟩ := build_349_353_359
    have hne666 : σ 1 (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)) -
        2 * (315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)) ≠ 666 :=
      delta_ne_666_349_353_359 hp7 h7_lo h7_hi he4 he5 he6 he7 hw.1
    -- Lift with p7^e7 and boost p4,p5,p6, finishing with Δ ≠ 666!
    set n := 315 * (349 ^ e4 * 353 ^ e5 * 359 ^ e6 * p7 ^ e7)
    let M1 := 315 * 349 * 353 * 359
    have hnd7 : ¬ p7 ∣ M1 := coprime_prime_prod_dvd
      (not_dvd_315_of_prime hp7 (by omega)) (not_dvd_prime_lt hp7 (by norm_num) (by omega))
      (not_dvd_prime_lt hp7 (by norm_num) (by omega)) (not_dvd_prime_lt hp7 (by norm_num) (by omega)) hp7
    obtain ⟨T7, hT7_gap, hT7_mem⟩ := gap315g_mul_pow (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
      hS1_gap hS1_mem hp7 hnd7 (by omega) (by decide) (by omega) e7
    let M2 := M1 * p7 ^ e7
    have hT7_98 : 98 * M2 ≤ 100 * T7.sum id := by rw [hT7_gap.1]; exact mul_pow_lift_98 hp7 (by decide)
    have hM2_big : 10 ^ 10 ≤ M2 := by
      calc 10 ^ 10 ≤ M1 * 673 := by decide
        _ ≤ M2 := Nat.mul_le_mul_left M1 (le_trans h7_lo (le_self_pow₀ hp7.one_le (Nat.ne_of_gt he7)))
    have hbase : 315 * 349 * 353 * 359 * p7 ∣ M2 := Nat.mul_dvd_mul_left M1 (dvd_pow_self p7 (Nat.ne_of_gt he7))
    obtain ⟨U1, hU1_gap, hU1_mem, hU1_ge⟩ := gap315g_boost_pow
      (g1 := 666) (g2 := 1019) (q := 349) (a := 353) (b := 359) (c := p7)
      (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) hp7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (Or.inl (by decide)) (by decide) (by decide) (by omega) (by decide) (by omega) (by omega)
      (e4 - 1) M2 (T7.sum id) T7 (by rwa [hT7_gap.1]) hT7_mem hT7_98 hM2_big (dvd_trans ⟨1, by ring⟩ hbase)
    let M3 := 349 ^ (e4 - 1) * M2
    have hM3_big : 10 ^ 10 ≤ M3 := le_trans hM2_big (Nat.le_mul_of_pos_left M2 (pow_pos (by decide) _))
    obtain ⟨U2, hU2_gap, hU2_mem, hU2_ge⟩ := gap315g_boost_pow
      (g1 := 666) (g2 := 1019) (q := 353) (a := 349) (b := 359) (c := p7)
      (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) hp7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (Or.inl (by decide)) (by decide) (by decide) (by omega) (by decide) (by omega) (by omega)
      (e5 - 1) M3 (U1.sum id) U1 hU1_gap (fun x hx => (hU1_mem x hx).2) hU1_ge hM3_big
      (dvd_trans (dvd_trans ⟨1, by ring⟩ hbase) (dvd_mul_left M2 _))
    let M4 := 353 ^ (e5 - 1) * M3
    have hM4_big : 10 ^ 10 ≤ M4 := le_trans hM3_big (Nat.le_mul_of_pos_left M3 (pow_pos (by decide) _))
    obtain ⟨U3, hU3_gap, hU3_mem, hU3_ge⟩ := gap315g_boost_pow
      (g1 := 666) (g2 := 1019) (q := 359) (a := 349) (b := 353) (c := p7)
      (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) hp7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (Or.inl (by decide)) (by decide) (by decide) (by omega) (by decide) (by omega) (by omega)
      (e6 - 1) M4 (U2.sum id) U2 hU2_gap (fun x hx => (hU2_mem x hx).2) hU2_ge hM4_big
      (dvd_trans (dvd_trans ⟨1, by ring⟩ hbase) (dvd_trans (dvd_mul_left M2 _) (dvd_mul_left M3 _)))
    have hM_eq : 359 ^ (e6 - 1) * M4 = n := by
      dsimp [M4, M3, M2, M1, n]
      have a4 : 349 ^ e4 = 349 ^ (e4 - 1) * 349 := by rw [← pow_succ]; congr 1; omega
      have a5 : 353 ^ e5 = 353 ^ (e5 - 1) * 353 := by rw [← pow_succ]; congr 1; omega
      have a6 : 359 ^ e6 = 359 ^ (e6 - 1) * 359 := by rw [← pow_succ]; congr 1; omega
      rw [a4, a5, a6]; ring
    have hn_big : 10 ^ 10 ≤ n := hM_eq ▸ le_trans hM4_big (Nat.le_mul_of_pos_left M4 (pow_pos (by decide) _))
    have hn_pos : 0 < n := by omega
    set Δ := σ 1 n - 2 * n
    have hΔ_le_L : Δ ≤ U3.sum id := by rw [hM_eq] at hU3_ge; omega
    have hΔ_gt : 1079 < U3.sum id - Δ := by rw [hM_eq] at hU3_ge; omega
    have hnb_Δ : ¬ BadG 666 1019 Δ := by
      unfold BadG Bad315
      rintro ((h|h|h|h|h|h|h|h) | ⟨_, h⟩ | ⟨_, h⟩) <;> first | omega | exact hne666 h
    have hrep : Repr U3 Δ := hU3_gap.2 Δ hΔ_le_L hnb_Δ (not_badG_of_gt (by decide) (by decide) hΔ_gt)
    have hsub : U3 ⊆ n.properDivisors := fun x hx => by
      have hm := hU3_mem x hx; rw [hM_eq] at hm
      exact Nat.mem_properDivisors.mpr ⟨hm.2.2, hm.2.1⟩
    exact not_weird_of_repr hn_pos hw.1 (repr_of_subset hsub hrep) hw

private lemma part2_close {p4 e4 p5 e5 p6 e6 p7 e7 : ℕ}
    (hp4_lo : 319 ≤ p4) (hp4_pr : p4.Prime) (hp4_odd : Odd p4) (he4 : 0 < e4)
    (hp45 : p4 + 2 ≤ p5) (hp5_pr : p5.Prime) (hp5_odd : Odd p5) (he5 : 0 < e5)
    (hp56 : p5 + 2 ≤ p6) (hp6_pr : p6.Prime) (hp6_odd : Odd p6) (he6 : 0 < e6)
    (hp67 : p6 + 2 ≤ p7) (hp7_pr : p7.Prime) (hp7_odd : Odd p7) (he7 : 0 < e7)
    (hlt : 315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) < 10 ^ 21)
    (hw : (315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)).Weird) : False := by
  have h4_lo : 331 ≤ p4 := by
    have hno : ∀ x : ℕ, 319 ≤ x → x ≤ 330 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
    by_contra hlt'; exact hno p4 hp4_lo (by omega) hp4_pr
  set n := 315 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7)
  have ⟨_, _, hinf, hsig⟩ := sigma_Q_bounds hp4_pr hp5_pr hp6_pr hp7_pr
    (by omega) (by omega) (by omega) (by omega) he4 he5 he6 he7 hw.1
  have h4_hi : p4 ≤ 401 := by
    by_contra hgt; push Not at hgt
    have h4_ge : 409 ≤ p4 := by
      have hno : ∀ x : ℕ, 402 ≤ x → x ≤ 408 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p4 (by omega) (by omega) hp4_pr
    have h5_ge : 419 ≤ p5 := by
      have hno : ∀ x : ℕ, 411 ≤ x → x ≤ 418 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p5 (by omega) (by omega) hp5_pr
    have h6_ge : 421 ≤ p6 := by omega
    have h7_ge : 431 ≤ p7 := by
      have hno : ∀ x : ℕ, 423 ≤ x → x ≤ 430 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p7 (by omega) (by omega) hp7_pr
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (mono_frac h4_ge (by decide))
      (mono_frac h5_ge (by decide)))
      (Nat.mul_le_mul (mono_frac h6_ge (by decide))
      (mono_frac h7_ge (by decide)))
    have hcoef : 624 * (409 * 419 * 421 * 431) ≤ 630 * (408 * 418 * 420 * 430) := by norm_num
    have hc : 624 * (p4 * p5 * p6 * p7) ≤ 630 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) :=
      Nat.le_of_mul_le_mul_right (by
        linarith only [Nat.mul_le_mul_left 624 hm,
          Nat.mul_le_mul_right ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) hcoef])
        (by decide : 0 < 408 * 418 * 420 * 430)
    linarith only [hinf, hc]
  have h5_hi : p5 ≤ 449 := by
    by_contra hgt; push Not at hgt
    have h5_ge : 457 ≤ p5 := by
      have hno : ∀ x : ℕ, 450 ≤ x → x ≤ 456 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p5 (by omega) (by omega) hp5_pr
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (mono_frac h4_lo (by decide))
      (mono_frac h5_ge (by decide)))
      (Nat.mul_le_mul (mono_frac (by omega : 459 ≤ p6) (by decide))
      (mono_frac (by omega : 461 ≤ p7) (by decide)))
    have hcoef : 624 * (331 * 457 * 459 * 461) ≤ 630 * (330 * 456 * 458 * 460) := by norm_num
    have hc : 624 * (p4 * p5 * p6 * p7) ≤ 630 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) :=
      Nat.le_of_mul_le_mul_right (by
        linarith only [Nat.mul_le_mul_left 624 hm,
          Nat.mul_le_mul_right ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) hcoef])
        (by decide : 0 < 330 * 456 * 458 * 460)
    linarith only [hinf, hc]
  have h5_lo_p : 337 ≤ p5 := by
    have hno : ∀ x : ℕ, 333 ≤ x → x ≤ 336 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
    by_contra hlt'; exact hno p5 (by omega) (by omega) hp5_pr
  have h6_hi : p6 ≤ 557 := by
    by_contra hgt; push Not at hgt
    have h6_ge : 563 ≤ p6 := by
      have hno : ∀ x : ℕ, 558 ≤ x → x ≤ 562 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
      by_contra hlt'; exact hno p6 (by omega) (by omega) hp6_pr
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (mono_frac h4_lo (by decide))
      (mono_frac h5_lo_p (by decide)))
      (Nat.mul_le_mul (mono_frac h6_ge (by decide))
      (mono_frac (by omega : 565 ≤ p7) (by decide)))
    have hcoef : 624 * (331 * 337 * 563 * 565) ≤ 630 * (330 * 336 * 562 * 564) := by norm_num
    have hc : 624 * (p4 * p5 * p6 * p7) ≤ 630 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) :=
      Nat.le_of_mul_le_mul_right (by
        linarith only [Nat.mul_le_mul_left 624 hm,
          Nat.mul_le_mul_right ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) hcoef])
        (by decide : 0 < 330 * 336 * 562 * 564)
    linarith only [hinf, hc]
  have h6_lo_p : 347 ≤ p6 := by
    have hno : ∀ x : ℕ, 339 ≤ x → x ≤ 346 → ¬ x.Prime := by intro x h1 h2; interval_cases x <;> norm_num
    by_contra hlt'; exact hno p6 (by omega) (by omega) hp6_pr
  have h7_hi : p7 ≤ 1457 := by
    by_contra hgt; push Not at hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (mono_frac h4_lo (by decide))
      (mono_frac h5_lo_p (by decide)))
      (Nat.mul_le_mul (mono_frac h6_lo_p (by decide))
      (mono_frac (by have hne : p7 ≠ 1458 := (fun h => by rw [h] at hp7_pr; norm_num at hp7_pr); omega : 1459 ≤ p7) (by decide)))
    have hcoef : 624 * (331 * 337 * 347 * 1459) ≤ 630 * (330 * 336 * 346 * 1458) := by norm_num
    have hc : 624 * (p4 * p5 * p6 * p7) ≤ 630 * ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) :=
      Nat.le_of_mul_le_mul_right (by
        linarith only [Nat.mul_le_mul_left 624 hm,
          Nat.mul_le_mul_right ((p4 - 1) * (p5 - 1) * (p6 - 1) * (p7 - 1)) hcoef])
        (by decide : 0 < 330 * 336 * 346 * 1458)
    linarith only [hinf, hc]
  have hQ_odd : Odd (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) :=
    (((Odd.pow hp4_odd).mul (Odd.pow hp5_odd)).mul (Odd.pow hp6_odd)).mul (Odd.pow hp7_odd)
  have hΔ_mod : (σ 1 n - 2 * n) % 12 = 6 := by
    rw [hsig, show 2 * n = 630 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) by ring]
    exact (odd_sigma_diff_mod12 hQ_odd).resolve_right (by
      have := (sigma_Q_bounds hp4_pr hp5_pr hp6_pr hp7_pr (by omega) (by omega) (by omega)
        (by omega) he4 he5 he6 he7 hw.1).1; omega)
  have hΔ_lt : (σ 1 n - 2 * n) * 100 < n :=
    excess_lt_100_of_lb hp4_pr hp5_pr hp6_pr hp7_pr (by omega) (by omega) (by omega) (by omega)
      he4 he5 he6 he7 hw.1 (b4 := 331) (b5 := 337) (b6 := 347) (b7 := 349)
      h4_lo h5_lo_p h6_lo_p (by omega)
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  by_cases hnot_exc : ¬ (p5 - p4 = 2 ∧ p6 - p4 = 4) ∧ ¬ (p5 - p4 = 2 ∧ p6 - p4 = 6) ∧
      ¬ (p5 - p4 = 4 ∧ p6 - p4 = 6) ∧ ¬ (p5 - p4 = 4 ∧ p6 - p4 = 10) ∧
      ¬ (p5 - p4 = 6 ∧ p6 - p4 = 10)
  · obtain ⟨S1, hS1_gap, hS1_mem, hS1_99, hS1_LA, _⟩ :=
      part2_build hp4_pr hp5_pr hp6_pr h4_lo h4_hi hp45 h5_hi hp56 h6_hi hp4_odd hp5_odd hp6_odd hnot_exc
    exact part2_lift_and_close (Or.inl rfl) (Or.inl rfl) (by decide) (by decide)
      hp4_pr hp5_pr hp6_pr hp7_pr h4_lo h4_hi hp45 h5_hi hp56 h6_hi hp67 h7_hi
      he4 he5 he6 he7 hS1_gap hS1_mem hS1_99 hS1_LA hΔ_mod hΔ_lt hw
  · have htri : (p4 = 347 ∧ p5 = 349 ∧ p6 = 353) ∨ (p4 = 349 ∧ p5 = 353 ∧ p6 = 359) ∨
        (p4 = 373 ∧ p5 = 379 ∧ p6 = 383) ∨ (p4 = 379 ∧ p5 = 383 ∧ p6 = 389) := by
      have hp4_list : p4 = 331 ∨ p4 = 337 ∨ p4 = 347 ∨ p4 = 349 ∨ p4 = 353 ∨ p4 = 359 ∨
          p4 = 367 ∨ p4 = 373 ∨ p4 = 379 ∨ p4 = 383 ∨ p4 = 389 ∨ p4 = 397 ∨ p4 = 401 := by
        interval_cases p4 <;> first | (simp; done) | (norm_num at hp4_pr)
      have hexc_c : (p5 - p4 = 2 ∧ p6 - p4 = 4) ∨ (p5 - p4 = 2 ∧ p6 - p4 = 6) ∨
          (p5 - p4 = 4 ∧ p6 - p4 = 6) ∨ (p5 - p4 = 4 ∧ p6 - p4 = 10) ∨
          (p5 - p4 = 6 ∧ p6 - p4 = 10) := by
        by_contra hn; push Not at hn
        exact hnot_exc ⟨fun h => hn.1 h.1 h.2, fun h => hn.2.1 h.1 h.2, fun h => hn.2.2.1 h.1 h.2, fun h => hn.2.2.2.1 h.1 h.2, fun h => hn.2.2.2.2 h.1 h.2⟩
      rcases hp4_list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 333 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 333 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 335 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 335 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p6 = 341 by omega] at hp6_pr; norm_num at hp6_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 339 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 339 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 341 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 341 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 343 by omega] at hp5_pr; norm_num at hp5_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p6 = 351 by omega] at hp6_pr; norm_num at hp6_pr
        · have : p5 = 349 := by omega
          have : p6 = 353 := by omega
          simp [‹p5 = _›, ‹p6 = _›]
        · rw [show p5 = 351 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 351 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p6 = 357 by omega] at hp6_pr; norm_num at hp6_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 351 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 351 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p6 = 355 by omega] at hp6_pr; norm_num at hp6_pr
        · have : p5 = 353 := by omega
          have : p6 = 359 := by omega
          simp [‹p5 = _›, ‹p6 = _›]
        · rw [show p5 = 355 by omega] at hp5_pr; norm_num at hp5_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 355 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 355 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 357 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 357 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p6 = 363 by omega] at hp6_pr; norm_num at hp6_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 361 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 361 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 363 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 363 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 365 by omega] at hp5_pr; norm_num at hp5_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 369 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 369 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 371 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 371 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p6 = 377 by omega] at hp6_pr; norm_num at hp6_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 375 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 375 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 377 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 377 by omega] at hp5_pr; norm_num at hp5_pr
        · have e5 : p5 = 379 := by omega
          have e6 : p6 = 383 := by omega
          simp [e5, e6]
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 381 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 381 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p6 = 385 by omega] at hp6_pr; norm_num at hp6_pr
        · have : p5 = 383 := by omega
          have : p6 = 389 := by omega
          simp [‹p5 = _›, ‹p6 = _›]
        · rw [show p5 = 385 by omega] at hp5_pr; norm_num at hp5_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 385 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 385 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 387 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 387 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p6 = 393 by omega] at hp6_pr; norm_num at hp6_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 391 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 391 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 393 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 393 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 395 by omega] at hp5_pr; norm_num at hp5_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 399 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 399 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p6 = 403 by omega] at hp6_pr; norm_num at hp6_pr
        · rw [show p6 = 407 by omega] at hp6_pr; norm_num at hp6_pr
        · rw [show p5 = 403 by omega] at hp5_pr; norm_num at hp5_pr
      · rcases hexc_c with ⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩|⟨ha, hb⟩
        · rw [show p5 = 403 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 403 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 405 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 405 by omega] at hp5_pr; norm_num at hp5_pr
        · rw [show p5 = 407 by omega] at hp5_pr; norm_num at hp5_pr
    rcases htri with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨S1, hS1_gap, hS1_mem⟩ := build_347_349_353
      exact part2_lift_and_close (g1 := 660) (g2 := 1013) (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
        (by decide) (by decide) hp4_pr hp5_pr hp6_pr hp7_pr h4_lo h4_hi hp45 h5_hi hp56 h6_hi hp67 h7_hi
        he4 he5 he6 he7 (by rwa [← hS1_gap.1] at hS1_gap) hS1_mem (by rw [hS1_gap.1]; decide) (by rw [hS1_gap.1]; decide) hΔ_mod hΔ_lt hw
    · exact exc_349_353_359_close hp7_pr hp7_odd hp67 he4 he5 he6 he7 hΔ_mod hΔ_lt hw
    · exact exc_373_379_383_close hp7_pr hp7_odd hp67 he4 he5 he6 he7 hΔ_mod hΔ_lt hw
    · obtain ⟨S1, hS1_gap, hS1_mem⟩ := build_379_383_389
      exact part2_lift_and_close (g1 := 696) (g2 := 1079) (Or.inr ⟨by decide, by decide⟩) (Or.inr ⟨by decide, by decide⟩)
        (by decide) (by decide) hp4_pr hp5_pr hp6_pr hp7_pr h4_lo h4_hi hp45 h5_hi hp56 h6_hi hp67 h7_hi
        he4 he5 he6 he7 (by rwa [← hS1_gap.1] at hS1_gap) hS1_mem (by rw [hS1_gap.1]; decide) (by rw [hS1_gap.1]; decide) hΔ_mod hΔ_lt hw

end E470LeafD

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H2 := by
  constructor
  · intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ n hlt hw _
    cases hxs with
    | cons h3 hxs1 =>
      cases hxs1 with
      | cons h5 hxs2 =>
        cases hxs2 with
        | cons h7 hxs3 =>
          cases hxs3 with
          | cons h311 hxs4 =>
            cases hxs4 with
            | nil =>
              cases ys with
              | nil => simp at hlen
              | cons y5 ys1 =>
                cases ys1 with
                | nil => simp at hlen
                | cons y6 ys2 =>
                  cases ys2 with
                  | nil => simp at hlen
                  | cons y7 ys3 =>
                    cases ys3 with
                    | cons _ _ => simp at hlen
                    | nil =>
                      simp only [List.foldr_cons, List.foldr_nil] at hys
                      rcases h3 with ⟨_, hp3, _, he3'⟩
                      rcases h5 with ⟨_, hp5s, _, he5s⟩
                      rcases h7 with ⟨_, hp7s, _, he7s⟩
                      rcases h311 with ⟨_, hp311s, he311le, _⟩
                      have he3'' := he3' rfl; have he5'' := he5s rfl; have he7'' := he7s rfl
                      dsimp only [n] at hlt hw
                      exact E470LeafD.part1_close he311le hys.1 hys.2.2.1 hys.2.2.2.1 hys.2.2.2.2.1
                        hys.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.1
                        hys.2.2.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        (by convert hlt using 1; simp [← hp3, ← he3'', ← hp5s, ← he5'', ← hp7s, ← he7'', ← hp311s]; ring)
                        (by convert hw using 1; simp [← hp3, ← he3'', ← hp5s, ← he5'', ← hp7s, ← he7'', ← hp311s]; ring)
  · intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ n hlt hw _
    cases hxs with
    | cons h3 hxs1 =>
      cases hxs1 with
      | cons h5 hxs2 =>
        cases hxs2 with
        | cons h7 hxs3 =>
          cases hxs3 with
          | nil =>
            cases ys with
            | nil => simp at hlen
            | cons y4 ys1 =>
              cases ys1 with
              | nil => simp at hlen
              | cons y5 ys2 =>
                cases ys2 with
                | nil => simp at hlen
                | cons y6 ys3 =>
                  cases ys3 with
                  | nil => simp at hlen
                  | cons y7 ys4 =>
                    cases ys4 with
                    | cons _ _ => simp at hlen
                    | nil =>
                      simp only [List.foldr_cons, List.foldr_nil] at hys
                      rcases h3 with ⟨_, hp3, _, he3'⟩
                      rcases h5 with ⟨_, hp5s, _, he5s⟩
                      rcases h7 with ⟨_, hp7s, _, he7s⟩
                      have he3'' := he3' rfl; have he5'' := he5s rfl; have he7'' := he7s rfl
                      dsimp only [n] at hlt hw
                      exact E470LeafD.part2_close
                        hys.1 hys.2.2.1 hys.2.2.2.1 hys.2.2.2.2.1
                        hys.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.1
                        hys.2.2.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        hys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        hys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        (by convert hlt using 1; simp [← hp3, ← he3'', ← hp5s, ← he5'', ← hp7s, ← he7'']; ring)
                        (by convert hw using 1; simp [← hp3, ← he3'', ← hp5s, ← he5'', ← hp7s, ← he7'']; ring)
