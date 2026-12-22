import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1

/-!
Rank-3 signotope packet and reflection symmetry reduction for Erdos Problem 107 (R2.H2.R1.H2).

On any strictly x-monotone planar point sequence P : Fin N -> R x R with nonzero triple
determinants, the Boolean orientation table o i j k = decide (0 < det (P i, P j, P k))
satisfies the four-point Felsner-Weil signotope packet law: across any ordered quadruple
a < b < c < d, the four triple signs (o a b c, o a b d, o a c d, o b c d) change at most
once. Horizontal reflection (i |-> i.rev, (x, y) |-> (-x, y)) preserves strict x-monotonicity
and every triple determinant (up to index reversal), preserving caps, cups, and polygons
without opposite chords.

This discharges the n = 5 case directly from the eight-point signotope pentagon lemma H1,
saturates every four-cap-free eight-element subset for n >= 6 with a pentagon, and breaks
horizontal reflection symmetry on the end triples before passing n >= 6 to H2.
-/

namespace OMA.R_Erdos107_erdos_107_R2_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ o : Fin 8 → Fin 8 → Fin 8 → Bool,
    (∀ a b c d : Fin 8, a < b → b < c → c < d →
      (o a b c = o a b d ∧ o a b d = o a c d) ∨
      (o a b c = o a b d ∧ o a c d = o b c d) ∨
      (o a b d = o a c d ∧ o a c d = o b c d)) →
    (¬ ∃ D : Finset (Fin 8), D.card = 4 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → o i j k = false) →
    (¬ ∃ C : Finset (Fin 8), C.card = 5 ∧
      ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → o i j k = true) →
    ∃ S : Finset (Fin 8), S.card = 5 ∧ ∀ j ∈ S,
      ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ o i j k = false) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ o a j c = true))

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
  let N := 2 ^ (n - 2)
  ∀ P : Fin N → ℝ × ℝ,
  let det (i j k : Fin N) : ℝ :=
    ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
  let poly (S : Finset (Fin N)) : Prop := ∀ j ∈ S,
    ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ det i j k < 0) ∧
       (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ 0 < det a j c))
  StrictMono (fun i => (P i).1) →
  (∀ i j k : Fin N, i < j → j < k → det i j k ≠ 0) →
  (¬ ∃ D : Finset (Fin N), D.card = n - 1 ∧
    ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → det i j k < 0) →
  (¬ ∃ C : Finset (Fin N), C.card = n ∧
    ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → 0 < det i j k) →
  (∀ A : Finset (Fin N), A.card = (n - 2).choose 2 + 1 →
    (∃ C ⊆ A, C.card = 4 ∧ ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → 0 < det i j k) ∨
    (∃ D ⊆ A, D.card = n - 2 ∧ ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → det i j k < 0)) →
  (∀ B : Finset (Fin N), B.card = 8 →
    (¬ ∃ D ⊆ B, D.card = 4 ∧ ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → det i j k < 0) →
    ∃ S ⊆ B, S.card = 5 ∧ poly S) →
  (∀ i₀ i₁ i₂ : Fin N, i₀.val = 0 → i₁.val = 1 → i₂.val = 2 →
    0 < det i₀ i₁ i₂ → 0 < det i₂.rev i₁.rev i₀.rev) →
  ∃ S : Finset (Fin N), S.card = n ∧ poly S

section

private lemma between_pos_iff {u v w a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : c * v = a * u + b * w) (hsame : 0 < u ↔ 0 < w) : 0 < u ↔ 0 < v := by
  by_cases hu : 0 < u
  · have hw : 0 < w := hsame.mp hu
    have hv : 0 < v := by
      by_contra! hv
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hv, mul_pos ha hu, mul_pos hb hw]
    exact iff_of_true hu hv
  · have hw : w ≤ 0 := le_of_not_gt fun hw => hu (hsame.mpr hw)
    have hv : ¬ 0 < v := fun hv =>
      by linarith [mul_pos hc hv, mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hu),
        mul_nonpos_of_nonneg_of_nonpos hb.le hw]
    exact iff_of_false hu hv

private lemma signotope_four_real (p q r s : ℝ × ℝ)
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) (hrs : r.1 < s.1) :
    let d1 := (q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1)
    let d2 := (q.1 - p.1) * (s.2 - q.2) - (q.2 - p.2) * (s.1 - q.1)
    let d3 := (r.1 - p.1) * (s.2 - r.2) - (r.2 - p.2) * (s.1 - r.1)
    let d4 := (r.1 - q.1) * (s.2 - r.2) - (r.2 - q.2) * (s.1 - r.1)
    ((0 < d1 ↔ 0 < d3) → (0 < d1 ↔ 0 < d2)) ∧
    ((0 < d1 ↔ 0 < d4) → (0 < d1 ↔ 0 < d2)) ∧
    ((0 < d1 ↔ 0 < d4) → (0 < d1 ↔ 0 < d3)) ∧
    ((0 < d2 ↔ 0 < d4) → (0 < d2 ↔ 0 < d3)) := by
  dsimp only
  refine ⟨
    between_pos_iff (a := s.1 - p.1) (b := q.1 - p.1) (c := r.1 - p.1)
      (by linarith) (by linarith) (by linarith) (by ring),
    between_pos_iff (a := s.1 - q.1) (b := q.1 - p.1) (c := r.1 - q.1)
      (by linarith) (by linarith) (by linarith) (by ring),
    between_pos_iff (a := s.1 - r.1) (b := r.1 - p.1) (c := r.1 - q.1)
      (by linarith) (by linarith) (by linarith) (by ring),
    between_pos_iff (a := s.1 - r.1) (b := s.1 - p.1) (c := s.1 - q.1)
      (by linarith) (by linarith) (by linarith) (by ring)⟩

private lemma signotope_word_of_iff {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (h : ((A ↔ C) → (A ↔ B)) ∧ ((A ↔ D) → (A ↔ B)) ∧ ((A ↔ D) → (A ↔ C)) ∧ ((B ↔ D) → (B ↔ C))) :
    (decide A = decide B ∧ decide B = decide C) ∨
    (decide A = decide B ∧ decide C = decide D) ∨
    (decide B = decide C ∧ decide C = decide D) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

private lemma signotope_packet_bool {N : ℕ} (P : Fin N → ℝ × ℝ)
    (hmono : StrictMono (fun i => (P i).1)) :
    let o : Fin N → Fin N → Fin N → Bool := fun i j k =>
      decide (0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1))
    ∀ a b c d : Fin N, a < b → b < c → c < d →
      (o a b c = o a b d ∧ o a b d = o a c d) ∨
      (o a b c = o a b d ∧ o a c d = o b c d) ∨
      (o a b d = o a c d ∧ o a c d = o b c d) := fun a b c d hab hbc hcd =>
  signotope_word_of_iff
    (signotope_four_real (P a) (P b) (P c) (P d) (hmono hab) (hmono hbc) (hmono hcd))

private lemma decide_pos_eq_false_iff {x : ℝ} (hne : x ≠ 0) :
    decide (0 < x) = false ↔ x < 0 :=
  ⟨fun h => lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h)) hne,
   fun h => decide_eq_false (not_lt_of_gt h)⟩

private lemma eight_point_pentagon (h1 : H1) (Q : Fin 8 → ℝ × ℝ)
    (hmono : StrictMono (fun i => (Q i).1))
    (hnz : ∀ i j k : Fin 8, i < j → j < k →
      ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) ≠ 0)
    (hnocap : ¬ ∃ D : Finset (Fin 8), D.card = 4 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
        ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) < 0)
    (hnocup : ¬ ∃ C : Finset (Fin 8), C.card = 5 ∧
      ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
        0 < ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1)) :
    ∃ S : Finset (Fin 8), S.card = 5 ∧ ∀ j ∈ S,
      ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧
            ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) < 0) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧
            0 < ((Q j).1 - (Q a).1) * ((Q c).2 - (Q j).2) - ((Q j).2 - (Q a).2) * ((Q c).1 - (Q j).1))) := by
  let o : Fin 8 → Fin 8 → Fin 8 → Bool := fun i j k =>
    decide (0 < ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1))
  obtain ⟨S, hScard, hSno⟩ := h1 o (signotope_packet_bool Q hmono)
    (fun ⟨D, hDc, hD⟩ => hnocap ⟨D, hDc, fun i hi j hj k hk hij hjk =>
      (decide_pos_eq_false_iff (hnz i j k hij hjk)).mp (hD i hi j hj k hk hij hjk)⟩)
    (fun ⟨C, hCc, hC⟩ => hnocup ⟨C, hCc, fun i hi j hj k hk hij hjk =>
      of_decide_eq_true (hC i hi j hj k hk hij hjk)⟩)
  refine ⟨S, hScard, fun j hj ⟨⟨i, hi, k, hk, hij, hjk, hneg⟩, ⟨a, ha, c, hc, haj, hjc, hpos⟩⟩ =>
    hSno j hj ⟨⟨i, hi, k, hk, hij, hjk, (decide_pos_eq_false_iff (hnz i j k hij hjk)).mpr hneg⟩,
      ⟨a, ha, c, hc, haj, hjc, decide_eq_true hpos⟩⟩⟩

private lemma subset_eight_pentagon {N : ℕ} (h1 : H1) (P : Fin N → ℝ × ℝ)
    (hmono : StrictMono (fun i => (P i).1))
    (hnz : ∀ i j k : Fin N, i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0)
    (B : Finset (Fin N)) (hBcard : B.card = 8)
    (hnocap : ¬ ∃ D ⊆ B, D.card = 4 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
        ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) :
    ∃ S ⊆ B, S.card = 5 ∧ ∀ j ∈ S,
      ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧
            ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) ∧
         (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧
            0 < ((P j).1 - (P a).1) * ((P c).2 - (P j).2) - ((P j).2 - (P a).2) * ((P c).1 - (P j).1))) := by
  by_cases hcup : ∃ C ⊆ B, C.card = 5 ∧
      ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
        0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
  · obtain ⟨C, hCB, hCcard, hCcup⟩ := hcup
    exact ⟨C, hCB, hCcard, fun j hj ⟨⟨i, hi, k, hk, hij, hjk, hneg⟩, _⟩ =>
      not_lt_of_gt (hCcup i hi j hj k hk hij hjk) hneg⟩
  · let emb : Fin 8 ↪o Fin N := B.orderEmbOfFin hBcard
    have himg : ∀ T : Finset (Fin 8), T.image emb ⊆ B := fun T x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem B hBcard i
    obtain ⟨S', hS'card, hS'no⟩ := eight_point_pentagon h1 (fun i => P (emb i))
      (hmono.comp emb.strictMono)
      (fun i j k hij hjk => hnz _ _ _ (emb.strictMono hij) (emb.strictMono hjk))
      (fun ⟨D, hDc, hD⟩ => hnocap ⟨D.image emb, himg D,
        by rw [Finset.card_image_of_injective _ emb.injective, hDc],
        fun i hi j hj k hk hij hjk => by
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
          exact hD i' hi' j' hj' k' hk' (emb.lt_iff_lt.mp hij) (emb.lt_iff_lt.mp hjk)⟩)
      (fun ⟨C, hCc, hC⟩ => hcup ⟨C.image emb, himg C,
        by rw [Finset.card_image_of_injective _ emb.injective, hCc],
        fun i hi j hj k hk hij hjk => by
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
          exact hC i' hi' j' hj' k' hk' (emb.lt_iff_lt.mp hij) (emb.lt_iff_lt.mp hjk)⟩)
    refine ⟨S'.image emb, himg S', by rw [Finset.card_image_of_injective _ emb.injective, hS'card], ?_⟩
    rintro j hj ⟨⟨i, hi, k, hk, hij, hjk, hneg⟩, ⟨a, ha, c, hc, haj, hjc, hpos⟩⟩
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    exact hS'no j' hj'
      ⟨⟨i', hi', k', hk', emb.lt_iff_lt.mp hij, emb.lt_iff_lt.mp hjk, hneg⟩,
       ⟨a', ha', c', hc', emb.lt_iff_lt.mp haj, emb.lt_iff_lt.mp hjc, hpos⟩⟩

private lemma reflect_det_eq {N : ℕ} (P : Fin N → ℝ × ℝ) (i j k : Fin N) :
    let Q : Fin N → ℝ × ℝ := fun t => (-(P t.rev).1, (P t.rev).2)
    ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) =
    ((P j.rev).1 - (P k.rev).1) * ((P i.rev).2 - (P j.rev).2) -
      ((P j.rev).2 - (P k.rev).2) * ((P i.rev).1 - (P j.rev).1) := by
  dsimp only
  ring

private lemma reflect_sub_of_image {N : ℕ} {A C : Finset (Fin N)} (h : C ⊆ A.image Fin.rev) :
    C.image Fin.rev ⊆ A := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (h hy)
  simpa only [Fin.rev_rev] using hz

private lemma reflect_no_opposite {N : ℕ} (P : Fin N → ℝ × ℝ) (S' : Finset (Fin N))
    (hS' : ∀ j ∈ S',
      let Q : Fin N → ℝ × ℝ := fun t => (-(P t.rev).1, (P t.rev).2)
      ¬ ((∃ i ∈ S', ∃ k ∈ S', i < j ∧ j < k ∧
            ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) < 0) ∧
         (∃ a ∈ S', ∃ c ∈ S', a < j ∧ j < c ∧
            0 < ((Q j).1 - (Q a).1) * ((Q c).2 - (Q j).2) - ((Q j).2 - (Q a).2) * ((Q c).1 - (Q j).1)))) :
    ∀ j ∈ S'.image Fin.rev,
      ¬ ((∃ i ∈ S'.image Fin.rev, ∃ k ∈ S'.image Fin.rev, i < j ∧ j < k ∧
            ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1) < 0) ∧
         (∃ a ∈ S'.image Fin.rev, ∃ c ∈ S'.image Fin.rev, a < j ∧ j < c ∧
            0 < ((P j).1 - (P a).1) * ((P c).2 - (P j).2) - ((P j).2 - (P a).2) * ((P c).1 - (P j).1))) := by
  rintro j hj ⟨⟨i, hi, k, hk, hij, hjk, hneg⟩, ⟨a, ha, c, hc, haj, hjc, hpos⟩⟩
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  exact hS' j' hj'
    ⟨⟨k', hk', i', hi', Fin.rev_lt_rev.mp hjk, Fin.rev_lt_rev.mp hij,
        by linarith only [reflect_det_eq P k' j' i', hneg]⟩,
     ⟨c', hc', a', ha', Fin.rev_lt_rev.mp hjc, Fin.rev_lt_rev.mp haj,
        by linarith only [reflect_det_eq P c' j' a', hpos]⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R2_H2_R1.H2 := by
  intro h1 h2 n hn P hmono hnz hnocap hnocup hsat
  by_cases hn5 : n = 5
  · subst n
    exact eight_point_pentagon h1 P hmono hnz hnocap hnocup
  · have hn6 : 6 ≤ n := by omega
    have hN3 : 3 ≤ 2 ^ (n - 2) := by
      have h16 : 2 ^ 4 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    let i₀ : Fin (2 ^ (n - 2)) := ⟨0, by omega⟩
    let i₁ : Fin (2 ^ (n - 2)) := ⟨1, by omega⟩
    let i₂ : Fin (2 ^ (n - 2)) := ⟨2, by omega⟩
    by_cases hnorm :
        0 < ((P i₁).1 - (P i₀).1) * ((P i₂).2 - (P i₁).2) -
            ((P i₁).2 - (P i₀).2) * ((P i₂).1 - (P i₁).1) →
        0 < ((P i₁.rev).1 - (P i₂.rev).1) * ((P i₀.rev).2 - (P i₁.rev).2) -
            ((P i₁.rev).2 - (P i₂.rev).2) * ((P i₀.rev).1 - (P i₁.rev).1)
    · refine h2 n hn6 P hmono hnz hnocap hnocup hsat
        (fun B hBcard hBnocap => subset_eight_pentagon h1 P hmono hnz B hBcard hBnocap) ?_
      intro a₀ a₁ a₂ ha₀ ha₁ ha₂
      obtain ⟨rfl, rfl, rfl⟩ : a₀ = i₀ ∧ a₁ = i₁ ∧ a₂ = i₂ :=
        ⟨Fin.ext ha₀, Fin.ext ha₁, Fin.ext ha₂⟩
      exact hnorm
    · obtain ⟨_, hnorm2⟩ := Classical.not_imp.mp hnorm
      let Q : Fin (2 ^ (n - 2)) → ℝ × ℝ := fun t => (-(P t.rev).1, (P t.rev).2)
      have hQ_mono : StrictMono (fun i => (Q i).1) :=
        fun i j hij => neg_lt_neg (hmono (Fin.rev_lt_rev.mpr hij))
      have hQ_nz : ∀ i j k : Fin (2 ^ (n - 2)), i < j → j < k →
          ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) ≠ 0 :=
        fun i j k hij hjk => by
          rw [reflect_det_eq P i j k]
          exact hnz k.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)
      have hQ_nocap : ¬ ∃ D : Finset (Fin (2 ^ (n - 2))), D.card = n - 1 ∧
          ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
            ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) < 0 := by
        rintro ⟨D, hDc, hD⟩
        refine hnocap ⟨D.image Fin.rev, by rw [Finset.card_image_of_injective _ Fin.rev_injective, hDc],
          fun i hi j hj k hk hij hjk => ?_⟩
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
        have hlt := hD k' hk' j' hj' i' hi' (Fin.rev_lt_rev.mp hjk) (Fin.rev_lt_rev.mp hij)
        rwa [reflect_det_eq P k' j' i'] at hlt
      have hQ_nocup : ¬ ∃ C : Finset (Fin (2 ^ (n - 2))), C.card = n ∧
          ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
            0 < ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) := by
        rintro ⟨C, hCc, hC⟩
        refine hnocup ⟨C.image Fin.rev, by rw [Finset.card_image_of_injective _ Fin.rev_injective, hCc],
          fun i hi j hj k hk hij hjk => ?_⟩
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
        have hgt := hC k' hk' j' hj' i' hi' (Fin.rev_lt_rev.mp hjk) (Fin.rev_lt_rev.mp hij)
        rwa [reflect_det_eq P k' j' i'] at hgt
      have hQ_sat : ∀ A : Finset (Fin (2 ^ (n - 2))), A.card = (n - 2).choose 2 + 1 →
          (∃ C ⊆ A, C.card = 4 ∧ ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k →
            0 < ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1)) ∨
          (∃ D ⊆ A, D.card = n - 2 ∧ ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k →
            ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) - ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1) < 0) := by
        intro A hAcard
        rcases hsat (A.image Fin.rev) (by rw [Finset.card_image_of_injective _ Fin.rev_injective, hAcard]) with
          ⟨C, hCA, hCc, hC⟩ | ⟨D, hDA, hDc, hD⟩
        · refine Or.inl ⟨C.image Fin.rev, reflect_sub_of_image hCA,
            by rw [Finset.card_image_of_injective _ Fin.rev_injective, hCc],
            fun i hi j hj k hk hij hjk => ?_⟩
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
          rw [reflect_det_eq P i'.rev j'.rev k'.rev]; simp only [Fin.rev_rev]
          exact hC k' hk' j' hj' i' hi' (Fin.rev_lt_rev.mp hjk) (Fin.rev_lt_rev.mp hij)
        · refine Or.inr ⟨D.image Fin.rev, reflect_sub_of_image hDA,
            by rw [Finset.card_image_of_injective _ Fin.rev_injective, hDc],
            fun i hi j hj k hk hij hjk => ?_⟩
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
          rw [reflect_det_eq P i'.rev j'.rev k'.rev]; simp only [Fin.rev_rev]
          exact hD k' hk' j' hj' i' hi' (Fin.rev_lt_rev.mp hjk) (Fin.rev_lt_rev.mp hij)
      have hQ_norm : ∀ a₀ a₁ a₂ : Fin (2 ^ (n - 2)), a₀.val = 0 → a₁.val = 1 → a₂.val = 2 →
          0 < ((Q a₁).1 - (Q a₀).1) * ((Q a₂).2 - (Q a₁).2) - ((Q a₁).2 - (Q a₀).2) * ((Q a₂).1 - (Q a₁).1) →
          0 < ((Q a₁.rev).1 - (Q a₂.rev).1) * ((Q a₀.rev).2 - (Q a₁.rev).2) -
              ((Q a₁.rev).2 - (Q a₂.rev).2) * ((Q a₀.rev).1 - (Q a₁.rev).1) := by
        intro a₀ a₁ a₂ ha₀ ha₁ ha₂ hpos
        obtain ⟨rfl, rfl, rfl⟩ : a₀ = i₀ ∧ a₁ = i₁ ∧ a₂ = i₂ :=
          ⟨Fin.ext ha₀, Fin.ext ha₁, Fin.ext ha₂⟩
        rw [reflect_det_eq P i₀ i₁ i₂] at hpos
        exact (hnorm2 hpos).elim
      obtain ⟨S', hS'card, hS'no⟩ := h2 n hn6 Q hQ_mono hQ_nz hQ_nocap hQ_nocup hQ_sat
        (fun B hBcard hBnocap => subset_eight_pentagon h1 Q hQ_mono hQ_nz B hBcard hBnocap) hQ_norm
      exact ⟨S'.image Fin.rev, by rw [Finset.card_image_of_injective _ Fin.rev_injective, hS'card],
        reflect_no_opposite P S' hS'no⟩

end

end OMA.R_Erdos107_erdos_107_R2_H2_R1_H2_R1
