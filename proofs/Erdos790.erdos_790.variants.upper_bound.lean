import FormalConjectures.ErdosProblems.«790»

open Filter

namespace OMA.E790
open Finset Erdos790

def W (t j : ℕ) : Finset ℤ := (Ico t (2 * t)).image (fun m : ℕ => (2 : ℤ) ^ j * m)

lemma W_card (t j : ℕ) : (W t j).card = t := by
  rw [W, card_image_of_injective _ fun u v h => by simpa [show (2 : ℤ) ^ j ≠ 0 by positivity] using h]
  simp; omega

lemma mem_W {t j : ℕ} {x : ℤ} : x ∈ W t j ↔ ∃ m : ℕ, t ≤ m ∧ m < 2 * t ∧ x = 2 ^ j * m := by
  simp [W, and_assoc, eq_comm]

lemma W_pos {t j : ℕ} {x : ℤ} (hx : x ∈ W t j) (ht : 1 ≤ t) : 0 < x := by
  obtain ⟨m, h1, -, rfl⟩ := mem_W.mp hx
  have : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
  positivity

lemma W_disj {t i j : ℕ} (hij : i ≠ j) : Disjoint (W t i) (W t j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  refine disjoint_left.mpr fun x hi hj => ?_
  obtain ⟨m, h1, h2, rfl⟩ := mem_W.mp hi
  obtain ⟨k, k1, -, heq⟩ := mem_W.mp hj
  have hpow : (2 : ℤ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
  have : (0 : ℤ) < 2 ^ i := by positivity
  rw [pow_succ] at hpow
  have : (m : ℤ) < 2 * t := by exact_mod_cast h2
  have : (t : ℤ) ≤ k := by exact_mod_cast k1
  nlinarith

def par (j : ℕ) (R : Finset ℤ) : Finset ℤ :=
  if (R.filter (fun x => ¬ Even (x / 2 ^ j))).card ≤ (R.filter (fun x => Even (x / 2 ^ j))).card
  then R.filter (fun x => Even (x / 2 ^ j)) else R.filter (fun x => ¬ Even (x / 2 ^ j))

lemma par_sub (j : ℕ) (R : Finset ℤ) : par j R ⊆ R := by
  unfold par; split_ifs <;> exact filter_subset _ _

lemma sum_mem_W {t j : ℕ} {R : Finset ℤ} (hR : R ⊆ W t j) {a b : ℤ}
    (ha : a ∈ par j R) (hb : b ∈ par j R) : a + b ∈ W t (j + 1) := by
  have hp : Even (a / 2 ^ j) ↔ Even (b / 2 ^ j) := by
    unfold par at ha hb; split_ifs at ha hb <;> simp only [mem_filter] at ha hb <;> tauto
  obtain ⟨m, h1, h2, rfl⟩ := mem_W.mp (hR (par_sub j R ha))
  obtain ⟨m', h1', h2', rfl⟩ := mem_W.mp (hR (par_sub j R hb))
  have h2j : (2 : ℤ) ^ j ≠ 0 := by positivity
  rw [Int.mul_ediv_cancel_left _ h2j, Int.mul_ediv_cancel_left _ h2j] at hp
  simp only [Int.even_coe_nat] at hp
  have hev : Even (m + m') := by
    rcases Nat.even_or_odd m with h | h
    · exact h.add (hp.mp h)
    · exact h.add_odd (Nat.not_even_iff_odd.mp fun h' => (Nat.not_even_iff_odd.mpr h) (hp.mpr h'))
  obtain ⟨k, hk⟩ := hev
  refine mem_W.mpr ⟨k, by omega, by omega, ?_⟩
  have : (m : ℤ) + m' = 2 * k := by exact_mod_cast (by omega : m + m' = 2 * k)
  rw [← mul_add, pow_succ, this]; ring

def rep (X : Finset ℤ) (x : ℤ) : ℕ := (X.filter (fun a => x - a ∈ X ∧ x - a ≠ a)).card

def pop (T : ℕ) (X : Finset ℤ) : Finset ℤ :=
  ((X ×ˢ X).image (fun p => p.1 + p.2)).filter (fun x => T ≤ rep X x)

def Bp (t T : ℕ) (B : Finset ℤ) : ℕ → Finset ℤ
  | 0 => ∅
  | j + 1 => pop T (par j (B ∩ W t j ∪ Bp t T B j))

lemma Bp_sub (t T : ℕ) (B : Finset ℤ) : ∀ j, Bp t T B j ⊆ W t j
  | 0 => by simp [Bp]
  | j + 1 => fun x hx => by
    simp only [Bp, pop, mem_filter, mem_image, mem_product] at hx
    obtain ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, -⟩ := hx
    exact sum_mem_W (union_subset inter_subset_right (Bp_sub t T B j)) ha hb

lemma rep_tree {t T s : ℕ} {B : Finset ℤ} (ht : 1 ≤ t) (hT : 2 ^ (s + 3) < T) :
    ∀ j, ∀ x ∈ Bp t T B j, ∀ U : Finset ℤ, U.card + 2 ^ (j + 1) ≤ 2 ^ (s + 2) →
      ∃ S ⊆ B, Disjoint S U ∧ ∑ y ∈ S, y = x ∧ 2 ≤ S.card ∧ S.card ≤ 2 ^ j ∧ ∀ y ∈ S, 0 < y
  | 0 => fun _ hx => by simp [Bp] at hx
  | j + 1 => fun x hx U hU => by
    have ih := rep_tree (B := B) ht hT j
    have step : ∀ a ∈ B ∩ W t j ∪ Bp t T B j, ∀ V : Finset ℤ,
        V.card + 2 ^ (j + 1) ≤ 2 ^ (s + 2) → a ∉ V →
        ∃ S ⊆ B, Disjoint S V ∧ ∑ y ∈ S, y = a ∧ 1 ≤ S.card ∧ S.card ≤ 2 ^ j ∧ ∀ y ∈ S, 0 < y := by
      intro a ha V hV haV
      rcases mem_union.mp ha with h | h
      · obtain ⟨hB, hW⟩ := mem_inter.mp h
        exact ⟨{a}, by simpa using hB, by simpa using haV, by simp, by simp,
          by simpa using Nat.one_le_two_pow, fun y hy => mem_singleton.mp hy ▸ W_pos hW ht⟩
      · obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := ih a h V hV
        exact ⟨S, h1, h2, h3, by omega, h5, h6⟩
    simp only [Bp, pop, mem_filter] at hx
    set X := par j (B ∩ W t j ∪ Bp t T B j)
    have hp1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    have hpj : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    have hpj' : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hlt : (U ∪ U.image (fun u => x - u)).card < rep X x := by
      have := card_union_le U (U.image (fun u => x - u))
      have := card_image_le (s := U) (f := fun u => x - u)
      have : 2 ^ (s + 3) = 2 * 2 ^ (s + 2) := by ring
      omega
    obtain ⟨a, haF, hanot⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨haX, hbX, hne⟩ := mem_filter.mp haF
    have haU : a ∉ U := fun h => hanot (mem_union_left _ h)
    have hbU : x - a ∉ U := fun h => hanot (mem_union_right _ (mem_image.mpr ⟨x - a, h, by ring⟩))
    obtain ⟨Sa, hSaB, hSaV, hSas, hSa1, hSa2, hSap⟩ := step a (par_sub _ _ haX)
      (insert (x - a) U) (by have := card_insert_le (x - a) U; omega)
      (by simp only [mem_insert, not_or]; exact ⟨fun h => hne h.symm, haU⟩)
    obtain ⟨Sb, hSbB, hSbV, hSbs, hSb1, hSb2, hSbp⟩ := step (x - a) (par_sub _ _ hbX) (U ∪ Sa)
      (by have := card_union_le U Sa; omega)
      (by simp only [mem_union, not_or]; exact ⟨hbU, fun h => disjoint_left.mp hSaV h (mem_insert_self _ _)⟩)
    have hdab : Disjoint Sa Sb := (disjoint_of_subset_right subset_union_right hSbV).symm
    refine ⟨Sa ∪ Sb, union_subset hSaB hSbB, disjoint_union_left.mpr
      ⟨disjoint_of_subset_right (subset_insert _ _) hSaV, disjoint_of_subset_right subset_union_left hSbV⟩,
      by rw [sum_union hdab, hSas, hSbs]; ring,
      by rw [card_union_of_disjoint hdab]; omega,
      by rw [card_union_of_disjoint hdab]; omega,
      fun y hy => (mem_union.mp hy).elim (hSap y) (hSbp y)⟩

lemma low (X : Finset ℤ) : ∀ M ≤ X.card, ∃ S ⊆ X, S.card = M ∧
    ∀ a ∈ S, ∀ b ∈ X, b ∉ S → a < b
  | 0, _ => ⟨∅, by simp, by simp, by simp⟩
  | M + 1, hM => by
    obtain ⟨S, hSX, hSc, hS⟩ := low X M (by omega)
    have hne : (X \ S).Nonempty := by rw [← card_pos, card_sdiff_of_subset hSX]; omega
    set c := (X \ S).min' hne
    have hc := mem_sdiff.mp (min'_mem _ hne)
    refine ⟨insert c S, insert_subset hc.1 hSX, by rw [card_insert_of_notMem hc.2, hSc], fun a ha b hb hbn => ?_⟩
    rw [mem_insert, not_or] at hbn
    rcases mem_insert.mp ha with rfl | ha
    · exact lt_of_le_of_ne (min'_le _ _ (mem_sdiff.mpr ⟨hb, hbn.2⟩)) (fun h => hbn.1 h.symm)
    · exact hS a ha b hb hbn.2

lemma count_side (X P Q Wn : Finset ℤ) (T : ℕ) (hP : P ⊆ X) (hQ : Q ⊆ X)
    (hPQ : Disjoint P Q) (hW : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ Wn) :
    P.card * Q.card ≤
      ((P ×ˢ Q).image (fun p => p.1 + p.2) ∩ pop T X).card * P.card + Wn.card * T := by
  set f : ℤ × ℤ → ℤ := fun p => p.1 + p.2
  set I := (P ×ˢ Q).image f
  have hinj : ∀ x, Set.InjOn Prod.fst ((P ×ˢ Q).filter (fun p => f p = x) : Set (ℤ × ℤ)) :=
    fun x p hp q hq h => by
      simp only [coe_filter, Set.mem_setOf_eq, f] at hp hq
      exact Prod.ext h (by linarith)
  rw [← card_product, card_eq_sum_card_image f (P ×ˢ Q),
    ← sum_filter_add_sum_filter_not I (fun x => x ∈ pop T X)]
  gcongr
  · rw [← filter_mem_eq_inter]
    refine sum_le_card_nsmul _ _ _ fun x _ => card_le_card_of_injOn Prod.fst (fun p hp => ?_) (hinj x)
    simp only [coe_filter, Set.mem_setOf_eq, mem_product] at hp; exact hp.1.1
  · calc ∑ x ∈ I.filter (fun x => x ∉ pop T X), ((P ×ˢ Q).filter (fun p => f p = x)).card
        ≤ ∑ x ∈ I.filter (fun x => x ∉ pop T X), T := sum_le_sum fun x hx => by
          obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
          obtain ⟨p, hp, hpx⟩ := mem_image.mp hx1
          rw [mem_product] at hp
          have hxI : x ∈ (X ×ˢ X).image f := mem_image.mpr ⟨p, mem_product.mpr ⟨hP hp.1, hQ hp.2⟩, hpx⟩
          have hlt : rep X x < T := by_contra fun hc => hx2 (mem_filter.mpr ⟨hxI, not_lt.mp hc⟩)
          refine le_trans (card_le_card_of_injOn Prod.fst (fun q hq => ?_) (hinj x)) hlt.le
          simp only [coe_filter, Set.mem_setOf_eq, mem_product, f] at hq ⊢
          have e : x - q.1 = q.2 := by linarith
          exact ⟨hP hq.1.1, e ▸ hQ hq.1.2, fun h => disjoint_left.mp hPQ hq.1.1 ((e ▸ h) ▸ hq.1.2)⟩
      _ = (I.filter (fun x => x ∉ pop T X)).card * T := by rw [sum_const, smul_eq_mul]
      _ ≤ Wn.card * T := Nat.mul_le_mul_right T (card_le_card <| (filter_subset _ I).trans fun x hx => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
          exact hW _ (hP (mem_product.mp hp).1) _ (hQ (mem_product.mp hp).2))

lemma pop_big (X Wn : Finset ℤ) (T M : ℕ) (hW : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ Wn) :
    2 * M * X.card ≤ M * (pop T X).card + 4 * M * M + 2 * Wn.card * T := by
  by_cases hM : 2 * M ≤ X.card
  swap; · push Not at hM; nlinarith
  obtain ⟨S1, hS1X, hS1c, hS1⟩ := low X M (by omega)
  have hc1 : (X \ S1).card = X.card - M := by rw [card_sdiff_of_subset hS1X, hS1c]
  obtain ⟨S3, hS3, hS3c, hS3lt⟩ := low (X \ S1) (X.card - 2 * M) (by omega)
  set S2 := (X \ S1) \ S3
  have hS2c : S2.card = M := by rw [card_sdiff_of_subset hS3, hc1, hS3c]; omega
  have hS3X : S3 ⊆ X := hS3.trans sdiff_subset
  have hS2X : S2 ⊆ X := sdiff_subset.trans sdiff_subset
  have hA := count_side X S2 S3 Wn T hS2X hS3X sdiff_disjoint hW
  have hB := count_side X S1 S3 Wn T hS1X hS3X
    (disjoint_left.mpr fun x h1 h3 => (mem_sdiff.mp (hS3 h3)).2 h1) hW
  rw [hS2c] at hA; rw [hS1c] at hB
  set I13 := (S1 ×ˢ S3).image (fun p => p.1 + p.2) ∩ pop T X
  set I23 := (S2 ×ˢ S3).image (fun p => p.1 + p.2) ∩ pop T X
  have hdisj : Disjoint I13 I23 := disjoint_left.mpr fun x h13 h23 => by
    obtain ⟨p, hp, hpx⟩ := mem_image.mp (mem_inter.mp h13).1
    obtain ⟨q, hq, hqx⟩ := mem_image.mp (mem_inter.mp h23).1
    rw [mem_product] at hp hq
    have h1 := hS1 p.1 hp.1 q.2 (hS3X hq.2) (mem_sdiff.mp (hS3 hq.2)).2
    have h2 := hS3lt p.2 hp.2 q.1 (mem_sdiff.mp hq.1).1 (mem_sdiff.mp hq.1).2
    linarith
  have hC : I13.card + I23.card ≤ (pop T X).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hC' : M * (I13.card + I23.card) ≤ M * (pop T X).card := Nat.mul_le_mul_left _ hC
  have hX : X.card = S3.card + 2 * M := by omega
  rw [hX]; nlinarith

lemma chain {t T s M : ℕ} {B : Finset ℤ} (ht : 1 ≤ t) (hT : 2 ^ (s + 3) < T)
    (hB : DistinctSubsetSumFree B) :
    M * ∑ i ∈ range (s + 1), (B ∩ W t i).card ≤ M * t + s * (4 * M * M + 2 * t * T) := by
  have hR : ∀ j ≤ s, (B ∩ W t j ∪ Bp t T B j).card = (B ∩ W t j).card + (Bp t T B j).card := fun j hj => by
    refine card_union_of_disjoint (disjoint_left.mpr fun y hy hy' => ?_)
    obtain ⟨S, hSB, -, hsum, h2, -, hpos⟩ := rep_tree (B := B) ht hT j y hy' ∅
      (by simp only [card_empty, zero_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
    have hyS : y ∉ S := fun hyS => by
      have e := add_sum_erase S (fun z => z) hyS
      have : 0 < ∑ z ∈ S.erase y, z := sum_pos (fun z hz => hpos z (mem_of_mem_erase hz))
        (by rw [← card_pos, card_erase_of_mem hyS]; omega)
      linarith
    exact hB y (mem_inter.mp hy).1 S (fun z hz => mem_erase.mpr ⟨fun h => hyS (h ▸ hz), hSB hz⟩) h2 hsum
  have hch : ∀ j ≤ s, M * ∑ i ∈ range (j + 1), (B ∩ W t i).card ≤
      M * ((B ∩ W t j).card + (Bp t T B j).card) + j * (4 * M * M + 2 * t * T) := by
    intro j; induction j with
    | zero => intro _; simp [Bp]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      set R := B ∩ W t j ∪ Bp t T B j
      have hRW : R ⊆ W t j := union_subset inter_subset_right (Bp_sub t T B j)
      have hp := pop_big (par j R) (W t (j + 1)) T M (fun a ha b hb => sum_mem_W hRW ha hb)
      rw [W_card] at hp
      have hpar : R.card ≤ 2 * (par j R).card := by
        have := card_filter_add_card_filter_not (s := R) (fun x => Even (x / 2 ^ j))
        unfold par; split_ifs <;> omega
      have : M * R.card ≤ 2 * M * (par j R).card := by
        calc M * R.card ≤ M * (2 * (par j R).card) := Nat.mul_le_mul_left _ hpar
          _ = 2 * M * (par j R).card := by ring
      have h2 : M * ((B ∩ W t j).card + (Bp t T B j).card) ≤
          M * (Bp t T B (j + 1)).card + (4 * M * M + 2 * t * T) := by
        rw [← hR j (by omega)]; show M * R.card ≤ M * (pop T (par j R)).card + _; omega
      rw [sum_range_succ, mul_add]; nlinarith
  have hfin := hch s le_rfl
  have hRs : (B ∩ W t s).card + (Bp t T B s).card ≤ t := by
    rw [← hR s le_rfl]
    exact (card_le_card (union_subset inter_subset_right (Bp_sub t T B s))).trans_eq (W_card t s)
  have := Nat.mul_le_mul_left M hRs
  omega

lemma l_le (n t s : ℕ) (ht : 1 ≤ t) (hs : 4 ≤ s) (hts : 4 * s * 2 ^ (3 * s) ≤ t)
    (hn1 : t * (s + 1) ≤ n) (hn2 : n ≤ t * (s + 1) + s) : l n ≤ 3 * t + s := by
  set T := 2 ^ (s + 3) + 1
  set M := 2 ^ (3 * s)
  set F : Finset ℤ := (range (n - t * (s + 1))).image (fun i : ℕ => -(i : ℤ) - 1)
  set A : Finset ℤ := (range (s + 1)).biUnion (W t) ∪ F
  have hFcard : F.card = n - t * (s + 1) := by
    rw [card_image_of_injective _ (fun u v h => by simpa using h), card_range]
  have hUcard : ((range (s + 1)).biUnion (W t)).card = t * (s + 1) := by
    rw [card_biUnion fun _ _ _ _ h => W_disj h]; simp [W_card, mul_comm]
  have hdisjF : Disjoint ((range (s + 1)).biUnion (W t)) F := disjoint_left.mpr fun x hx hxF => by
    obtain ⟨_, -, hi⟩ := mem_biUnion.mp hx
    obtain ⟨_, -, rfl⟩ := mem_image.mp hxF
    have := W_pos hi ht; omega
  have hAcard : A.card = n := by rw [card_union_of_disjoint hdisjF, hUcard, hFcard]; omega
  have hnot : ¬ Guarantees n (3 * t + s + 1) := fun hG => by
    obtain ⟨B, hBA, hB, hcard⟩ := hG A hAcard
    have hc := chain (M := M) ht (by omega : 2 ^ (s + 3) < T) hB
    have h4 : 32 * s ≤ 4 ^ s := by
      clear * - hs
      induction s, hs using Nat.le_induction with
      | base => norm_num
      | succ s _ ih => rw [pow_succ]; omega
    have hnum : s * (4 * M * M + 2 * t * T) ≤ 2 * M * t := by
      have e : M = 4 ^ s * 2 ^ s := by dsimp [M]; rw [show 3 * s = 2 * s + s by ring, pow_add, pow_mul]; norm_num
      have hA : s * (4 * M * M) ≤ M * t := calc
        s * (4 * M * M) = M * (4 * s * M) := by ring
        _ ≤ M * t := Nat.mul_le_mul_left _ hts
      have h1 : T ≤ 16 * 2 ^ s := by
        have : 2 ^ (s + 3) = 8 * 2 ^ s := by ring
        have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
      have hB' : s * (2 * t * T) ≤ M * t := calc
        s * (2 * t * T) ≤ s * (2 * t * (16 * 2 ^ s)) := by gcongr
        _ = (32 * s) * 2 ^ s * t := by ring
        _ ≤ 4 ^ s * 2 ^ s * t := by gcongr
        _ = M * t := by rw [e]
      nlinarith
    have hsum : ∑ i ∈ range (s + 1), (B ∩ W t i).card ≤ 3 * t :=
      Nat.le_of_mul_le_mul_left (by nlinarith) (by positivity : 0 < M)
    have hBsub : B ⊆ (range (s + 1)).biUnion (fun i => B ∩ W t i) ∪ F := fun x hx =>
      (mem_union.mp (hBA hx)).elim
        (fun h => let ⟨i, hi, hxi⟩ := mem_biUnion.mp h; mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hx, hxi⟩⟩))
        (mem_union_right _)
    have := card_le_card hBsub
    have := card_union_le ((range (s + 1)).biUnion (fun i => B ∩ W t i)) F
    have := card_biUnion_le (s := range (s + 1)) (t := fun i => B ∩ W t i)
    omega
  classical
  by_contra hcon; push Not at hcon
  obtain ⟨B, h1, h2, h3⟩ := (Nat.findGreatest_of_ne_zero (n := n) (by unfold l; congr) (by omega) : Guarantees n (l n)) A hAcard
  exact hnot fun A' hA' => let ⟨B', b1, b2, b3⟩ := (Nat.findGreatest_of_ne_zero (n := n) (by unfold l; congr) (by omega) : Guarantees n (l n)) A' hA'
    ⟨B', b1, b2, by omega⟩

theorem main : (fun n ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log n) := by
  refine Asymptotics.IsBigO.of_bound 32 ?_
  filter_upwards [eventually_ge_atTop (2 ^ 32)] with n hn
  set L := Nat.log 2 n
  set s := L / 8
  set t := n / (s + 1)
  have hL32 : 32 ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  have hs4 : 4 ≤ s := by omega
  have hpow : 2 ^ (8 * s) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 (by positivity))
  have hkey : 4 * s * 2 ^ (3 * s) * (s + 1) ≤ 2 ^ (8 * s) := by
    have hss : s < 2 ^ s := Nat.lt_two_pow_self
    have h8 : 8 ≤ 2 ^ (3 * s) := (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 * s * 2 ^ (3 * s) * (s + 1) = 2 ^ (3 * s) * (4 * s * (s + 1)) := by ring
      _ ≤ 2 ^ (3 * s) * ((2 ^ s * 8) * 2 ^ s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hss)
      _ ≤ 2 ^ (3 * s) * (2 ^ s * 2 ^ s * 2 ^ (3 * s)) := Nat.mul_le_mul_left _ (by rw [show 2 ^ s * 8 * 2 ^ s = 2 ^ s * 2 ^ s * 8 by ring]; exact Nat.mul_le_mul_left _ h8)
      _ = 2 ^ (8 * s) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hts : 4 * s * 2 ^ (3 * s) ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h1p : 1 ≤ 2 ^ (3 * s) := Nat.one_le_two_pow
  have hl := l_le n t s (by nlinarith) hs4 hts (Nat.div_mul_le_self n (s + 1))
    (by have := Nat.div_add_mod n (s + 1); have := Nat.mod_lt n (show 0 < s + 1 by omega); dsimp [t]; nlinarith)
  have hl4 : (l n : ℝ) ≤ 4 * t := by exact_mod_cast (by nlinarith : l n ≤ 4 * t)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog : Real.log n ≤ 8 * (s + 1) := by
    have h1 := Real.log_lt_log (by positivity) (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n : (n : ℝ) < 2 ^ (L + 1))
    rw [Real.log_pow] at h1
    have := Real.log_two_lt_d9
    have h3 : ((L + 1 : ℕ) : ℝ) ≤ 8 * ((s : ℝ) + 1) := by exact_mod_cast (by omega : L + 1 ≤ 8 * (s + 1))
    have : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have htR : (t : ℝ) * (s + 1) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (s + 1)
  rw [Real.norm_natCast, Real.norm_of_nonneg (div_nonneg (by positivity) hlogpos.le),
    mul_div_assoc', le_div_iff₀ hlogpos]
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ t)]

end OMA.E790

theorem OMA.solution : type_of% @Erdos790.erdos_790.variants.upper_bound := OMA.E790.main
