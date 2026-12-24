import FormalConjectures.ErdosProblems.«131»
import Mathlib.Combinatorics.Additive.SubsetSum

namespace OMA.E131
open Finset Erdos131
open scoped Classical

abbrev level {G : Type*} (H : Finset G) (d : G → ℕ) (t : ℕ) := H.filter (d · ≤ t)
noncomputable abbrev shift {G : Type*} [AddCommGroup G] (x : G) (B : Finset G) := B.image (x + ·)
noncomputable abbrev delta {G : Type*} [AddCommGroup G] (B : Finset G) (x : G) := (shift x B \ B).card

lemma shift_card {G : Type*} [AddCommGroup G] (x : G) (B : Finset G) : (shift x B).card = B.card :=
  card_image_of_injective _ (add_right_injective _)

lemma shift_mem {G : Type*} [AddCommGroup G] {x z : G} {B : Finset G} : z ∈ shift x B ↔ z - x ∈ B :=
  ⟨fun hz => by obtain ⟨b, hb, rfl⟩ := mem_image.1 hz; simpa using hb, fun h => mem_image.2 ⟨z - x, h, by abel⟩⟩

lemma delta_zero {G : Type*} [AddCommGroup G] (B : Finset G) : delta B 0 = 0 := by simp [delta, shift]

lemma delta_neg {G : Type*} [AddCommGroup G] (B : Finset G) (x : G) : delta B (-x) = delta B x := by
  rw [delta, ← shift_card x]; dsimp only [shift]; rw [image_sdiff _ _ (add_right_injective _)]
  simp only [image_image, Function.comp_def, ← add_assoc, add_neg_cancel, zero_add, image_id']
  exact card_sdiff_comm (shift_card x B).symm

lemma delta_add {G : Type*} [AddCommGroup G] (B : Finset G) (x y : G) : delta B (x + y) ≤ delta B x + delta B y := by
  have hsub : shift (x + y) B \ B ⊆ (shift x B \ B) ∪ shift x (shift y B \ B) := by
    have hsh : shift x (shift y B \ B) = shift (x + y) B \ shift x B := by
      dsimp only [shift]; rw [image_sdiff _ _ (add_right_injective _), image_image]; congr 1; ext z; simp [add_assoc]
    rw [hsh]
    intro g hg; obtain ⟨hm, hn⟩ := mem_sdiff.1 hg
    by_cases h : g ∈ shift x B
    · exact mem_union_left _ (mem_sdiff.2 ⟨h, hn⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hm, h⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans_eq (by rw [shift_card]))

lemma packing_contradiction {G : Type*} [AddCommGroup G] (H C : Finset G) (d : G → ℕ) (a k : ℕ)
    (hk : 0 < k) (hsize : 2 * k ≤ H.card) (ha : 2 * a ≤ k) (hbig : 8 * a < C.card)
    (hCH : C ⊆ H) (hclosed : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) (hC : ∀ g ∈ C, d g ≤ a)
    (hz : 0 ∈ H) (hd0 : d 0 = 0) (htri : ∀ x y, d (x + y) ≤ d x + d y) (hneg : ∀ x, d (-x) = d x)
    (hinter : ∀ t : ℕ, (∃ g ∈ H, t < d g) → ∃ u ∈ H, t < d u ∧ d u ≤ t + a)
    (hsum : ∑ j ∈ range k, (level H d j).card = k ^ 2) : False := by
  have hmono {s t : ℕ} (hst : s ≤ t) : level H d s ⊆ level H d t := fun _ h => mem_filter.2 ⟨(mem_filter.1 h).1, (mem_filter.1 h).2.trans hst⟩
  have all_low (t : ℕ) (h : ¬ ∃ g ∈ H, t < d g) : level H d t = H := filter_true_of_mem fun g hg => le_of_not_gt fun hgt => h ⟨g, hg, hgt⟩
  by_cases haz : a = 0
  · subst a
    have h0 : ¬ ∃ g ∈ H, 0 < d g := fun hi => by obtain ⟨_, _, hu, hb⟩ := hinter 0 hi; omega
    have hfa (t : ℕ) : level H d t = H := all_low t fun ⟨v, hv, _⟩ => h0 ⟨v, hv, by omega⟩
    simp only [hfa, sum_const, card_range, nsmul_eq_mul] at hsum; nlinarith [Nat.mul_le_mul_left k hsize]
  have hpack (t : ℕ) (hgap : ∀ v ≤ t, ∃ u ∈ H, v < d u ∧ d u ≤ v + a) : ∀ j, (3 * j + 1) * a ≤ t → (j + 1) * C.card ≤ (level H d ((3 * j + 1) * a)).card := by
    intro j; induction j with
    | zero => intro _; simpa using card_le_card fun g hg => mem_filter.2 ⟨hCH hg, hC g hg⟩
    | succ j ih =>
      intro ht; rw [show (3 * (j + 1) + 1) * a = (3 * j + 1) * a + 3 * a by ring] at ht ⊢
      specialize ih (by omega)
      obtain ⟨u, hu, hlo, hhi⟩ := hgap ((3 * j + 1) * a + a) (by omega)
      let U := C.image (u + ·)
      have hsub : U ⊆ level H d ((3 * j + 1) * a + 3 * a) := fun x hx => by
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; have := hC z hz; have := htri u z
        exact mem_filter.2 ⟨hclosed u hu z (hCH hz), by omega⟩
      have hd : Disjoint (level H d ((3 * j + 1) * a)) U := disjoint_left.2 fun x hx hxU => by
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hxU; have hb := (mem_filter.1 hx).2; have hc := hC z hz
        have hrev := htri (u + z) (-z); rw [add_neg_cancel_right, hneg] at hrev; omega
      have htot := card_le_card (union_subset (hmono (Nat.le_add_right _ _)) hsub)
      rw [card_union_of_disjoint hd, card_image_of_injective _ (add_right_injective _)] at htot; nlinarith
  have hlevel (t : ℕ) (hat : a ≤ t) (htk : t < k) : 2 * t + 1 ≤ (level H d t).card := by
    by_cases hhigh : ∃ g ∈ H, t < d g
    · let j := (t - a) / (3 * a)
      have hdiv := Nat.div_add_mod (t - a) (3 * a); have hrem := Nat.mod_lt (t - a) (by omega : 0 < 3 * a)
      have hjn : (3 * j + 1) * a ≤ t ∧ t < (3 * j + 1) * a + 3 * a := by dsimp [j]; ring_nf at *; omega
      have hgap : ∀ v ≤ t, ∃ u ∈ H, v < d u ∧ d u ≤ v + a := fun v hv => by obtain ⟨g, hg, hgt⟩ := hhigh; exact hinter v ⟨g, hg, by omega⟩
      have := hpack t hgap j hjn.1; have := card_le_card (hmono hjn.1); have := Nat.mul_le_mul_left (j + 1) hbig.le
      nlinarith [Nat.zero_le (j * a)]
    · rw [all_low t hhigh]; omega
  have ha0 : 0 < a := by omega
  have hfirst : (2 * a) ^ 2 < ∑ j ∈ range (2 * a), (level H d j).card := by
    rw [two_mul, sum_range_add]
    have h1 := sum_le_sum (s := range a) (f := fun _ => 1) (g := fun i => (level H d i).card) fun i _ => card_pos.2 ⟨0, mem_filter.2 ⟨hz, by omega⟩⟩
    have h2 := sum_le_sum (s := range a) (f := fun _ => 4 * a) (g := fun i => (level H d (a + i)).card) fun i _ =>
      (by omega : 4 * a ≤ C.card).trans (card_le_card fun g hg => mem_filter.2 ⟨hCH hg, (hC g hg).trans (by omega)⟩)
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h1 h2; nlinarith
  have hstrong (n : ℕ) (hn : 2 * a ≤ n) (hnk : n ≤ k) : n ^ 2 < ∑ j ∈ range n, (level H d j).card := by
    induction n, hn using Nat.le_induction with
    | base => exact hfirst
    | succ n hn ih => rw [sum_range_succ]; have := ih (by omega); have := hlevel n (by omega) (by omega); nlinarith
  exact (hstrong k ha le_rfl).ne hsum.symm

lemma cyclic_boundary (m : ℕ) (hm : 0 < m) (B R : Finset (ZMod m)) (hr : R.Nonempty) (hz : 0 ∈ B)
    (hb : (B : Set (ZMod m)) ⊆ AddSubgroup.closure (R : Set (ZMod m)))
    (havoid : ∀ r ∈ R, -r ∉ B) (hanti : ∀ x ∈ R, ∀ y ∈ R, x + y = 0 → x = y) :
    ∃ x ∈ R, 4 * B.card + min (2 * (B.card + 1)) R.card ≤ 4 * (B ∪ B.image (x + ·)).card := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let H := AddSubgroup.closure (R : Set (ZMod m)); let K := (H : Set (ZMod m)).toFinset
  let a := R.sup (delta B)
  have hBK : B ⊆ K := fun _ h => Set.mem_toFinset.2 (hb h)
  have hR (r : ZMod m) (h : r ∈ R) : r ∈ H := AddSubgroup.subset_closure h
  obtain ⟨r, hr', heq⟩ := exists_mem_eq_sup R hr (delta B)
  refine ⟨r, hr', ?_⟩
  rw [union_comm B, ← card_sdiff_add_card]
  have hdel : (B.image (r + ·) \ B).card = a := by convert heq.symm
  rw [hdel]
  by_contra! hbad
  have hkc := card_le_card (show R.image Neg.neg ⊆ K \ B from fun z hz' => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz'; exact mem_sdiff.2 ⟨Set.mem_toFinset.2 (H.neg_mem (hR y hy)), havoid y hy⟩)
  rw [card_image_of_injective _ neg_injective, card_sdiff_of_subset hBK] at hkc
  let X := if 2 * B.card ≤ K.card then B else K \ B
  have hX : X ⊆ K := by dsimp [X]; split <;> [exact hBK; exact sdiff_subset]
  have hXB : ∀ x ∈ H, delta X x = delta B x := fun x hx => by
    dsimp [X]; split
    · rfl
    · have hsg : shift x K = K := by
        ext g; simp only [shift_mem, K, Set.mem_toFinset, SetLike.mem_coe]
        exact ⟨fun h => by simpa using H.add_mem h hx, fun h => H.sub_mem h hx⟩
      have hsets : (K \ shift x B) \ (K \ B) = B \ shift x B := by
        ext g; simp only [mem_sdiff]
        exact ⟨fun ⟨⟨hk, hn⟩, h⟩ => ⟨by by_contra hm; exact h ⟨hk, hm⟩, hn⟩, fun ⟨hb', hn⟩ => ⟨⟨hBK hb', hn⟩, fun h => h.2 hb'⟩⟩
      have hsh : shift x (K \ B) = shift x K \ shift x B := by convert image_sdiff K B (add_right_injective x)
      rw [delta, hsh, hsg]
      convert (congrArg card hsets).trans (card_sdiff_comm (shift_card x B).symm)
  have hbpos := card_pos.2 ⟨0, hz⟩; have hrpos := card_pos.2 hr
  have hXsize : 0 < X.card ∧ 2 * a ≤ X.card ∧ 2 * X.card ≤ K.card := by
    dsimp [X]; split
    · omega
    · rw [card_sdiff_of_subset hBK]; omega
  let C := insert 0 (R ∪ R.image Neg.neg)
  have hnR : (0 : ZMod m) ∉ R := fun h => havoid 0 h (by simpa using hz)
  have hCsize : 2 * R.card ≤ C.card := by
    have hone : (R ∩ R.image Neg.neg).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      have hfix {z : ZMod m} (hz : z ∈ R ∩ R.image Neg.neg) : 2 * z.val = m := by
        obtain ⟨hzR, hzn⟩ := mem_inter.1 hz; obtain ⟨w, hw, hzw⟩ := mem_image.1 hzn
        have h := hanti z hzR w hw (by rw [← hzw]; abel)
        exact (z.neg_eq_self_iff.1 (h ▸ hzw)).resolve_left fun he => hnR (he ▸ hzR)
      exact ZMod.val_injective m (by have := hfix hx; have := hfix hy; omega)
    have hc := card_union_add_card_inter R (R.image Neg.neg)
    rw [card_image_of_injective _ neg_injective] at hc
    rw [show C.card = (R ∪ R.image Neg.neg).card + 1 from card_insert_of_notMem (by simpa using hnR)]; omega
  have hC : ∀ z ∈ C, delta X z ≤ a ∧ z ∈ K := fun z h => by
    rcases mem_insert.1 h with rfl | h
    · exact ⟨by simp [delta_zero], Set.mem_toFinset.2 H.zero_mem⟩
    · rcases mem_union.1 h with hrz | hneg
      · exact ⟨(hXB z (hR z hrz)).le.trans (le_sup hrz), Set.mem_toFinset.2 (hR z hrz)⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hneg
        rw [delta_neg, hXB y (hR y hy)]; exact ⟨le_sup hy, Set.mem_toFinset.2 (H.neg_mem (hR y hy))⟩
  have hD (y : ZMod m) (hy : y ∈ R) : delta X y ≤ a := (hXB y (hR y hy)).le.trans (le_sup hy)
  refine packing_contradiction K C (delta X) a X.card hXsize.1 hXsize.2.2 hXsize.2.1 (by omega)
    (fun z h => (hC z h).2) (fun x hx y hy => Set.mem_toFinset.2 (H.add_mem (Set.mem_toFinset.1 hx) (Set.mem_toFinset.1 hy)))
    (fun z h => (hC z h).1) (Set.mem_toFinset.2 H.zero_mem) (delta_zero X) (delta_add X) (delta_neg X) ?_ ?_
  · rintro t ⟨g, hg, hgt⟩; by_contra! hgap
    have hlow : ∀ v ∈ H, delta X v ≤ t := fun v hv => by
      induction hv using AddSubgroup.closure_induction_left with
      | zero => rw [delta_zero]; omega
      | add_left x hx y hy ih =>
        have := hgap (x + y) (Set.mem_toFinset.2 (H.add_mem (hR x hx) hy)); have := hD x hx; have := delta_add X x y; omega
      | neg_add_cancel x hx y hy ih =>
        have := hgap (-x + y) (Set.mem_toFinset.2 (H.add_mem (H.neg_mem (hR x hx)) hy)); have := hD x hx
        have htr := delta_add X (-x) y; rw [delta_neg] at htr; omega
    exact (hlow g (Set.mem_toFinset.1 hg)).not_gt hgt
  · have hsize (g : ZMod m) : X.card - delta X g = (X.filter fun y => y - g ∈ X).card := by
      have hd := card_sdiff_add_card_inter (shift g X) X; rw [shift_card] at hd
      have he : X ∩ shift g X = X.filter fun y => y - g ∈ X := by ext y; simp only [mem_inter, mem_filter, shift_mem]
      unfold delta; rw [← he, inter_comm]; exact Nat.sub_eq_of_eq_add' (by convert hd.symm)
    have hswap (y : ZMod m) (hy : y ∈ X) : (K.filter fun g => y - g ∈ X).card = X.card := by
      have he : K.filter (fun g => y - g ∈ X) = X.image (y - ·) := by
        ext g; refine ⟨fun hg => mem_image.2 ⟨y - g, (mem_filter.1 hg).2, by abel⟩, fun hg => ?_⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hg
        exact mem_filter.2 ⟨Set.mem_toFinset.2 (H.sub_mem (Set.mem_toFinset.1 (hX hy)) (Set.mem_toFinset.1 (hX hz))), by simpa using hz⟩
      rw [he, card_image_of_injective _ sub_right_injective]
    calc _ = ∑ g ∈ K, (X.card - delta X g) := by
          simp only [card_filter]; rw [sum_comm]; refine sum_congr rfl fun g _ => ?_
          have he : (range X.card).filter (delta X g ≤ ·) = Ico (delta X g) X.card := by ext j; simp [and_comm]
          rw [← card_filter, he, Nat.card_Ico]
      _ = ∑ y ∈ X, X.card := by
          simp_rw [hsize, card_filter]; rw [sum_comm]; refine sum_congr rfl fun y hy => ?_
          simpa only [card_filter] using hswap y hy
      _ = _ := by simp [pow_two]

def b (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => b s i + (min (2 * (b s i + 1)) (s - i) + 3) / 4

lemma b_step (s i : ℕ) : 4 * b s i + min (2 * (b s i + 1)) (s - i) ≤ 4 * b s (i + 1) := by rw [b]; omega

def check (s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, i, y => decide (s ^ 2 ≤ 9 * y + 2 * (s - i - 1) ^ 2) && check s k (i + 1) (y + (min (2 * (y + 1)) (s - i) + 3) / 4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
lemma small_check : ∀ s : Fin 400, check s s 0 1 = true := by decide +kernel

lemma numerical (s p : ℕ) (hp : p < s) : s ^ 2 ≤ 9 * b s p + 2 * (s - p - 1) ^ 2 := by
  by_cases hs : 400 ≤ s
  · have b_mono : Monotone (b s) := monotone_nat_of_le_succ fun i => by rw [b]; omega
    have early (i : ℕ) (hi : i ≤ s / 20) : i * (i + 1) ≤ 2 * b s i := by
      induction i with
      | zero => simp
      | succ i ih =>
        specialize ih (by omega); have := b_step s i
        by_cases sm : i ≤ 3
        · have h0 : b s 0 = 1 := rfl; have := b_step s 0; have := b_step s 1; have := b_step s 2; have := b_step s 3
          interval_cases i <;> simp only [Nat.reduceAdd, Nat.reduceMul] at * <;> omega
        · have : 4 * (i + 1) ≤ 2 * (b s i + 1) := by nlinarith [Nat.zero_le ((i - 4) * (i + 1)), Nat.sub_add_cancel (by omega : 4 ≤ i)]
          have : b s i + (i + 1) ≤ b s (i + 1) := by omega
          nlinarith
    let j := s / 20
    have hjs : j ≤ s := by dsimp [j]; omega
    have hj : 20 ≤ j := by dsimp [j]; omega
    have hstart : s ≤ 2 * b s j := by have := early j le_rfl; nlinarith [Nat.mul_le_mul_right (j + 1) hj, (by dsimp [j]; omega : s < 20 * (j + 1))]
    let r := s - p - 1; change s ^ 2 ≤ 9 * b s p + 2 * r ^ 2
    by_cases hjp : j ≤ p
    · have hafter : (s - j) ^ 2 ≤ 8 * b s p + (s - p) ^ 2 := by
        induction p, hjp using Nat.le_induction with
        | base => omega
        | succ q hq ih =>
          specialize ih (by omega); have hm := b_mono hq; have hstep := b_step s q
          rw [min_eq_right (by omega)] at hstep
          have he : s - q = (s - (q + 1)) + 1 := by omega
          rw [he] at ih hstep; nlinarith
      rw [show s - p = r + 1 by dsimp [r]; omega] at hafter
      have := Nat.sub_add_cancel hjs
      have := Nat.mul_self_le_mul_self (by dsimp [j]; omega : 19 * s ≤ 20 * (s - j))
      nlinarith [sq_nonneg ((r : ℤ) - 2), Nat.mul_self_le_mul_self hs]
    · nlinarith [Nat.mul_self_le_mul_self (by dsimp [j, r]; omega : 3 * s ≤ 4 * r)]
  · have hcs : ∀ k i, check s k i (b s i) = true → ∀ q, i ≤ q → q < i + k → s ^ 2 ≤ 9 * b s q + 2 * (s - q - 1) ^ 2 := fun k => by
      induction k with
      | zero => intros; omega
      | succ k ih =>
        intro i h q hl hu; simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases eq_or_lt_of_le hl with rfl | hlt
        · exact h.1
        · exact ih (i + 1) h.2 q hlt (by omega)
    exact hcs s 0 (small_check ⟨s, by omega⟩) p (Nat.zero_le _) (by omega)

lemma olson {m : ℕ} (hm : 0 < m) (S : Finset (ZMod m)) (hzero : ∀ T ⊆ S, T.Nonempty → ∑ t ∈ T, t ≠ 0) :
    S.card ^ 2 ≤ 9 * (S.subsetSum.card - 1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = ∅
    · simp [he]
    have search : ∀ R P : Finset (ZMod m), Disjoint P R → P ∪ R = S → R.Nonempty →
        (P : Set (ZMod m)) ⊆ AddSubgroup.closure (R : Set (ZMod m)) → b S.card P.card ≤ P.subsetSum.card →
        S.card ^ 2 ≤ 9 * (S.subsetSum.card - 1) := by
      intro R; induction R using Finset.strongInductionOn with
      | _ R shrinks =>
        intro P hd hpart hr hgen hbudget
        have hsumgen : (P.subsetSum : Set (ZMod m)) ⊆ AddSubgroup.closure (R : Set (ZMod m)) := fun a ha => by
          obtain ⟨T, hT, rfl⟩ := mem_subsetSum_iff.1 ha; exact AddSubgroup.sum_mem _ fun t ht => hgen (hT ht)
        have hav : ∀ r ∈ R, -r ∉ P.subsetSum := fun r hr' hrmem => by
          obtain ⟨T, hT, hsum⟩ := mem_subsetSum_iff.1 hrmem
          have hrT : r ∉ T := fun h => disjoint_left.1 hd (hT h) hr'
          exact hzero (insert r T) (hpart ▸ insert_subset (mem_union_right P hr') (hT.trans subset_union_left)) (insert_nonempty _ _)
            (by rw [sum_insert hrT, hsum, add_neg_cancel])
        have hanti : ∀ x ∈ R, ∀ y ∈ R, x + y = 0 → x = y := fun x hx y hy hsum => by_contra fun hxy =>
          hzero {x, y} (hpart ▸ insert_subset (mem_union_right P hx) (singleton_subset_iff.2 (mem_union_right P hy)))
            (insert_nonempty _ _) (by simpa [hxy] using hsum)
        obtain ⟨x, hx, hinc⟩ := cyclic_boundary m hm P.subsetSum R hr (by simp) hsumgen hav hanti
        let V := R.erase x; have hV : V ⊂ R := erase_ssubset hx; have hxP : x ∉ P := fun h => disjoint_left.1 hd h hx
        have hins : insert x V = R := insert_erase hx
        have hsum : P.card + R.card = S.card := by rw [← hpart, card_union_of_disjoint hd]
        have hVcard : V.card + 1 = R.card := card_erase_add_one hx
        by_cases hdrop : x ∈ AddSubgroup.closure (V : Set (ZMod m))
        · have hgenV : AddSubgroup.closure (R : Set (ZMod m)) ≤ AddSubgroup.closure (V : Set (ZMod m)) :=
            (AddSubgroup.closure_le _).2 fun a ha => by
              by_cases h : a = x
              · simpa [h] using hdrop
              · exact AddSubgroup.subset_closure (mem_erase.2 ⟨h, ha⟩)
          have hneV : V.Nonempty := by by_contra! hv; rw [hv] at hdrop; exact hav x hx (by simp [(by simpa using hdrop : x = 0)])
          refine shrinks V hV (insert x P) (disjoint_insert_left.2 ⟨notMem_erase x R, hd.mono_right (erase_subset _ _)⟩)
            (by rw [← hpart, ← hins, insert_union, union_insert]) hneV (fun a ha => by
              rcases mem_insert.1 ha with rfl | ha
              · exact hdrop
              · exact hgenV (hgen ha)) ?_
          rw [card_insert_of_notMem hxP, b]
          have hinsP : (insert x P).subsetSum = P.subsetSum ∪ P.subsetSum.image (x + ·) := by
            ext a; constructor
            · intro ha; obtain ⟨T, hT, rfl⟩ := mem_subsetSum_iff.1 ha
              by_cases hm' : x ∈ T
              · exact mem_union_right _ (mem_image.2 ⟨∑ y ∈ T.erase x, y,
                  mem_subsetSum_iff.2 ⟨_, fun y hy => (mem_insert.1 (hT (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy), rfl⟩,
                  by simpa [add_comm] using sum_erase_add T id hm'⟩)
              · exact mem_union_left _ (mem_subsetSum_iff.2 ⟨T, fun y hy => (mem_insert.1 (hT hy)).resolve_left fun h => hm' (h ▸ hy), rfl⟩)
            · intro ha; rcases mem_union.1 ha with hp | hi
              · exact subsetSum_mono (subset_insert _ _) hp
              · obtain ⟨z, hz, rfl⟩ := mem_image.1 hi; obtain ⟨T, hT, rfl⟩ := mem_subsetSum_iff.1 hz
                exact mem_subsetSum_iff.2 ⟨insert x T, insert_subset_insert _ hT, sum_insert fun h => hxP (hT h)⟩
          rw [← hinsP] at hinc; have := min_le_min (by omega : 2 * (b S.card P.card + 1) ≤ 2 * (P.subsetSum.card + 1)) (by omega : S.card - P.card ≤ R.card); omega
        · have hvS : V ⊂ S := hV.trans_le (hpart ▸ subset_union_right)
          have hsmall := ih V hvS fun T hT => hzero T (hT.trans hvS.le)
          have hdbl : 2 * V.subsetSum.card ≤ R.subsetSum.card := by
            rw [← hins]; let H := AddSubgroup.closure (V : Set (ZMod m))
            have hsub {y} (hy : y ∈ V.subsetSum) : y ∈ H := by obtain ⟨T, hT, rfl⟩ := mem_subsetSum_iff.1 hy; exact H.sum_mem fun t ht => AddSubgroup.subset_closure (hT ht)
            let B := V.subsetSum.image (x + ·)
            have hB : B ⊆ (insert x V).subsetSum := fun y hy => by
              obtain ⟨z, hz, rfl⟩ := mem_image.1 hy; obtain ⟨T, hT, rfl⟩ := mem_subsetSum_iff.1 hz
              exact mem_subsetSum_iff.2 ⟨insert x T, insert_subset_insert _ hT, sum_insert fun h => hdrop (AddSubgroup.subset_closure (hT h))⟩
            have hd' : Disjoint V.subsetSum B := disjoint_left.2 fun y hy hyB => by
              obtain ⟨z, hz, rfl⟩ := mem_image.1 hyB; exact hdrop (by simpa using H.sub_mem (hsub hy) (hsub hz))
            have hb' := card_le_card (union_subset (subsetSum_mono (subset_insert x V)) hB)
            rwa [card_union_of_disjoint hd', card_image_of_injective _ (add_right_injective x), ← two_mul] at hb'
          have hadd : P.subsetSum.card + R.subsetSum.card ≤ S.subsetSum.card + 1 := by
            rw [← hpart]; let a := ∑ y ∈ P, y; let U := P.subsetSum.erase a; let W := R.subsetSum.image (a + ·)
            have hU : U ⊆ (P ∪ R).subsetSum := (erase_subset _ _).trans (subsetSum_mono subset_union_left)
            have hW : W ⊆ (P ∪ R).subsetSum := fun z hz => by
              obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; obtain ⟨T, hT, rfl⟩ := mem_subsetSum_iff.1 hy
              exact mem_subsetSum_iff.2 ⟨P ∪ T, union_subset_union_right hT, sum_union (hd.mono_right hT)⟩
            have hdis : Disjoint U W := disjoint_left.2 fun z hzU hzW => by
              obtain ⟨hne, hzP⟩ := mem_erase.1 hzU; obtain ⟨W', hW', hsumW⟩ := mem_subsetSum_iff.1 hzP
              obtain ⟨y, hy, hsum⟩ := mem_image.1 hzW; obtain ⟨T, hT, rfl⟩ := mem_subsetSum_iff.1 hy
              have hrem : (P \ W').Nonempty := by by_contra! hempty; exact hne (hsumW.symm.trans (by rw [subset_antisymm hW' (sdiff_eq_empty_iff_subset.1 hempty)]))
              refine hzero ((P \ W') ∪ T) (hpart ▸ union_subset_union sdiff_subset hT) (hrem.mono subset_union_left) ?_
              rw [sum_union (hd.mono sdiff_subset hT)]
              have heq := sum_sdiff hW' (f := id); change (∑ y ∈ P \ W', y) + ∑ y ∈ W', y = a at heq
              rw [← heq, add_right_comm, hsumW] at hsum; exact add_right_cancel (hsum.trans (zero_add z).symm)
            have hUV := card_le_card (union_subset hU hW)
            have hc := card_erase_add_one (mem_subsetSum_iff.2 ⟨P, Subset.rfl, rfl⟩ : a ∈ P.subsetSum)
            rw [card_union_of_disjoint hdis, card_image_of_injective _ (add_right_injective a)] at hUV; change U.card + 1 = _ at hc; omega
          have := card_pos.2 V.subsetSum_nonempty; have := card_pos.2 S.subsetSum_nonempty
          have hnum := numerical S.card P.card (by have := card_pos.2 hr; omega)
          rw [show S.card - P.card - 1 = V.card by omega] at hnum; omega
    exact search S ∅ (by simp) (by simp) (nonempty_iff_ne_empty.2 he) (by simp) (by simp [b, subsetSum])

end OMA.E131

open OMA.E131 Finset Erdos131 in
theorem OMA.solution : type_of% @Erdos131.erdos_131.variants.elrss := fun N => by
  classical
  obtain ⟨A, hAN, hnd, hA⟩ := exists_card_eq_F N
  by_cases hne : A.Nonempty
  · let m := A.max' hne; have hm := mem_Icc.1 (hAN (A.max'_mem hne))
    have hlt {a : ℕ} (ha : a ∈ A.erase m) : a < m := lt_of_le_of_ne (A.le_max' _ (mem_erase.1 ha).2) (mem_erase.1 ha).1
    have hinj : Set.InjOn (fun a : ℕ => (a : ZMod m)) (A.erase m : Set ℕ) := fun a ha b hb hab => by
      simpa only [ZMod.val_natCast_of_lt (hlt ha), ZMod.val_natCast_of_lt (hlt hb)] using congrArg ZMod.val hab
    let R := (A.erase m).image fun a : ℕ => (a : ZMod m)
    have hRcard : R.card + 1 = A.card := by rw [card_image_of_injOn hinj, card_erase_add_one (A.max'_mem hne)]
    have hz : ∀ T ⊆ R, T.Nonempty → ∑ t ∈ T, t ≠ 0 := fun T hT hneT hzero => by
      obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 hT
      rw [sum_image (hinj.mono hS)] at hzero
      exact hnd m (A.max'_mem hne) S hS (by simpa using hneT) ((ZMod.natCast_eq_zero_iff ..).1 (by simpa using hzero))
    let _ : NeZero m := ⟨by omega⟩
    have hb := olson hm.1 R hz
    have hc : R.subsetSum.card ≤ m := by simpa [ZMod.card] using card_le_univ R.subsetSum
    have := card_pos.2 R.subsetSum_nonempty
    have hs : (R.card : ℝ) ^ 2 < 9 * N := by exact_mod_cast ((by omega : R.card ^ 2 < 9 * m).trans_le (Nat.mul_le_mul_left 9 hm.2))
    rw [show (F N : ℝ) = R.card + 1 by exact_mod_cast (hRcard.trans hA).symm]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N), Real.sqrt_nonneg (N : ℝ)]
  · rw [not_nonempty_iff_eq_empty.1 hne] at hA; simp only [card_empty] at hA; rw [← hA, Nat.cast_zero]; positivity
