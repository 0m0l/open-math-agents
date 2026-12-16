import OMAReductions.R_Green39_green_39_R1_H2_R1
import Mathlib

/-!
A uniform upper tail bound for the sumset of a random subset.
For sets whose sumset is close to its largest possible size, almost every
ordered pair gives a sum lost on deleting its first coordinate. In the
reverse direction, an extension can contribute such sums only outside
the old sumset. Counting these incidences in both directions gives a
geometric decay in the density of the family near the square root scale.
-/

open Finset
open scoped Pointwise

namespace SumsetTail

variable {G : Type} [AddCommGroup G] [DecidableEq G]

private def fresh (B : Finset G) (x : G) : Finset G :=
  B.image (fun y => x + y) \ (B + B)

private lemma transposeCount {α β : Type} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter (r a)).card =
      ∑ b ∈ t, (s.filter (fun a => r a b)).card := by
  have h : (∑ a ∈ s, ∑ b ∈ t, if r a b then (1 : ℕ) else 0) =
      ∑ b ∈ t, ∑ a ∈ s, if r a b then (1 : ℕ) else 0 := Finset.sum_comm
  simpa only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] using h

private lemma local_count (A : Finset G) (t : G)
    (ht : t ∈ (A + A) \ A.image (fun x => x + x)) :
    6 ≤ 2 * (A.filter (fun x => t - x ∈ A)).card +
      (A.filter (fun x => t ∈ fresh (A.erase x) x)).card := by
  obtain ⟨ht, hd⟩ := mem_sdiff.mp ht
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp ht
  have hab : a ≠ b := by
    rintro rfl
    exact hd (mem_image_of_mem _ ha)
  let R := A.filter (fun x => a + b - x ∈ A)
  have hsub : ({a, b} : Finset G) ⊆ R := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hxa | hxb
    · subst x
      exact mem_filter.mpr ⟨ha, by rw [add_sub_cancel_left]; exact hb⟩
    · subst x
      exact mem_filter.mpr ⟨hb, by rw [add_sub_cancel_right]; exact ha⟩
  have hc : ({a, b} : Finset G).card = 2 := by simp [hab]
  by_cases hr : 3 ≤ R.card
  · change 6 ≤ 2 * R.card + _
    omega
  have he : ({a, b} : Finset G) = R := eq_of_subset_of_card_le hsub (by omega)
  have huniq (x y : G) (hx : x ∈ A) (hy : y ∈ A) (hxy : x + y = a + b) : x = a ∨ x = b := by
    have hxR : x ∈ R := mem_filter.mpr ⟨hx, by rw [← hxy, add_sub_cancel_left]; exact hy⟩
    rw [← he] at hxR
    simpa using hxR
  have hpair : ({a, b} : Finset G) ⊆ A.filter (fun x => a + b ∈ fresh (A.erase x) x) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hxa | hxb
    · subst x
      refine mem_filter.mpr ⟨ha, mem_sdiff.mpr ⟨mem_image.mpr
        ⟨b, mem_erase.mpr ⟨hab.symm, hb⟩, rfl⟩, ?_⟩⟩
      intro h
      obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp h
      obtain ⟨hua, hu⟩ := mem_erase.mp hu
      obtain ⟨hva, hv⟩ := mem_erase.mp hv
      have hub := (huniq u v hu hv huv).resolve_left hua
      exact hva (add_right_cancel (by rw [hub, add_comm] at huv; exact huv : v + b = a + b))
    · subst x
      refine mem_filter.mpr ⟨hb, mem_sdiff.mpr ⟨mem_image.mpr
        ⟨a, mem_erase.mpr ⟨hab, ha⟩, add_comm _ _⟩, ?_⟩⟩
      intro h
      obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp h
      obtain ⟨hub, hu⟩ := mem_erase.mp hu
      obtain ⟨hvb, hv⟩ := mem_erase.mp hv
      have hua := (huniq u v hu hv huv).resolve_right hub
      exact hvb (add_left_cancel (by rw [hua] at huv; exact huv : a + v = a + b))
  exact le_trans (by rw [hc] : 6 ≤ 2 * ({a,b} : Finset G).card + ({a,b} : Finset G).card)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card hsub)) (card_le_card hpair))

private lemma deletion (A : Finset G) :
    6 * (A + A).card ≤ 6 * A.card + 2 * (A.card * A.card) +
      ∑ x ∈ A, (fresh (A.erase x) x).card := by
  let D := A.image (fun x => x + x)
  let S := (A + A) \ D
  have hD : (A + A).card ≤ S.card + A.card := by
    have hun : A + A ⊆ S ∪ D := by
      intro t ht
      by_cases h : t ∈ D
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,h⟩)
    exact (card_le_card hun).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  have hR : (∑ t ∈ S, (A.filter (fun x => t - x ∈ A)).card) ≤ A.card * A.card := by
    rw [transposeCount S A (fun t x => t - x ∈ A)]
    calc
      _ ≤ ∑ _x ∈ A, A.card := by
        refine sum_le_sum fun x _ => ?_
        refine (card_le_card (t := A.image (fun y => y + x)) ?_).trans card_image_le
        intro t ht
        exact mem_image.mpr ⟨t - x, (mem_filter.mp ht).2, sub_add_cancel _ _⟩
      _ = _ := by simp
  have hU : (∑ t ∈ S, (A.filter (fun x => t ∈ fresh (A.erase x) x)).card) ≤
      ∑ x ∈ A, (fresh (A.erase x) x).card := by
    rw [transposeCount S A (fun t x => t ∈ fresh (A.erase x) x)]
    exact sum_le_sum fun x _ => card_le_card fun t ht => (mem_filter.mp ht).2
  have h := Finset.sum_le_sum (s := S) (fun t ht => local_count A t ht)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul] at h
  omega

variable [Fintype G]

private lemma extension (B : Finset G) :
    (∑ x : G, (fresh B x).card) ≤ (Fintype.card G - (B + B).card) * B.card := by
  let T := (univ : Finset G) \ (B + B)
  have ht : T.card = Fintype.card G - (B+B).card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  calc
    _ = ∑ x : G, (T.filter (fun t => t ∈ fresh B x)).card := by
      refine sum_congr rfl fun x _ => congrArg Finset.card ?_
      exact Finset.Subset.antisymm (fun t ht => mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp ht).2⟩, ht⟩)
        (fun t ht => (mem_filter.mp ht).2)
    _ = ∑ t ∈ T, (univ.filter (fun x => t ∈ fresh B x)).card :=
      transposeCount univ T (fun x t => t ∈ fresh B x)
    _ ≤ ∑ _t ∈ T, B.card := by
      refine sum_le_sum fun t _ => ?_
      refine (card_le_card (t := B.image (fun y => t - y)) ?_).trans card_image_le
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_sdiff.mp (mem_filter.mp hx).2).1
      exact mem_image.mpr ⟨y, hy, add_sub_cancel_right _ _⟩
    _ = _ := by simp [ht]

private def good (k n : ℕ) : Finset (Finset G) :=
  (powersetCard n univ).filter (fun A => n * (n + 1) ≤ 2 * (A + A).card + k)

private lemma mem_good {A : Finset G} {k n : ℕ} :
    A ∈ good k n ↔ A.card = n ∧ n * (n + 1) ≤ 2 * (A + A).card + k := by
  simp [good, mem_powersetCard]

private lemma hereditary {A : Finset G} {k n : ℕ} (h : A ∈ good k (n+1))
    {x : G} (hx : x ∈ A) : A.erase x ∈ good k n := by
  obtain ⟨hc,hs⟩ := mem_good.mp h
  refine mem_good.mpr ⟨by rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel], ?_⟩
  have hsub : A + A ⊆ (A.erase x + A.erase x) ∪ A.image (fun y => x + y) := by
    intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp ht
    by_cases hax : a = x
    · subst a
      exact mem_union_right _ (mem_image_of_mem _ hb)
    by_cases hbx : b = x
    · subst b
      exact mem_union_right _ (mem_image.mpr ⟨a, ha, add_comm _ _⟩)
    exact mem_union_left _ (add_mem_add (mem_erase.mpr ⟨hax,ha⟩) (mem_erase.mpr ⟨hbx,hb⟩))
  have hc' : (A + A).card ≤ (A.erase x + A.erase x).card + A.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  linarith only [hs, hc, hc']

private lemma compare_counts (k n : ℕ) :
    (∑ A ∈ good (G := G) k (n+1), ∑ x ∈ A, (fresh (A.erase x) x).card) ≤
      ∑ B ∈ good (G := G) k n, ∑ x : G, (fresh B x).card := by
  let L : Finset (Sigma (fun _ : Finset G => Sigma (fun _ : G => G))) :=
    (good k (n+1)).sigma fun A => A.sigma fun x => fresh (A.erase x) x
  let R : Finset (Sigma (fun _ : Finset G => Sigma (fun _ : G => G))) :=
    (good k n).sigma fun B => univ.sigma fun x => fresh B x
  suffices h : L.card ≤ R.card by simpa only [L, R, card_sigma] using h
  refine card_le_card_of_injOn (fun z => ⟨z.1.erase z.2.1, z.2⟩) ?_ ?_
  · rintro ⟨A, x, t⟩ hz
    obtain ⟨ha, hxt⟩ := mem_sigma.mp hz
    obtain ⟨hx, ht⟩ := mem_sigma.mp hxt
    exact mem_sigma.mpr ⟨hereditary ha hx, mem_sigma.mpr ⟨mem_univ _, ht⟩⟩
  · rintro ⟨A, x, t⟩ ha ⟨B, y, u⟩ hb he
    have hx : x ∈ A := (mem_sigma.mp (mem_sigma.mp ha).2).1
    have hy : y ∈ B := (mem_sigma.mp (mem_sigma.mp hb).2).1
    have hxy : x = y := congrArg (fun z : Sigma (fun _ : Finset G => Sigma (fun _ : G => G)) => z.2.1) he
    have htu : t = u := congrArg (fun z : Sigma (fun _ : Finset G => Sigma (fun _ : G => G)) => z.2.2) he
    subst y u
    have her : A.erase x = B.erase x := congrArg Sigma.fst he
    have hAB : A = B := by
      simpa only [insert_erase hx, insert_erase hy] using congrArg (insert x) her
    rw [hAB]

private lemma contract {k n p : ℕ} (hp : Fintype.card G = p)
    (hn : 100 ≤ n) (hk : k ≤ 2*n) (hnp : 40*n ≤ p)
    (hsq : 9*p ≤ 10*(n*n)) :
    3 * (n+1) * (good (G := G) k (n+1)).card ≤
      2 * (p-n) * (good (G := G) k n).card := by
  let U := good (G := G) k (n+1)
  let V := good (G := G) k n
  have hlo (A : Finset G) (ha : A ∈ U) :
      9 * ((n+1)*(n+1)) ≤ 10 * ∑ x ∈ A, (fresh (A.erase x) x).card := by
    obtain ⟨hc, hs⟩ := mem_good.mp ha
    have hd := deletion A
    rw [hc] at hd
    linarith only [hn, hk, hs, hd, Nat.mul_le_mul_right n hn]
  have hhi (B : Finset G) (hb : B ∈ V) :
      10 * (∑ x : G, (fresh B x).card) ≤ 6 * (p-n) * (n+1) := by
    obtain ⟨hc, hs⟩ := mem_good.mp hb
    have he := extension B
    rw [hp, hc] at he
    have hcB : (B+B).card ≤ p := (card_le_univ _).trans_eq hp
    have hh : 10 * (p - (B+B).card) ≤ 6 * (p-n) := by
      linarith only [hs, hk, hnp, hsq, Nat.sub_add_cancel hcB,
        Nat.sub_add_cancel (show n ≤ p by omega)]
    calc
      _ ≤ 10 * ((p - (B+B).card) * n) := Nat.mul_le_mul_left _ he
      _ = 10 * (p - (B+B).card) * n := by ring
      _ ≤ _ := Nat.mul_le_mul hh (Nat.le_succ _)
  have hi : U.card * (9 * ((n+1)*(n+1))) ≤ V.card * (6 * (p-n) * (n+1)) := by
    calc
      _ = ∑ _A ∈ U, 9 * ((n+1)*(n+1)) := by simp
      _ ≤ ∑ A ∈ U, 10 * ∑ x ∈ A, (fresh (A.erase x) x).card := sum_le_sum hlo
      _ ≤ ∑ B ∈ V, 10 * ∑ x : G, (fresh B x).card := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ (compare_counts k n)
      _ ≤ ∑ _B ∈ V, 6 * (p-n) * (n+1) := sum_le_sum hhi
      _ = _ := by simp
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 3 * (n+1))
  change 3 * (n+1) * (3 * (n+1) * U.card) ≤ 3 * (n+1) * (2 * (p-n) * V.card)
  linarith only [hi]

private lemma layer_sizes (n p : ℕ) :
    (p-n) * p.choose n ≤ (n+1) * p.choose (n+1) := by
  let S : Finset (Finset (Fin p)) := powersetCard n univ
  let T : Finset (Finset (Fin p)) := powersetCard (n+1) univ
  let L : Finset (Sigma (fun _ : Finset (Fin p) => Fin p)) := S.sigma fun A => univ \ A
  let R : Finset (Sigma (fun _ : Finset (Fin p) => Fin p)) := T.sigma fun A => A
  have h : L.card ≤ R.card := by
    refine card_le_card_of_injOn (fun z => ⟨insert z.2 z.1, z.2⟩) ?_ ?_
    · rintro ⟨A, x⟩ ha
      obtain ⟨hs,hx⟩ : A ∈ S ∧ x ∈ univ \ A := mem_sigma.mp ha
      refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self _ _⟩
      exact (card_insert_of_notMem (mem_sdiff.mp hx).2).trans
        (congrArg (· + 1) (mem_powersetCard.mp hs).2)
    · rintro ⟨A,x⟩ ha ⟨B,y⟩ hb he
      have hx : x ∉ A := (mem_sdiff.mp (mem_sigma.mp ha).2).2
      have hy : y ∉ B := (mem_sdiff.mp (mem_sigma.mp hb).2).2
      have hxy : x = y := congrArg (fun z : Sigma (fun _ : Finset (Fin p) => Fin p) => z.2) he
      subst y
      have hi : insert x A = insert x B := congrArg Sigma.fst he
      have hab : A = B := by simpa [hx,hy] using congrArg (fun C => Finset.erase C x) hi
      rw [hab]
  have hl : L.card = (p-n) * p.choose n := by
    unfold L
    rw [card_sigma]
    calc
      _ = ∑ _A ∈ S, (p-n) := by
        refine sum_congr rfl fun A ha => ?_
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          (mem_powersetCard.mp ha).2]
      _ = _ := by
        unfold S
        rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, Nat.mul_comm]
  have hr : R.card = (n+1) * p.choose (n+1) := by
    unfold R
    rw [card_sigma]
    calc
      _ = ∑ _A ∈ T, (n+1) :=
        sum_congr rfl fun A ha => (mem_powersetCard.mp ha).2
      _ = _ := by
        unfold T
        rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, Nat.mul_comm]
  rwa [hl, hr] at h

/-- Each deletion step in the last one percent of layers reduces the
upper bound for the density by a factor of two thirds. -/
private lemma iterate_bound {p k : ℕ} (hp : Fintype.card G = p)
    (hl : k*k ≤ p) (hu : p < (k+1)*(k+1)) (j n : ℕ)
    (hn : n ≤ k) (hbase : 100 ≤ n) (hroom : 99*(k+1) + 100*j ≤ 100*n) :
    3^j * (good (G := G) k n).card ≤ 2^j * p.choose n := by
  induction j generalizing n with
  | zero =>
    have hs : (good (G := G) k n).card ≤ p.choose n := by
      unfold good
      apply (card_filter_le _ _).trans
      rw [card_powersetCard, card_univ, hp]
    simpa only [pow_zero, one_mul] using hs
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn' : 100 ≤ n := by omega
      have hprev := ih n (by omega) hn' (by omega)
      have hnp : 40*n ≤ p := by
        linarith only [hl, hn', Nat.mul_le_mul_right n hn', Nat.mul_le_mul hn hn]
      have hsq : 9*p ≤ 10*(n*n) := by
        have hr : 99 * (k+1) ≤ 100 * n := by omega
        linarith only [hu, Nat.mul_le_mul hr hr, Nat.zero_le p]
      have hc := contract hp hn' (show k ≤ 2*n by omega) hnp hsq
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < n+1)
      calc
        _ = 3^j * (3 * (n+1) * (good (G := G) k (n+1)).card) := by ring
        _ ≤ 3^j * (2 * (p-n) * (good (G := G) k n).card) := Nat.mul_le_mul_left _ hc
        _ = 2 * (p-n) * (3^j * (good (G := G) k n).card) := by ring
        _ ≤ 2 * (p-n) * (2^j * p.choose n) := Nat.mul_le_mul_left _ hprev
        _ = 2^(j+1) * ((p-n) * p.choose n) := by ring
        _ ≤ 2^(j+1) * ((n+1) * p.choose (n+1)) :=
          Nat.mul_le_mul_left _ (layer_sizes n p)
        _ = _ := by ring

/-- The proportion of square-root sized sets whose sumset has more than
half the ambient cardinality is at most (2/3)^j for p ≥ (100j+100)^2. -/
theorem geometric_tail {p : ℕ} (hp : Fintype.card G = p) (j : ℕ)
    (h : (100*j + 100)^2 ≤ p) :
    3^j * ((powersetCard (Nat.sqrt p) (univ : Finset G)).filter
      (fun A => p < 2 * (A+A).card)).card ≤ 2^j * p.choose (Nat.sqrt p) := by
  let k := Nat.sqrt p
  have hk : 100*j + 100 ≤ k := Nat.le_sqrt.mpr (by simpa [pow_two] using h)
  have hl : k*k ≤ p := Nat.sqrt_le p
  have hu : p < (k+1)*(k+1) := Nat.lt_succ_sqrt p
  have hi := iterate_bound hp hl hu j k le_rfl (by omega) (by omega)
  have hsub : (powersetCard k (univ : Finset G)).filter
      (fun A => p < 2 * (A+A).card) ⊆ good k k := by
    intro A ha
    obtain ⟨hs, ht⟩ := mem_filter.mp ha
    exact mem_good.mpr ⟨(mem_powersetCard.mp hs).2, by linarith only [hl, ht]⟩
  exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans hi

private lemma ratio_bound (m : ℕ) : (m+1) * 2^(2*m) ≤ 3^(2*m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc
      _ = (4*(m+2)) * 2^(2*m) := by rw [show 2 * (m + 1) = 2*m + 2 by ring, pow_add]; ring
      _ ≤ (9*(m+1)) * 2^(2*m) := Nat.mul_le_mul_right _ (by omega)
      _ = 9 * ((m+1) * 2^(2*m)) := by ring
      _ ≤ 9 * 3^(2*m) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [show 2 * (m + 1) = 2*m + 2 by ring, pow_add]; ring

theorem tail {p : ℕ} (hp : Fintype.card G = p) (m : ℕ)
    (h : (200*m + 100)^2 ≤ p) :
    m * ((powersetCard (Nat.sqrt p) (univ : Finset G)).filter
      (fun A => p < 2 * (A+A).card)).card ≤ p.choose (Nat.sqrt p) := by
  have ht := geometric_tail hp (2*m) (by rwa [show 100*(2*m) = 200*m by ring])
  have hm : 2^(2*m) * m ≤ 3^(2*m) := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans (ratio_bound m)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (2:ℕ)^(2*m) by positivity)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hm).trans ht

end SumsetTail

theorem OMA.solution : OMA.R_Green39_green_39_R1_H2_R1.H2 := by
  intro m _
  refine ⟨(200*m + 100)^2, ?_⟩
  intro p hp h
  have : NeZero p := ⟨hp.ne_zero⟩
  refine le_trans ?_ (SumsetTail.tail (ZMod.card p) m h)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro A ha
  obtain ⟨hs, ht, _⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hs, ht⟩
