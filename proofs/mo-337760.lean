import OMAStatements.S_mo_337760
import Mathlib

open scoped BigOperators
open OMA.S_mo_337760

namespace Mo337760

open Finset

private theorem mem_difference {n : ℕ} (A : Finset (ZMod n)) (x : ZMod n) :
    x ∈ differenceSet A ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = x := by
  simp [differenceSet, Finset.mem_image, Prod.exists, and_assoc]

private theorem mem_succ_sum {n : ℕ} (A : Finset (ZMod n)) (r : ℕ) (x : ZMod n) :
    x ∈ sumPower A (r + 1) ↔ ∃ a ∈ sumPower A r, ∃ b ∈ A, a + b = x := by
  simp [sumPower, Finset.mem_image, Prod.exists, and_assoc]

private theorem sum_tuple {n : ℕ} (A : Finset (ZMod n)) (r : ℕ) (x : ZMod n) :
    x ∈ sumPower A r ↔
      ∃ a : Fin r → ZMod n, (∀ i, a i ∈ A) ∧ (∑ i, a i) = x := by
  induction r generalizing x with
  | zero => simp [sumPower, eq_comm]
  | succ r ih =>
    rw [mem_succ_sum]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (ih y).mp hy
      refine ⟨Fin.snoc a z, ?_, by simp [Fin.sum_univ_castSucc]⟩
      exact Fin.lastCases (by simpa using hz) (fun i => by simpa using ha i)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (ih _).mpr ⟨fun i => a i.castSucc, fun i => ha _, rfl⟩,
        a (Fin.last r), ha _, (Fin.sum_univ_castSucc a).symm⟩

/-- Two periods of the representatives of `A`, each thickened to blocks of width `t`. -/
private def blocks {n : ℕ} (A : Finset (ZMod n)) (t q : ℕ) : Finset (ZMod q) :=
  ((A ×ˢ range 2) ×ˢ range t).image
    (fun p => (t * (p.1.1.val + n * p.1.2) + p.2 : ℕ))

private theorem mem_blocks {n : ℕ} (A : Finset (ZMod n)) (t q : ℕ) (x : ZMod q) :
    x ∈ blocks A t q ↔ ∃ a ∈ A, ∃ k < 2, ∃ b < t,
      ((t * (a.val + n * k) + b : ℕ) : ZMod q) = x := by
  simp [blocks, Prod.exists, and_assoc]

private theorem blocks_difference {n q t : ℕ} [NeZero n] [NeZero q] (ht : 0 < t)
    (hq : q ≤ t * n) {A : Finset (ZMod n)} (hA : ∀ x, x ∈ differenceSet A) :
    ∀ x, x ∈ differenceSet (blocks A t q) := by
  intro x
  let d := x.val / t
  let b := x.val % t
  have hd : d < n := (Nat.div_lt_iff_lt_mul ht).2 (by
    rw [Nat.mul_comm]
    exact (ZMod.val_lt x).trans_le hq)
  have hb : b < t := Nat.mod_lt _ ht
  have hx : t * d + b = x.val := by
    simpa [d, b, Nat.add_comm] using Nat.mod_add_div x.val t
  obtain ⟨a, ha, c, hc, hac⟩ := (mem_difference A _).1 (hA (d : ZMod n))
  have hm : (c.val + d) % n = a.val := by
    have e : ((c.val + d : ℕ) : ZMod n) = (a.val : ZMod n) := by
      push_cast
      simpa only [ZMod.natCast_zmod_val] using (add_comm _ _).trans (sub_eq_iff_eq_add.mp hac).symm
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ZMod.val_lt a)] at e
    exact e
  let k := (c.val + d) / n
  have hk : k < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).2 (by
    have := ZMod.val_lt c
    omega)
  have hval : a.val + n * k = c.val + d := by
    rw [← hm]
    exact Nat.mod_add_div _ _
  apply (mem_difference _ _).2
  refine ⟨_, (mem_blocks A t q _).2 ⟨a, ha, k, hk, b, hb, rfl⟩,
    _, (mem_blocks A t q _).2 ⟨c, hc, 0, by decide, 0, ht, rfl⟩, ?_⟩
  rw [hval]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.cast_add]
  apply sub_eq_iff_eq_add.mpr
  rw [← ZMod.natCast_zmod_val x, ← hx]
  push_cast
  ring

private theorem blocks_sum_bound {n q t : ℕ} [NeZero n] (A : Finset (ZMod n)) (r : ℕ) :
    (sumPower (blocks A t q) r).card ≤
      (sumPower A r).card * (2 * r + 1) * (r * t + 1) := by
  let B : Finset (ZMod q) :=
    ((sumPower A r ×ˢ range (2 * r + 1)) ×ˢ range (r * t + 1)).image
      (fun p => (t * (p.1.1.val + n * p.1.2) + p.2 : ℕ))
  calc
    _ ≤ B.card := card_le_card ?_
    _ ≤ _ := (Finset.card_image_le (s := ((sumPower A r ×ˢ range (2 * r + 1)) ×ˢ
      range (r * t + 1)))).trans_eq (by simp)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (sum_tuple _ _ _).1 hx
    have data := fun i => (mem_blocks A t q (a i)).1 (ha i)
    choose c hc k hk b hb he using data
    let s := ∑ i, ((c i).val + n * k i)
    let z : ZMod n := (s : ZMod n)
    have hz : z ∈ sumPower A r := by
      apply (sum_tuple _ _ _).2
      refine ⟨c, hc, ?_⟩
      simp [z, s, Nat.cast_sum, Nat.cast_add, Nat.cast_mul]
    have hval : z.val + n * (s / n) = s := by
      rw [show z.val = s % n from ZMod.val_natCast _ _]
      exact Nat.mod_add_div _ _
    have hs : s ≤ 2 * r * n := by
      calc
        s ≤ ∑ _i : Fin r, 2 * n := sum_le_sum fun i _ => by
          have hv := ZMod.val_lt (c i)
          have hm := Nat.mul_le_mul_left n (show k i ≤ 1 by have := hk i; omega)
          omega
        _ = _ := by simp; ac_rfl
    have hsn : s / n < 2 * r + 1 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).2 (by nlinarith [NeZero.pos n])
    have hbt : (∑ i, b i) < r * t + 1 := by
      have hh : (∑ i, b i) ≤ ∑ _i : Fin r, t := sum_le_sum fun i _ => (hb i).le
      simpa using Nat.lt_succ_of_le hh
    apply mem_image.mpr
    refine ⟨((z, s / n), ∑ i, b i), by simp [hz, hsn, hbt], ?_⟩
    dsimp only
    rw [hval]
    simp only [s, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    exact sum_congr rfl fun i _ => he i

open scoped Classical

noncomputable section

private def flag {G : Type*} [Zero G] (x : G) (b : Bool) : G :=
  if b then x else 0

private abbrev Pattern (G : Type*) (r : ℕ) := Fin r → G × Bool

/-- The level of a pattern counts the distinct arguments of `f` in its sum. -/
private def support {G : Type*} [DecidableEq G] {r : ℕ} (a : Pattern G r) : Finset G :=
  univ.image fun i => (a i).1

private def patternSum {G : Type*} [AddCommMonoid G] {r : ℕ} (f : G → G)
    (a : Pattern G r) : G :=
  ∑ i, (f (a i).1 + flag (a i).1 (a i).2)

private def levelSums {G : Type*} [Fintype G] [DecidableEq G] [AddCommMonoid G] {r : ℕ}
    (f : G → G) (l : ℕ) : Finset G :=
  (univ.filter fun a : Pattern G r => (support a).card ≤ l).image (patternSum f)

private theorem mem_levels {G : Type*} [Fintype G] [DecidableEq G] [AddCommMonoid G] {r l : ℕ}
    {f : G → G} {y : G} :
    y ∈ levelSums (r := r) f l ↔ ∃ a : Pattern G r,
      (support a).card ≤ l ∧ patternSum f a = y := by
  simp [levelSums]

private theorem large_primes (I : Type*) [Fintype I] (L : ℕ) :
    ∃ p : I → ℕ, Function.Injective p ∧ ∀ i, L < p i ∧ (p i).Prime := by
  let S : Set ℕ := {p | L < p ∧ p.Prime}
  have hS : S.Infinite := Set.infinite_of_not_bddAbove (by
    rintro ⟨b, hb⟩
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max b L + 1)
    have hbp := hb (show p ∈ S from ⟨by omega, hprime⟩)
    exact (not_lt_of_ge hbp) ((le_max_left b L).trans_lt (by omega)))
  let : Infinite S := hS.to_subtype
  let e : I ↪ S :=
    (Fintype.equivFin I).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding S))
  exact ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h), fun i => (e i).property⟩

private noncomputable def crtFamily {I : Type*} [Fintype I] (p : I → ℕ)
    (pp : ∀ i, (p i).Prime) (hp : Function.Injective p) :
    ZMod (∏ i, p i) ≃+* (∀ i, ZMod (p i)) := by
  letI (i : I) : NeZero (p i) := ⟨(pp i).ne_zero⟩
  letI : CharP (∀ i, ZMod (p i)) (∏ i, p i) := ⟨fun k => by
    simp only [funext_iff, Pi.natCast_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff]
    refine ⟨fun h => Fintype.prod_dvd_of_isRelPrime ?_ h,
      fun h i => (Finset.dvd_prod_of_mem p (mem_univ i)).trans h⟩
    intro i j hij
    exact Nat.coprime_iff_isRelPrime.mp ((pp i).coprime_iff_not_dvd.mpr
      fun h => hij (hp ((Nat.prime_dvd_prime_iff_eq (pp i) (pp j)).mp h)))⟩
  exact ZMod.ringEquiv _ (by simp [Fintype.card_pi, ZMod.card])

private theorem support_map {G H : Type*} [DecidableEq G] [DecidableEq H] {r : ℕ} (g : G → H) (a : Pattern G r) :
    support (fun i => (g (a i).1, (a i).2)) = (support a).image g := by
  simp [support, image_image, Function.comp_def]

private theorem levels_equiv {G H : Type*} [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] [AddCommMonoid G] [AddCommMonoid H] {r : ℕ} (l : ℕ)
    (e : G ≃+ H) (f : H → H) :
    (levelSums (r := r) (fun x => e.symm (f (e x))) l).card ≤
      (levelSums (r := r) f l).card := by
  refine card_le_card_of_injOn e ?_ e.injective.injOn
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_levels.mp hx
  refine mem_levels.mpr ⟨fun i => (e (a i).1, (a i).2), ?_, ?_⟩
  · rw [support_map]
    exact card_image_le.trans ha
  · simp [patternSum, map_sum, flag, apply_ite]

private def fiber {G : Type*} {r : ℕ} (a : Pattern G r) (x : G) : Finset (Fin r) :=
  univ.filter fun i => (a i).1 = x

/-- In its assigned coordinate, each argument contributes a correction that cancels its fiber. -/
private noncomputable def correction {G : Type*} {r p : ℕ}
    [Fact (Nat.Prime p)] (a : Pattern G r) (x : G) (z : ZMod p) : ZMod p :=
  -(∑ i ∈ fiber a x, flag z (a i).2) / ((fiber a x).card : ZMod p)

private theorem correction_sum {G : Type*} [Fintype G] {r p : ℕ}
    [Fact (Nat.Prime p)] (hr : r < p) (a : Pattern G r) (z : Fin r → ZMod p)
    (hz : ∀ i j, (a i).1 = (a j).1 → z i = z j) :
    (∑ i, (correction a (a i).1 (z i) + flag (z i) (a i).2)) = 0 := by
  rw [← Finset.sum_fiberwise univ (fun i => (a i).1)]
  apply Finset.sum_eq_zero
  intro x _
  change (∑ i ∈ fiber a x, (correction a (a i).1 (z i) + flag (z i) (a i).2)) = 0
  by_cases he : (fiber a x).Nonempty
  · obtain ⟨j, hj⟩ := he
    have hj' : (a j).1 = x := (mem_filter.mp hj).2
    have hconst : ∀ i ∈ fiber a x, (a i).1 = x ∧ z i = z j := fun i hi =>
      ⟨(mem_filter.mp hi).2, hz i j ((mem_filter.mp hi).2.trans hj'.symm)⟩
    calc
      _ = ∑ i ∈ fiber a x, (correction a x (z j) + flag (z j) (a i).2) := by
        apply sum_congr rfl
        intro i hi
        rw [(hconst i hi).1, (hconst i hi).2]
      _ = 0 := by
        have hcard : (fiber a x).card < p :=
          (card_le_univ _).trans_lt (by simpa using hr)
        have hn : ((fiber a x).card : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact fun hd => (not_le_of_gt hcard) (Nat.le_of_dvd (card_pos.mpr ⟨j, hj⟩) hd)
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, correction, mul_comm,
          div_mul_cancel₀ _ hn, neg_add_cancel]
  · simp [not_nonempty_iff_eq_empty.mp he]

private theorem slice_card {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
    [∀ i, NeZero (p i)] (i : I) :
    (univ.filter fun x : (∀ j, ZMod (p j)) => x i = 0).card * p i =
      Fintype.card (∀ j, ZMod (p j)) := by
  have hh := Fintype.card_filter_piFinset_eq_of_mem
    (fun j => (univ : Finset (ZMod (p j)))) i (mem_univ (0 : ZMod (p i)))
  have he : (univ.filter fun x : (∀ j, ZMod (p j)) => x i = 0).card =
      ∏ j ∈ univ.erase i, p j := by
    rw [← Fintype.piFinset_univ]
    simp only [card_univ, ZMod.card] at hh
    convert hh using 2
  rw [he, Fintype.card_pi]
  simp only [ZMod.card]
  exact prod_erase_mul _ _ (mem_univ i)

private theorem zero_union_card {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → ℕ)
    [∀ i, NeZero (p i)] (K : ℕ) (hp : ∀ i, K * Fintype.card I ≤ p i) :
    K * (univ.biUnion fun i => univ.filter fun y : (∀ j, ZMod (p j)) => y i = 0).card ≤
      Fintype.card (∀ j, ZMod (p j)) := by
  let C := Fintype.card I
  let N := Fintype.card (∀ j, ZMod (p j))
  let slice (i : I) := univ.filter fun y : (∀ j, ZMod (p j)) => y i = 0
  have hs (i : I) : K * (slice i).card ≤ N / C := by
    apply (Nat.le_div_iff_mul_le Fintype.card_pos).2
    calc
      K * (slice i).card * C = (slice i).card * (K * C) := by ac_rfl
      _ ≤ (slice i).card * p i := Nat.mul_le_mul_left _ (hp i)
      _ = N := slice_card p i
  calc
    _ ≤ K * (∑ i, (slice i).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, (K * (slice i).card) := Finset.mul_sum ..
    _ ≤ ∑ _i : I, N / C := sum_le_sum fun i _ => hs i
    _ = C * (N / C) := by simp [C]
    _ ≤ N := Nat.mul_div_le _ _

set_option maxHeartbeats 1500000 in
/-- The extra coordinates handle patterns whose level is preserved under projection. -/
private theorem extend_level {n r l K : ℕ} [NeZero n]
    (f : ZMod n → ZMod n) (hf : 2 * K * (levelSums (r := r) f l).card < n) :
    ∃ m : ℕ, ∃ _ : NeZero m, ∃ f' : ZMod m → ZMod m,
      K * (levelSums (r := r) f' (l + 1)).card < m := by
  let G := ZMod n
  let I := Pattern G r
  let C := Fintype.card I
  let : Nonempty I := ⟨fun _ => (0, false)⟩
  obtain ⟨p, hp, hprime⟩ := large_primes I (max n (max r (2 * K * C)))
  have hpgt (i : I) := (hprime i).1
  let (i : I) : Fact ((p i).Prime) := ⟨(hprime i).2⟩
  let (i : I) : NeZero (p i) := ⟨(hprime i).2.ne_zero⟩
  let H := ∀ i, ZMod (p i)
  let N := ∏ i, p i
  have hN : 0 < N := Finset.prod_pos fun i _ => (hprime i).2.pos
  have hcardH : Fintype.card H = N := by simp [H, N, Fintype.card_pi, ZMod.card]
  let e : ZMod (n * N) ≃+* G × H :=
    (ZMod.chineseRemainder (show n.Coprime N from
      Nat.Coprime.prod_right fun i _ =>
        ((hprime i).2.coprime_iff_not_dvd.mpr fun h =>
          (not_le_of_gt ((le_max_left _ _).trans_lt (hpgt i)))
            (Nat.le_of_dvd (NeZero.pos n) h)).symm)).trans
      (RingEquiv.prodCongr (RingEquiv.refl G) (crtFamily p (fun i => (hprime i).2) hp))
  let F : G × H → G × H := fun x => (f x.1, fun i => correction i x.1 (x.2 i))
  let slice (i : I) : Finset H := univ.filter fun y => y i = 0
  let bad : Finset H := univ.biUnion slice
  have hbad : 2 * K * bad.card ≤ N :=
    (zero_union_card p (2 * K) (fun i =>
      ((le_max_right r (2 * K * C)).trans (le_max_right n _)).trans (hpgt i).le)).trans_eq hcardH
  let B : Finset (G × H) :=
    (levelSums (r := r) f l ×ˢ univ) ∪ ((univ : Finset G) ×ˢ bad)
  have hsub : levelSums (r := r) F (l + 1) ⊆ B := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_levels.mp hy
    let i : I := fun j => ((a j).1.1, (a j).2)
    have hproj : support i = (support a).image Prod.fst := support_map _ _
    have hfsts : (patternSum F a).1 = patternSum f i := by
      change (AddMonoidHom.fst G H) (patternSum F a) = _
      simp [patternSum, F, i, map_sum, flag, apply_ite]
    apply mem_union.mpr
    by_cases h : (support i).card ≤ l
    · exact Or.inl (mem_product.mpr ⟨mem_levels.mpr ⟨i, h, hfsts.symm⟩, mem_univ _⟩)
    · apply Or.inr
      refine mem_product.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩⟩
      have hcard : ((support a).image Prod.fst).card = (support a).card := by
        rw [hproj] at h
        have hle := card_image_le (s := support a) (f := Prod.fst)
        omega
      have hinj := card_image_iff.mp hcard
      have hz (j k : Fin r) (hj : (i j).1 = (i k).1) :
          (a j).1.2 i = (a k).1.2 i := by
        have hh : (a j).1 = (a k).1 := hinj
          (mem_image_of_mem _ (mem_univ j)) (mem_image_of_mem _ (mem_univ k)) hj
        rw [hh]
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change (Pi.evalAddMonoidHom (fun j => ZMod (p j)) i).comp (AddMonoidHom.snd G H) (patternSum F a) = 0
      rw [patternSum, map_sum]
      convert correction_sum (p := p i) (r := r)
        (((le_max_left r (2 * K * C)).trans (le_max_right n _)).trans_lt (hpgt i)) i
        (fun j => (a j).1.2 i) hz using 1
      apply sum_congr rfl
      intro j _
      cases (a j).2 <;> rfl
  have hB : K * B.card < n * N := by
    have hle : B.card ≤ (levelSums (r := r) f l).card * N + n * bad.card := by
      simpa only [B, card_product, card_univ, hcardH, G, ZMod.card] using
        (card_union_le (levelSums (r := r) f l ×ˢ (univ : Finset H))
          ((univ : Finset G) ×ˢ bad))
    have hlt : 2 * K * (levelSums (r := r) f l).card * N < n * N :=
      Nat.mul_lt_mul_of_pos_right hf hN
    have hb : n * (2 * K * bad.card) ≤ n * N := Nat.mul_le_mul_left n hbad
    have hall := Nat.mul_le_mul_left (2 * K) hle
    rw [Nat.mul_add, ← Nat.mul_assoc] at hall
    rw [show 2 * K * (n * bad.card) = n * (2 * K * bad.card) by ac_rfl] at hall
    have eq : 2 * K * B.card = 2 * (K * B.card) := by ac_rfl
    omega
  let : NeZero (n * N) := ⟨Nat.mul_ne_zero (NeZero.ne n) hN.ne'⟩
  exact ⟨n * N, inferInstance, fun x => e.symm (F (e x)),
    (Nat.mul_le_mul_left K ((levels_equiv (l + 1) e.toAddEquiv F).trans
      (card_le_card hsub))).trans_lt hB⟩

private theorem sparse_levels {r : ℕ} (hr : 0 < r) (l : ℕ) :
    ∀ K : ℕ, 0 < K → ∃ n : ℕ, ∃ _ : NeZero n, ∃ f : ZMod n → ZMod n,
      K * (levelSums (r := r) f l).card < n := by
  induction l with
  | zero =>
    intro K _
    refine ⟨1, inferInstance, fun _ => 0, ?_⟩
    have he : levelSums (r := r) (fun _ : ZMod 1 => 0) 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨a, ha, _⟩ := mem_levels.mp hy
      have hs : (support a).Nonempty := by
        refine ⟨(a ⟨0, hr⟩).1, ?_⟩
        simp only [support, mem_image, mem_univ, true_and]
        exact ⟨⟨0, hr⟩, rfl⟩
      have := hs.card_pos
      omega
    simp [he]
  | succ l ih =>
    intro K hK
    obtain ⟨n, hn, f, hf⟩ := ih (2 * K) (by omega)
    exact extend_level f hf

private theorem sparse_difference {r : ℕ} (hr : 0 < r) {K : ℕ} (hK : 0 < K) :
    ∃ n : ℕ, ∃ _ : NeZero n, ∃ A : Finset (ZMod n),
      (∀ x, x ∈ differenceSet A) ∧ K * (sumPower A r).card < n := by
  obtain ⟨n, hn, f, hf⟩ := sparse_levels hr r K hK
  let A : Finset (ZMod n) :=
    univ.image fun x : ZMod n × Bool => f x.1 + flag x.1 x.2
  refine ⟨n, hn, A, ?_, (Nat.mul_le_mul_left K (card_le_card ?_)).trans_lt hf⟩
  · intro x
    apply (mem_difference A x).2
    exact ⟨_, mem_image_of_mem _ (mem_univ (x, true)), _,
      mem_image_of_mem _ (mem_univ (x, false)), by simp [flag]⟩
  · intro y hy
    obtain ⟨a, ha, hy⟩ := (sum_tuple A r y).1 hy
    simp only [A, mem_image, mem_univ, true_and] at ha
    choose b hb using ha
    apply mem_levels.mpr
    refine ⟨b, ?_, by simpa [patternSum, hb] using hy⟩
    unfold support
    exact card_image_le.trans (by simp)

end

end Mo337760

theorem OMA.solution : type_of% @OMA.S_mo_337760.main := by
  intro r
  by_cases hr : 0 < r
  · let K := 2 * ((2 * r + 1) * (r + 1))
    have hK : 0 < K := by positivity
    obtain ⟨n, hn, A, hA, hs⟩ := Mo337760.sparse_difference hr hK
    refine ⟨n, NeZero.pos n, fun q hq => ?_⟩
    have : NeZero q := ⟨(lt_of_lt_of_le (NeZero.pos n) hq).ne'⟩
    let t := q / n + 1
    have ht : 0 < t := Nat.succ_pos _
    have htlo : q ≤ t * n := by
      have he := Nat.mod_add_div q n
      have hm := Nat.mod_lt q (NeZero.pos n)
      rw [show t * n = n * (q / n) + n by dsimp [t]; ring]
      omega
    have hthi : t * n ≤ 2 * q := by
      have he := Nat.mod_add_div q n
      rw [show t * n = n * (q / n) + n by dsimp [t]; ring]
      omega
    refine ⟨Mo337760.blocks A t q, ?_, ?_⟩
    · rw [Finset.eq_univ_of_forall (Mo337760.blocks_difference ht htlo hA),
        Finset.card_univ, ZMod.card]
    · have hbound := Mo337760.blocks_sum_bound (q := q) (t := t) A r
      have hrt : r * t + 1 ≤ (r + 1) * t := by rw [Nat.add_mul, one_mul]; omega
      have hmul := Nat.mul_le_mul_left ((sumPower A r).card * (2 * r + 1)) hrt
      have hlt := Nat.mul_lt_mul_of_pos_right hs ht
      rw [show K * (sumPower A r).card * t =
        2 * (((sumPower A r).card * (2 * r + 1)) * ((r + 1) * t)) by dsimp [K]; ring,
        Nat.mul_comm n t] at hlt
      omega
  · have : r = 0 := by omega
    subst r
    refine ⟨2, by decide, fun q hq => ?_⟩
    have : NeZero q := ⟨by omega⟩
    refine ⟨Finset.univ, ?_, by simpa [sumPower] using (show 1 < q from hq)⟩
    rw [Finset.eq_univ_of_forall (fun x => (Mo337760.mem_difference _ x).2
      ⟨x, Finset.mem_univ _, 0, Finset.mem_univ _, sub_zero x⟩), Finset.card_univ, ZMod.card]
