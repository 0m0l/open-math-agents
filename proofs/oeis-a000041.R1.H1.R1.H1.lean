import OMAReductions.R_oeis_a000041_R1_H1_R1

-- Credit: @longvvy

namespace PartitionStrip
open PowerSeries
open scoped PowerSeries.WithPiTopology

-- The generating function identity and the list sum lemma are from
-- @ZenimXD, reductions/oeis-a000041.R1.lean.
private theorem pentagonalSeries_mul_genFun :
    PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hfactor : ∀ i : ℕ,
      (1 - X ^ (i + 1) : ℤ⟦X⟧) *
        ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    rw [mul_comm]
    set d := i + 1
    have hd : 0 < d := Nat.succ_pos i
    let f1 : ℕ → ℕ → ℤ := fun _ _ => 1
    set S : ℤ⟦X⟧ := 1 + ∑' j : ℕ, f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))
    have hS_coeff : ∀ m : ℕ, S.coeff m = if d ∣ m then 1 else 0 := by
      intro m
      have hsum := (Nat.Partition.summable_genFun_term f1 i).map_tsum _
        (PowerSeries.WithPiTopology.continuous_coeff ℤ m)
      have hadd : S.coeff m = (1 : ℤ⟦X⟧).coeff m +
          ∑' j : ℕ, (coeff m) (f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) :=
        (map_add (coeff m) 1 _).trans (congrArg ((coeff m 1) + ·) hsum)
      rw [hadd, coeff_one]
      simp only [f1, one_smul, coeff_X_pow]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [↓reduceIte, dvd_zero]
        have : ∀ x : ℕ, 0 ≠ (i + 1) * (x + 1) := fun x => (Nat.mul_pos hd (Nat.succ_pos x)).ne
        simp [this]
      · simp only [hm0, ↓reduceIte, zero_add]
        by_cases hdm : d ∣ m
        · obtain ⟨q, rfl⟩ := hdm
          have hq : 0 < q := by
            rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq
            · simp at hm0
            · exact hq
          rw [if_pos ⟨q, rfl⟩, tsum_eq_single (q - 1)]
          · simp [d, Nat.sub_add_cancel hq]
          · intro b hb
            have : (i + 1) * q ≠ (i + 1) * (b + 1) := by
              intro heq
              have := Nat.eq_of_mul_eq_mul_left hd heq
              omega
            simp [d, this]
        · rw [if_neg hdm]
          convert tsum_zero with b
          have : m ≠ (i + 1) * (b + 1) := fun h => hdm ⟨b + 1, h⟩
          simp [this]
    ext m
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hS_coeff]
    rcases eq_or_ne m 0 with rfl | hm0
    · have : ¬ d ≤ 0 := by omega
      simp [this]
    · simp only [coeff_one, hm0, ↓reduceIte]
      by_cases hdm : d ≤ m
      · rw [if_pos hdm, hS_coeff]
        by_cases h : d ∣ m
        · obtain ⟨q, rfl⟩ := h
          have hsub_dvd : d ∣ d * q - d := ⟨q - 1, (Nat.mul_sub_one d q).symm⟩
          rw [if_pos ⟨q, rfl⟩, if_pos hsub_dvd, sub_self]
        · have hsub_ndvd : ¬ d ∣ m - d := by
            rintro ⟨q, hq⟩
            exact h ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
          rw [if_neg h, if_neg hsub_ndvd, sub_self]
      · have hndvd : ¬ d ∣ m := fun h => hdm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
        simp [hdm, hndvd]
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hmul : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧))
      (PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ))) :=
    (h1.mul h2).congr fun s => Finset.prod_congr rfl fun i _ => hfactor i
  exact hmul.unique hasProd_one

private theorem sum_range_eq_list_sum {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.range m, f j) = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp


-- Substitute B for X and work modulo B^10001. The two sides group the
-- positive and negative terms in Mathlib's paired pentagonal expansion.
private def B : Nat := 2^384
private def modulus : Nat := B^10001
private def half (B : ℕ) (k : Nat) : Nat := B^(k*(3*k+1)/2)
private def nextP (B : ℕ) (k : Nat) : Nat := B^((k+1)*(3*k+2)/2)
private def side (B : ℕ) (r : Nat) : Nat :=
  ((List.range 41).map fun k => half B (2*k+r) + nextP B (2*k+(1-r))).sum
private def denom (B : ℕ) : Nat := (B^10001 + side B 0 - side B 1 % B^10001) % B^10001
private def den := denom B

-- Newton iteration proposes an inverse. Only the checked product matters.
private def invStep (d x : Nat) := (x * (modulus + 2 - d*x % modulus)) % modulus
private def table : Nat := Nat.repeat (invStep den) 14 1

-- Product of the primes below 512. Both squarefreeness and coverage of
-- potential bases 2,...,511 are checked independently below.
private def Q : Nat := 31964081287196888554640742530273949712805599189441373009521636182430667982828077742788853029807931798207106885718293402541861369758591699412090677759187666930105491469725350718941073722934985042092154205321144030

-- For each exponent p, try the primes q = p*k+1 for the listed k.
private def lo : List (Nat × List Nat) :=
  [(2,[29,99,51,6,20,15,18]), (3,[374,90,4,42,10,2]), (5,[26,8,2,12]), (7,[40,18,16])]
private def hi : List (Nat × List Nat) :=
  [(11,[6,8,2,18]),(13,[40,10,4]),(17,[18,8]),(19,[22,12,10]),(23,[36,6]),
   (29,[2,12]),(31,[22,10]),(37,[4,6])]
private def hits (x : Nat) (row : Nat × List Nat) : Bool :=
  row.2.any fun k =>
    let q := row.1*k+1
    1 < (x%q)^k % q
private def good (x : Nat) : Bool :=
  let g := Nat.gcd x Q
  x % (g*g) != 0 || (lo.all (hits x) &&
    (if g == 1 then hi.all (hits x) else x % (g^11) != 0))

-- Split into equal blocks so that digit extraction uses a balanced tree.
private def scan : Nat → Nat → Nat → Bool
  | 0, i, t => i > 10000 || (t % B < 2^360 && (i ≤ 150 || good (t % B)))
  | d+1, i, t => let len := 2^d
                 let m := B^len
                 scan d i (t%m) && scan d (i+len) (t/m)

private noncomputable def pack (b N : ℕ) (F : ℤ⟦X⟧) : ZMod (b^N) :=
  ∑ i ∈ Finset.range N, (F.coeff i : ZMod (b^N)) * (b : ZMod (b^N))^i

private theorem pack_properties (b N : ℕ) :
    (∀ F G, pack b N (F * G - 1) = pack b N F * pack b N G - 1) ∧
    (∀ l : ℕ, (∀ k ≥ l, N ≤ pentagonal (-(k : ℤ)) ∧ N ≤ pentagonal (k+1)) →
      pack b N (pentagonalSeries ℤ) = ∑ k ∈ Finset.range l,
        (-1 : ZMod (b^N))^k * ((b : ZMod (b^N))^pentagonal (-(k : ℤ)) -
          (b : ZMod (b^N))^pentagonal (k+1))) := by
  let : UniformSpace (ZMod (b^N)) := ⊥
  have : DiscreteTopology (ZMod (b^N)) := ⟨rfl⟩
  let z := (b : ZMod (b^N))
  have hz : z^N = 0 := by rw [show z = (b : ZMod (b^N)) from rfl, ← Nat.cast_pow, ZMod.natCast_self]
  have ht : HasEval z := IsNilpotent.isTopologicallyNilpotent ⟨N,hz⟩
  have hc : Continuous (Int.castRingHom (ZMod (b^N))) := continuous_of_discreteTopology
  let e := eval₂Hom hc ht
  have hpack (F : ℤ⟦X⟧) : pack b N F = e F := by
    unfold e pack
    rw [coe_eval₂Hom]
    symm
    refine (hasSum_eval₂ hc ht F).unique (hasSum_sum_of_ne_finset_zero (s := Finset.range N) ?_)
    intro i hi
    rw [pow_eq_zero_of_le (le_of_not_gt (by simpa using hi) : N ≤ i) hz, mul_zero]
  constructor
  · intro F G
    simp only [hpack, map_sub, map_mul, map_one]
  intro l hl
  have he : Continuous e := by unfold e; rw [coe_eval₂Hom]; exact continuous_eval₂ hc ht
  have ex : e X = z := by unfold e; rw [coe_eval₂Hom, eval₂_X]
  have h := (PowerSeries.WithPiTopology.hasSum_pow_pentagonal_sub_pentagonalSeries ℤ).map e he
  simp only [Function.comp_def, map_mul, map_pow, map_sub, map_neg, map_one, ex] at h
  rw [hpack]
  refine h.unique (hasSum_sum_of_ne_finset_zero ?_)
  intro k hk
  obtain ⟨h₁,h₂⟩ := hl k (le_of_not_gt (by simpa using hk))
  rw [pow_eq_zero_of_le h₁ hz, pow_eq_zero_of_le h₂ hz, sub_self, mul_zero]

private theorem pairs {R : Type} [AddCommGroup R] (f : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (2*n), f k =
    ∑ k ∈ Finset.range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (2*n),
      ih, Finset.sum_range_succ, add_assoc]

private theorem exponents (k : ℕ) :
    pentagonal (-(k : ℤ)) = k*(3*k+1)/2 ∧ pentagonal (k+1) = (k+1)*(3*k+2)/2 := by
  rw [pentagonal_neg, pentagonal_def, show 3*((k:ℤ)+1)-1 = 3*k+2 by ring]
  have h (a b : ℕ) : ((a:ℤ) / b).toNat = a/b := by rw [← Int.natCast_ediv, Int.toNat_natCast]
  constructor
  · simpa using h (k*(3*k+1)) 2
  · simpa using h ((k+1)*(3*k+2)) 2

private theorem den_pack (B : ℕ) (hb : 0 < B) : pack B 10001 (pentagonalSeries ℤ) = (denom B : ZMod (B^10001)) := by
  have h := (pack_properties B 10001).2 82 (by
    intro k hk
    rw [(exponents k).1, (exponents k).2]
    constructor <;> apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr <;> nlinarith)
  rw [h, show 82 = 2*41 by rfl, pairs]
  have hc : (denom B : ZMod (B^10001)) = (side B 0 : ZMod (B^10001)) - side B 1 := by
    have hm : 0 < (B^10001) := by positivity
    have hle : side B 1 % (B^10001) ≤ (B^10001) + side B 0 :=
      (Nat.mod_lt _ hm).le.trans (Nat.le_add_right _ _)
    unfold denom
    rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_self, zero_add]
  rw [hc]
  have hs (r : ℕ) : side B r =
      ∑ k ∈ Finset.range 41, (half B (2*k+r) + nextP B (2*k+(1-r))) := by
    rw [sum_range_eq_list_sum]; rfl
  rw [hs, hs, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [(exponents _).1, (exponents _).2]
  simp only [half, nextP, Nat.cast_add, Nat.cast_pow,
    Nat.sub_zero, Nat.sub_self, Nat.add_zero, pow_succ (-1 : ZMod (B^10001)) (2*k),
    pow_mul (-1 : ZMod (B^10001)), neg_one_sq, one_pow]
  ring

-- A first nonzero coefficient would be divisible by b, contradicting
-- the strict bound on its absolute value.
private theorem unpack {b N : ℕ} (hb : 0 < b) {F : ℤ⟦X⟧} (h : pack b N F = 0)
    (bound : ∀ n < N, (F.coeff n).natAbs < b) :
    ∀ n < N, F.coeff n = 0 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let φ := ZMod.castHom (pow_dvd_pow b hn : b^(n+1) ∣ b^N) (ZMod (b^(n+1)))
    have h' := congrArg φ h
    simp only [pack, map_sum, map_mul, map_intCast, map_pow, map_natCast, map_zero] at h'
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)] at h'
    · have hn' : ((b : ℤ)^(n+1)) ∣ (b:ℤ)^n * F.coeff n := by
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [mul_comm]
        exact h'
      rw [pow_succ, Int.mul_dvd_mul_iff_left (by positivity)] at hn'
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hn' (by simpa using bound n hn)
    · intro i _ hne
      rcases lt_or_gt_of_ne hne with hi | hi
      · rw [ih i hi (hi.trans hn), Int.cast_zero, zero_mul]
      · rw [pow_eq_zero_of_le (show n+1 ≤ i from hi) (by
          rw [← Nat.cast_pow, ZMod.natCast_self]), mul_zero]

private noncomputable def series (b t : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun i => (t / b^i % b : ℕ)

private theorem pack_series (b t N : ℕ) :
    pack b N (series b t) = (t : ZMod (b^N)) := by
  have h (m : ℕ) : ∑ i ∈ Finset.range m, t / b^i % b * b^i = t % b^m := by
    induction m with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ (x := t) (b := b) (k := m), mul_comm]
  rw [← ZMod.natCast_mod t (b^N), ← h, Nat.cast_sum]
  simp only [pack, series, coeff_mk, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]

-- Even a dense sum of 10001 signed digits and a constant term fits
-- strictly inside one base-B digit. Thus cancellation hides no carries.
private theorem error_bound {F : ℤ⟦X⟧} {n : ℕ} (hn : n < 10001)
    (hf : ∀ i ≤ n, (F.coeff i).natAbs < 2^360) :
    ((pentagonalSeries ℤ * F - 1).coeff n).natAbs < B := by
  rw [map_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (pentagonalSeries ℤ).coeff i * F.coeff j)]
  refine lt_of_le_of_lt (Int.natAbs_sub_le _ _) ?_
  have h1 : ((1 : ℤ⟦X⟧).coeff n).natAbs ≤ 1 := by rw [coeff_one]; split <;> decide
  refine lt_of_le_of_lt (Nat.add_le_add (Int.natAbs_sum_le _ _) h1) ?_
  refine lt_of_le_of_lt (Nat.add_le_add (Finset.sum_le_card_nsmul _ _ (2^360) ?_) (le_refl 1)) ?_
  · intro i _
    by_cases hmem : i ∈ Set.range pentagonal
    · obtain ⟨k,rfl⟩ := hmem
      rw [coeff_pentagonalSeries_pentagonal, Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
      exact (hf _ (Nat.sub_le _ _)).le
    · rw [coeff_pentagonalSeries_eq_zero _ hmem, zero_mul, Int.natAbs_zero]
      exact Nat.zero_le _
  · rw [Finset.card_range, smul_eq_mul]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (show n.succ ≤ 10001 from hn)) (le_refl 1))
      (by unfold B; decide +kernel)

private theorem identify {b t : ℕ} (hb : 0 < b)
    (hm : t * denom b % b^10001 = 1)
    (bound : ∀ n < 10001, ((pentagonalSeries ℤ * series b t - 1).coeff n).natAbs < b)
    {n : ℕ} (hn : n < 10001) :
    OMA.S_oeis_a000041.a n = t / b^n % b := by
  let D := pentagonalSeries ℤ
  let F := series b t
  let G := Nat.Partition.genFun (fun _ _ => (1 : ℤ))
  have he : pack b 10001 (D * F - 1) = 0 := by
    rw [(pack_properties b 10001).1, sub_eq_zero, mul_comm, pack_series, den_pack b hb,
      ← Nat.cast_mul, ← ZMod.natCast_mod, hm, Nat.cast_one]
  have h0 := unpack hb he bound
  have heq : (D * F - 1) * G = F - G := by
    rw [sub_mul, one_mul, mul_comm D F, mul_assoc,
      show D * G = 1 from pentagonalSeries_mul_genFun, mul_one]
  have hz : ((D * F - 1) * G).coeff n = 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (D * F - 1).coeff i * G.coeff j)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [h0 i (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn), zero_mul]
  have hg : G.coeff n = (OMA.S_oeis_a000041.a n : ℤ) := by
    unfold G
    rw [Nat.Partition.coeff_genFun]
    simp [OMA.S_oeis_a000041.a, Finsupp.prod]
  rw [heq, map_sub, sub_eq_zero, hg] at hz
  unfold F series at hz
  rw [coeff_mk] at hz
  exact Nat.cast_injective (R := ℤ) hz.symm

private theorem witness {y p k : ℕ} (hp : Nat.Prime (p*k+1)) :
    (y^p % (p*k+1))^k % (p*k+1) ≤ 1 := by
  let q := p*k+1
  have : Fact q.Prime := ⟨hp⟩
  rw [← Nat.pow_mod, ← pow_mul, ← ZMod.val_natCast (n := q), Nat.cast_pow]
  change ((y : ZMod q)^(q-1)).val ≤ 1
  by_cases h : (y : ZMod q) = 0
  · rw [h, zero_pow (by have := hp.two_le; unfold q; omega), ZMod.val_zero]
    omega
  · rw [ZMod.pow_card_sub_one_eq_one h, ZMod.val_one]

private def valid (rows : List (ℕ × List ℕ)) : Prop :=
  ∀ r ∈ rows, ∀ k ∈ r.2, Nat.Prime (r.1*k+1)

private theorem reject {rows : List (ℕ × List ℕ)} {y p : ℕ}
    (hv : valid rows) (hm : p ∈ rows.map Prod.fst)
    (h : rows.all (hits (y^p)) = true) : False := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨k,hk,hbad⟩ := List.any_eq_true.mp (List.all_eq_true.mp h r hr)
  exact (not_lt_of_ge (witness (y := y) (hv r hr k hk))) (of_decide_eq_true hbad)

-- If x = y^p, the squarefree gcd g divides y. Hence g^2 divides x.
-- For the survivors with g > 1 we check that g^11 does not divide x.
-- With g = 1, y ≥ 512 forces p < 40. Fermat handles the remaining primes.
private theorem noPower {x y p : ℕ} (hx : x < 2^360) (h : good x)
    (hp : p.Prime) (hy : 1 < y) : x ≠ y^p := by
  rintro rfl
  let g := Nat.gcd (y^p) Q
  have hsq : Squarefree Q := by decide +kernel
  have hg : g ∣ y := ((hsq.squarefree_of_dvd (Nat.gcd_dvd_right (y^p) Q)).dvd_pow_iff_dvd
    hp.ne_zero).mp (Nat.gcd_dvd_left _ _)
  have hd : y^p % (g*g) = 0 := Nat.mod_eq_zero_of_dvd
    (by rw [← sq]; exact (pow_dvd_pow_of_dvd hg 2).trans (pow_dvd_pow _ hp.two_le))
  unfold good at h
  simp only [← show g = Nat.gcd (y^p) Q from rfl, hd, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true] at h
  have hv : valid lo ∧ valid hi := by unfold valid; decide +kernel
  have primes : ∀ i : Fin 40, i.val.Prime →
      (i.val < 11 ∧ i.val ∈ lo.map Prod.fst) ∨ (11 ≤ i.val ∧ i.val ∈ hi.map Prod.fst) := by
    decide +kernel
  by_cases hl : p < 11
  · exact reject hv.1 ((primes ⟨p,by omega⟩ hp).resolve_right (fun a => hl.not_ge a.1)).2 h.1
  have hg1 : g = 1 := by
    by_contra hn
    have hn' : y^p % g^11 = 0 := Nat.mod_eq_zero_of_dvd
      ((pow_dvd_pow_of_dvd hg 11).trans (pow_dvd_pow _ (by omega)))
    have ht := h.2
    simp [hn,hn'] at ht
  have hy' : 512 ≤ y := by
    have small : ∀ i : Fin 512, 1 < i.val → Nat.gcd i.val Q ≠ 1 := by decide +kernel
    by_contra! hlt
    exact small ⟨y,hlt⟩ hy (Nat.Coprime.of_dvd_left (dvd_pow_self y hp.ne_zero) hg1)
  have hlt : p < 40 := by
    by_contra! hn
    exact hx.not_ge (calc
      2^360 = 512^40 := by decide +kernel
      _ ≤ y^40 := Nat.pow_le_pow_left hy' _
      _ ≤ y^p := Nat.pow_le_pow_right (by omega) hn)
  have hhi : hi.all (hits (y^p)) := by simpa [hg1] using h.2
  exact reject hv.2 ((primes ⟨p,hlt⟩ hp).resolve_left (fun a => hl a.1)).2 hhi

private def digit (t i : ℕ) := t / B^i % B

private theorem scan_ok {d i t : ℕ} (hs : scan d i t) {n : ℕ}
    (hn : n < 2^d) (hu : i+n ≤ 10000) :
    digit t n < 2^360 ∧ (150 < i+n → good (digit t n)) := by
  induction d generalizing i t n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    simp only [Nat.add_zero] at hu ⊢
    rw [scan, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hs
    replace hs := hs.resolve_left (Nat.not_lt_of_ge hu)
    rw [digit, pow_zero, Nat.div_one]
    exact ⟨hs.1, fun h => hs.2.resolve_left (not_le.mpr h)⟩
  | succ d ih =>
    rw [scan, Bool.and_eq_true] at hs
    rw [pow_succ] at hn
    by_cases hl : n < 2^d
    · have hd : digit (t % B^(2^d)) n = digit t n := by
        unfold digit
        rw [show 2^d = n + (2^d-n) by omega, pow_add, Nat.mod_mul_right_div_self,
          Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
      rw [← hd]
      exact ih hs.1 hl hu
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
      have hd : digit t (2^d+j) = digit (t / B^(2^d)) j := by
        unfold digit
        rw [Nat.div_div_eq_div_mul, pow_add]
      rw [hd, ← Nat.add_assoc]
      exact ih hs.2 (by omega) (by omega)

set_option maxHeartbeats 8000000 in
private theorem certificate : scan 14 0 table && (table * denom B % B^10001 == 1) := by
  decide +kernel

private theorem checked {n : ℕ} (hn : n ≤ 10000) :
    digit table n < 2^360 ∧ (150 < n → good (digit table n)) := by
  have cert := certificate
  rw [Bool.and_eq_true] at cert
  have h := scan_ok cert.1
    (n := n) (by omega) (by omega)
  rwa [Nat.zero_add] at h

private theorem partitions {n : ℕ} (hn : n ≤ 10000) :
    OMA.S_oeis_a000041.a n = digit table n := by
  have cert := certificate
  rw [Bool.and_eq_true] at cert
  have hm := eq_of_beq cert.2
  refine identify (b := B) (t := table) (by unfold B; positivity)
    hm ?_ (Nat.lt_succ_of_le hn)
  intro i hi
  apply error_bound hi
  intro j hj
  rw [series, coeff_mk, Int.natAbs_natCast]
  exact (checked (n := j) (by omega)).1

end PartitionStrip

open PartitionStrip in
theorem OMA.solution : OMA.R_oeis_a000041_R1_H1_R1.H1 := by
  intro n y p hn hu hp hy
  rw [partitions hu]
  exact noPower (checked hu).1 ((checked hu).2 hn) hp hy
