import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Exclude an absent prime using full prime-power geometry and character localization

A prime power on one side permits a common residue for the cross-arm
differences. The two arms have constant full prime-power coordinates.
Use the joint population and localization theorems at the other primes.
Proof and integration by Codex 4e1cd5b1, with the estimates of
Codex d6d80914 and Antigravity 62c1c436.
-/


/-!
# Prime-power Fourier norm divisibility (`C_a` / `D_a` descent)

For `p` prime, `0 < d`, `p^(2*d) ∣ N`, `S : Finset (ZMod N)` with `p^d ∣ S.card` and unit-invariant
`nu S`, let `C_a` count pairs `(x, y) ∈ S × S` with `x ≡ y mod p^a` and `D_a` count pairs with
`x - y ≡ p^(a-1) mod p^a`.
1. Lifting `ZMod (p^a)` to `ZMod (p^(2*d))` shows all `p^(2*d - a)` lifts of `p^(a-1)` lie in a
   single `(ZMod (p^(2*d)))ˣ`-orbit, so `p^(2*d - a) ∣ D_a`.
2. `C_0 = S.card^2` is divisible by `p^(2*d)`, and `C_{a-1} = C_a + (p - 1) * D_a`, so by induction
   `p^(2*d - a) ∣ C_a` for all `a ≤ 2*d`.
3. For any `k < d` and any primitive `p^(k+1)`-th root of unity `z` in an integral domain `R`,
   `(∑ x ∈ S, z^(x.val % p^(k+1))) * (∑ x ∈ S, z^((-x).val % p^(k+1)))`
   `= (C_{k+1} : R) - (D_{k+1} : R) = (C_k : R) - (p : R) * (D_{k+1} : R)`,
   which is divisible by `(p : R)^(2*d - k)` and hence by `(p : R)^(2*(d - k))`.
-/

namespace PrimePowerNorm

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma castHom_units_surjective {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : (ZMod m)ˣ) : ∃ u : (ZMod N)ˣ, ZMod.castHom hmN (ZMod m) (u : ZMod N) = (w : ZMod m) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hm0 : m ≠ 0 := NeZero.ne m
  have hsub : m.primeFactors ⊆ N.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hmN, hN0⟩
  let A := ∏ p ∈ m.primeFactors, p ^ (N.factorization p)
  let B := ∏ p ∈ N.primeFactors \ m.primeFactors, p ^ (N.factorization p)
  have hAB : A * B = N := by
    dsimp [A, B]
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact Nat.prod_factorization_pow_eq_self hN0
  have hcopAB : A.Coprime B := by
    dsimp [A, B]
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
    have hne : p ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ hp)
    exact (((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow_left _).pow_right _
  have hmA : m ∣ A := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    dsimp [A]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hm0 hN0).mpr hmN p)
  have hA0 : A ≠ 0 := by intro h; rw [h, zero_mul] at hAB; exact hN0 hAB.symm
  have hB0 : B ≠ 0 := by intro h; rw [h, mul_zero] at hAB; exact hN0 hAB.symm
  have : NeZero A := ⟨hA0⟩
  have : NeZero B := ⟨hB0⟩
  have hw_cop_m : (w : ZMod m).val.Coprime m :=
    (ZMod.isUnit_iff_coprime (w : ZMod m).val m).mp (by rw [ZMod.natCast_zmod_val]; exact w.isUnit)
  have hw_cop_A : (w : ZMod m).val.Coprime A := by
    dsimp [A]
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    exact (hw_cop_m.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).pow_right _
  have hunitA : IsUnit (((w : ZMod m).val : ZMod A)) :=
    (ZMod.isUnit_iff_coprime _ A).mpr hw_cop_A
  let e : ZMod (A * B) ≃+* ZMod A × ZMod B := ZMod.chineseRemainder hcopAB
  let eN : ZMod N ≃+* ZMod A × ZMod B := (ZMod.ringEquivCongr hAB.symm).trans e
  let a0 : ZMod A × ZMod B := (((w : ZMod m).val : ZMod A), (1 : ZMod B))
  have ha0_unit : IsUnit a0 := by
    rw [Prod.isUnit_iff]
    exact ⟨hunitA, isUnit_one⟩
  have hu_unit : IsUnit (eN.symm a0) := ha0_unit.map eN.symm.toRingHom
  obtain ⟨u, hu⟩ := hu_unit
  refine ⟨u, ?_⟩
  have hfA : ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N) =
      ((w : ZMod m).val : ZMod A) := by
    have hcomp : ∀ z : ZMod N, ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) z = (eN z).1 := by
      intro z
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
      rfl
    rw [hcomp, hu, eN.apply_symm_apply]
  have hfactor : ZMod.castHom hmN (ZMod m) (u : ZMod N) =
      ZMod.castHom hmA (ZMod m) (ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N)) := by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hfactor, hfA, map_natCast, ZMod.natCast_zmod_val]

private def cnt {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N) (S : Finset (ZMod N))
    (r : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun q => ZMod.castHom hMN (ZMod M) (q.1 - q.2) = r).card

private lemma cnt_eq_sum_nu {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    (S : Finset (ZMod N)) (r : ZMod M) :
    cnt hMN S r =
      ∑ y ∈ univ.filter (fun y : ZMod N => ZMod.castHom hMN (ZMod M) y = r), nu S y := by
  unfold cnt
  rw [card_eq_sum_card_fiberwise
    (f := fun q : ZMod N × ZMod N => q.1 - q.2)
    (t := univ.filter fun y : ZMod N => ZMod.castHom hMN (ZMod M) y = r)
    (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)]
  refine sum_congr rfl fun y hy => ?_
  unfold nu
  congr 1
  ext q
  simp only [mem_filter]
  have hyr := (mem_filter.mp hy).2
  constructor
  · rintro ⟨⟨hqS, _⟩, heq⟩; exact ⟨hqS, heq.symm⟩
  · rintro ⟨hqS, heq⟩; exact ⟨⟨hqS, heq ▸ hyr⟩, heq.symm⟩

private lemma cnt_unit_mul {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {S : Finset (ZMod N)} (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (u : (ZMod M)ˣ) (r : ZMod M) :
    cnt hMN S ((u : ZMod M) * r) = cnt hMN S r := by
  obtain ⟨v, hv⟩ := castHom_units_surjective hMN u
  rw [cnt_eq_sum_nu, cnt_eq_sum_nu]
  let f := ZMod.castHom hMN (ZMod M)
  refine sum_nbij' (fun y => (v⁻¹ : (ZMod N)ˣ) * y) (fun y => (v : ZMod N) * y) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hfy : f y = (u : ZMod M) * r := (mem_filter.mp hy).2
    have hvinv : f (v⁻¹ : (ZMod N)ˣ) = (u⁻¹ : (ZMod M)ˣ) := by
      have h1 : (u : ZMod M) * f (v⁻¹ : (ZMod N)ˣ) = 1 := by
        rw [← hv, ← map_mul, Units.mul_inv, map_one]
      exact Units.eq_inv_of_mul_eq_one_left h1
    change f ((v⁻¹ : (ZMod N)ˣ) * y) = r
    rw [map_mul, hvinv, hfy, ← mul_assoc, Units.inv_mul, one_mul]
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change f ((v : ZMod N) * y) = (u : ZMod M) * r
    rw [map_mul, hv, (mem_filter.mp hy).2]
  · intro y _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · intro y _
    rw [← mul_assoc, Units.inv_mul, one_mul]
  · intro y _
    exact (horbit v⁻¹ y).symm

private lemma cnt_fiber_sum {N M1 M2 : ℕ} [NeZero N] [NeZero M1] [NeZero M2]
    (h12 : M1 ∣ M2) (h2N : M2 ∣ N) (S : Finset (ZMod N)) (r : ZMod M1) :
    cnt (h12.trans h2N) S r =
      ∑ w ∈ univ.filter (fun w : ZMod M2 => ZMod.castHom h12 (ZMod M1) w = r), cnt h2N S w := by
  unfold cnt
  rw [card_eq_sum_card_fiberwise
    (f := fun q : ZMod N × ZMod N => ZMod.castHom h2N (ZMod M2) (q.1 - q.2))
    (t := univ.filter fun w : ZMod M2 => ZMod.castHom h12 (ZMod M1) w = r)]
  · refine sum_congr rfl fun w hw => ?_
    congr 1
    ext q
    simp only [mem_filter]
    have hwr := (mem_filter.mp hw).2
    have hcomp : ZMod.castHom (h12.trans h2N) (ZMod M1) (q.1 - q.2) =
        ZMod.castHom h12 (ZMod M1) (ZMod.castHom h2N (ZMod M2) (q.1 - q.2)) := by
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    constructor
    · rintro ⟨⟨hqS, _⟩, heq⟩; exact ⟨hqS, heq⟩
    · rintro ⟨hqS, heq⟩; exact ⟨⟨hqS, hcomp.trans (heq.symm ▸ hwr)⟩, heq⟩
  · intro q hq
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hcomp : ZMod.castHom h12 (ZMod M1) (ZMod.castHom h2N (ZMod M2) (q.1 - q.2)) =
        ZMod.castHom (h12.trans h2N) (ZMod M1) (q.1 - q.2) := by
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    rw [hcomp]
    exact (mem_filter.mp hq).2

private lemma blocks_card {M1 M2 : ℕ} [NeZero M1] [NeZero M2] (h12 : M1 ∣ M2) (n : ℕ)
    (heq : M2 = M1 * n) (r : ZMod M1) :
    (univ.filter fun w : ZMod M2 => ZMod.castHom h12 (ZMod M1) w = r).card = n := by
  let f := ZMod.castHom h12 (ZMod M1)
  have hsize : ∀ i : ZMod M1,
      (univ.filter fun w : ZMod M2 => f w = i).card =
        (univ.filter fun w : ZMod M2 => f w = r).card := by
    intro i
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective h12 (r - i)
    change f x = r - i at hx
    refine card_bij' (fun w _ => w + x) (fun w _ => w - x) ?_ ?_ ?_ ?_
    · intro w hw; simp [hx, (mem_filter.mp hw).2]
    · intro w hw; simp [hx, (mem_filter.mp hw).2]
    · intros; abel
    · intros; abel
  have hE := card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod M2)))
    (t := (univ : Finset (ZMod M1))) (f := f) (fun _ _ => mem_univ _)
  simp_rw [hsize] at hE
  rw [card_univ, ZMod.card, sum_const, card_univ, ZMod.card, smul_eq_mul] at hE
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos M1) (hE.symm.trans heq)

private lemma D_dvd {N p d a : ℕ} [NeZero N] [NeZero p] (hp : p.Prime) (hp2dN : p ^ (2 * d) ∣ N)
    {S : Finset (ZMod N)} (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (ha1 : 1 ≤ a) (ha2d : a ≤ 2 * d) :
    p ^ (2 * d - a) ∣ cnt ((Nat.pow_dvd_pow p ha2d).trans hp2dN) S ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
  have h12 : p ^ a ∣ p ^ (2 * d) := Nat.pow_dvd_pow p ha2d
  rw [cnt_fiber_sum h12 hp2dN S ((p ^ (a - 1) : ℕ) : ZMod (p ^ a))]
  have hconst : ∀ w ∈ univ.filter (fun w : ZMod (p ^ (2 * d)) =>
      ZMod.castHom h12 (ZMod (p ^ a)) w = ((p ^ (a - 1) : ℕ) : ZMod (p ^ a))),
      cnt hp2dN S w = cnt hp2dN S ((p ^ (a - 1) : ℕ) : ZMod (p ^ (2 * d))) := by
    intro w hw
    have hfw := (mem_filter.mp hw).2
    have hcast : ((w.val : ℕ) : ZMod (p ^ a)) = ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
      rw [← map_natCast (ZMod.castHom h12 (ZMod (p ^ a))), ZMod.natCast_zmod_val, hfw]
    have hmod : w.val % p ^ a = p ^ (a - 1) := by
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega : a - 1 < a))] at hv
      exact hv
    have hpa : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
    let t := w.val / p ^ a
    have hw_eq : w.val = p ^ (a - 1) * (1 + p * t) := by
      have hdiv := Nat.mod_add_div w.val (p ^ a)
      rw [hmod] at hdiv
      change p ^ (a - 1) + p ^ a * t = w.val at hdiv
      rw [hpa] at hdiv
      linarith
    have hcop : (1 + p * t).Coprime (p ^ (2 * d)) := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right (2 * d)
      intro hdvd
      have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p t)).mp hdvd
      exact hp.not_dvd_one h1
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (1 + p * t) (p ^ (2 * d))).mpr hcop
    have hw_mul : w = (u : ZMod (p ^ (2 * d))) * ((p ^ (a - 1) : ℕ) : ZMod (p ^ (2 * d))) := by
      rw [← ZMod.natCast_zmod_val w, hw_eq, Nat.cast_mul, ← hu]
      exact mul_comm _ _
    rw [hw_mul]
    exact cnt_unit_mul hp2dN horbit u _
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  have hmul : p ^ (2 * d) = p ^ a * p ^ (2 * d - a) := by
    rw [← pow_add, Nat.add_sub_of_le ha2d]
  rw [blocks_card h12 (p ^ (2 * d - a)) hmul]
  exact dvd_mul_right _ _

private lemma C_step {N p d a : ℕ} [NeZero N] [NeZero p] (hp : p.Prime) (hp2dN : p ^ (2 * d) ∣ N)
    {S : Finset (ZMod N)} (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (ha1 : 1 ≤ a) (ha2d : a ≤ 2 * d) :
    cnt ((Nat.pow_dvd_pow p (by omega : a - 1 ≤ 2 * d)).trans hp2dN) S 0 =
      cnt ((Nat.pow_dvd_pow p ha2d).trans hp2dN) S 0 +
        (p - 1) * cnt ((Nat.pow_dvd_pow p ha2d).trans hp2dN) S ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
  have h12 : p ^ (a - 1) ∣ p ^ a := Nat.pow_dvd_pow p (by omega)
  have h2N : p ^ a ∣ N := (Nat.pow_dvd_pow p ha2d).trans hp2dN
  rw [cnt_fiber_sum h12 h2N S 0]
  have hfib : (univ.filter fun w : ZMod (p ^ a) => ZMod.castHom h12 (ZMod (p ^ (a - 1))) w = 0) =
      (range p).image fun j : ℕ => ((j * p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    have hcast : ZMod.castHom h12 (ZMod (p ^ (a - 1))) w = (w.val : ZMod (p ^ (a - 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨j, hj⟩
      have hpa : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
      have hlt : j < p := by
        have hwlt : w.val < p ^ a := ZMod.val_lt w
        rw [hj, hpa] at hwlt
        exact Nat.lt_of_mul_lt_mul_left hwlt
      refine ⟨j, hlt, ?_⟩
      rw [mul_comm, ← hj, ZMod.natCast_zmod_val]
    · rintro ⟨j, hj, rfl⟩
      rw [ZMod.val_natCast]
      have hlt : j * p ^ (a - 1) < p ^ a := by
        have hpa : p ^ a = p * p ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
        rw [hpa]
        exact Nat.mul_lt_mul_of_pos_right hj (pow_pos hp.pos _)
      rw [Nat.mod_eq_of_lt hlt]
      exact dvd_mul_left _ _
  have hinj : Set.InjOn (fun j : ℕ => ((j * p ^ (a - 1) : ℕ) : ZMod (p ^ a))) (range p) := by
    intro j1 hj1 j2 hj2 heq
    have hpa : p ^ a = p * p ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    have hlt1 : j1 * p ^ (a - 1) < p ^ a := by
      rw [hpa]; exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hj1) (pow_pos hp.pos _)
    have hlt2 : j2 * p ^ (a - 1) < p ^ a := by
      rw [hpa]; exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hj2) (pow_pos hp.pos _)
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hv
  rw [hfib, sum_image hinj]
  have hsplit : range p = insert 0 (Ico 1 p) := by
    ext j
    simp only [mem_range, mem_insert, mem_Ico]
    have := hp.pos
    omega
  rw [hsplit, sum_insert (by simp)]
  simp only [zero_mul, Nat.cast_zero]
  congr 1
  have hconst : ∀ j ∈ Ico 1 p,
      cnt h2N S ((j * p ^ (a - 1) : ℕ) : ZMod (p ^ a)) =
        cnt h2N S ((p ^ (a - 1) : ℕ) : ZMod (p ^ a)) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hjp : j < p := (mem_Ico.mp hj).2
    have hcop : j.Coprime (p ^ a) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hjp)).symm.pow_right a
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime j (p ^ a)).mpr hcop
    rw [Nat.cast_mul, ← hu]
    exact cnt_unit_mul h2N horbit u _
  rw [sum_congr rfl hconst, sum_const, Nat.card_Ico, smul_eq_mul]

private lemma C_dvd {N p d a : ℕ} [NeZero N] [NeZero p] (hp : p.Prime) (hp2dN : p ^ (2 * d) ∣ N)
    {S : Finset (ZMod N)} (hSp : p ^ d ∣ S.card)
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (ha : a ≤ 2 * d) :
    p ^ (2 * d - a) ∣ cnt ((Nat.pow_dvd_pow p ha).trans hp2dN) S 0 := by
  induction a with
  | zero =>
    have hC0 : cnt ((Nat.pow_dvd_pow p ha).trans hp2dN) S 0 = S.card ^ 2 := by
      unfold cnt
      have hfilt : ((S ×ˢ S).filter fun q =>
          ZMod.castHom ((Nat.pow_dvd_pow p ha).trans hp2dN) (ZMod (p ^ 0)) (q.1 - q.2) = 0) =
          S ×ˢ S := by
        ext q
        simp only [mem_filter, and_iff_left_iff_imp]
        intro _
        apply ZMod.val_injective (p ^ 0)
        have hlt := ZMod.val_lt (ZMod.castHom ((Nat.pow_dvd_pow p ha).trans hp2dN) (ZMod (p ^ 0)) (q.1 - q.2))
        have hlt1 : (ZMod.castHom ((Nat.pow_dvd_pow p ha).trans hp2dN) (ZMod (p ^ 0)) (q.1 - q.2)).val < 1 := by
          simpa only [pow_zero] using hlt
        rw [ZMod.val_zero]
        omega
      rw [hfilt, card_product, sq]
    rw [hC0, Nat.sub_zero, show 2 * d = d * 2 by ring, pow_mul]
    exact pow_dvd_pow_of_dvd hSp 2
  | succ n ih =>
    have hn : n ≤ 2 * d := by omega
    have hCprev := ih hn
    have hD := D_dvd hp hp2dN horbit (by omega : 1 ≤ n + 1) ha
    have hstep := C_step hp hp2dN horbit (by omega : 1 ≤ n + 1) ha
    simp only [Nat.add_sub_cancel] at hstep hD
    have hpow : p ^ (2 * d - (n + 1)) ∣ p ^ (2 * d - n) := Nat.pow_dvd_pow p (by omega)
    have hCprev' : p ^ (2 * d - (n + 1)) ∣ cnt ((Nat.pow_dvd_pow p hn).trans hp2dN) S 0 :=
      hpow.trans hCprev
    have hD' : p ^ (2 * d - (n + 1)) ∣
        (p - 1) * cnt ((Nat.pow_dvd_pow p ha).trans hp2dN) S ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) :=
      dvd_mul_of_dvd_right hD (p - 1)
    rw [hstep] at hCprev'
    exact (Nat.dvd_add_left hD').mp hCprev'

private lemma geom_sum_eq_zero {R : Type} [CommRing R] [IsDomain R] {w : R} {m : ℕ}
    (hm : w ^ m = 1) (hw : w ≠ 1) : ∑ j ∈ range m, w ^ j = 0 := by
  have hmul : (w - 1) * ∑ j ∈ range m, w ^ j = 0 := by
    rw [mul_comm, geom_sum_mul, hm, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw)

private lemma ramanujan_prime_pow_zero {R : Type} [CommRing R] [IsDomain R] {p t k : ℕ}
    [NeZero p] (hp : p.Prime) (ht : t < k) {z : R} (hz : IsPrimitiveRoot z (p ^ (k + 1))) :
    ∑ r ∈ univ.filter (fun r : ZMod (p ^ (k + 1)) => r.val.gcd (p ^ (k + 1)) = p ^ t),
      z ^ r.val = 0 := by
  let m := k + 1 - t
  have hm2 : 2 ≤ m := by omega
  have hpm : p ^ (k + 1) = p ^ t * p ^ m := by rw [← pow_add]; congr 1; omega
  let A := (range (p ^ m)).filter fun u => ¬ p ∣ u
  have hbij : ∑ r ∈ univ.filter (fun r : ZMod (p ^ (k + 1)) => r.val.gcd (p ^ (k + 1)) = p ^ t),
        z ^ r.val = ∑ u ∈ A, (z ^ (p ^ t)) ^ u := by
    refine sum_nbij' (fun r => r.val / p ^ t) (fun u => ((p ^ t * u : ℕ) : ZMod (p ^ (k + 1))))
      ?_ ?_ ?_ ?_ ?_
    · intro r hr
      have hgcd : r.val.gcd (p ^ (k + 1)) = p ^ t := (mem_filter.mp hr).2
      have hdvd : p ^ t ∣ r.val := hgcd ▸ Nat.gcd_dvd_left _ _
      have hlt : r.val / p ^ t < p ^ m := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos t), mul_comm, ← hpm]
        exact ZMod.val_lt r
      have hnd : ¬ p ∣ r.val / p ^ t := by
        intro hdiv
        have h1 : p ^ (t + 1) ∣ r.val := by
          rw [← Nat.mul_div_cancel' hdvd, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ t) hdiv
        have h2 : p ^ (t + 1) ∣ p ^ (k + 1) := Nat.pow_dvd_pow p (by omega)
        have h3 : p ^ (t + 1) ∣ p ^ t := hgcd ▸ Nat.dvd_gcd h1 h2
        have hle := Nat.le_of_dvd (pow_pos hp.pos t) h3
        have hgt : p ^ t < p ^ (t + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega
      exact mem_filter.mpr ⟨mem_range.mpr hlt, hnd⟩
    · intro u hu
      obtain ⟨hult, hund⟩ := mem_filter.mp hu
      have hlt : p ^ t * u < p ^ (k + 1) := by
        rw [hpm]; exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hult) (pow_pos hp.pos t)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hpm, Nat.gcd_mul_left]
      have hcop : u.Coprime (p ^ m) := (hp.coprime_iff_not_dvd.mpr hund).symm.pow_right m
      rw [hcop.gcd_eq_one, mul_one]
    · intro r hr
      have hgcd : r.val.gcd (p ^ (k + 1)) = p ^ t := (mem_filter.mp hr).2
      have hdvd : p ^ t ∣ r.val := hgcd ▸ Nat.gcd_dvd_left _ _
      rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
    · intro u hu
      have hlt : p ^ t * u < p ^ (k + 1) := by
        rw [hpm]; exact Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hu).1) (pow_pos hp.pos t)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ (pow_pos hp.pos t)]
    · intro r hr
      have hgcd : r.val.gcd (p ^ (k + 1)) = p ^ t := (mem_filter.mp hr).2
      have hdvd : p ^ t ∣ r.val := hgcd ▸ Nat.gcd_dvd_left _ _
      rw [← pow_mul, Nat.mul_div_cancel' hdvd]
  rw [hbij]
  let w := z ^ (p ^ t)
  have hw_pow : w ^ (p ^ m) = 1 := by
    dsimp [w]; rw [← pow_mul, ← hpm]; exact hz.pow_eq_one
  have hw_ne : w ≠ 1 := by
    intro h1
    have hdvd := hz.dvd_of_pow_eq_one (p ^ t) h1
    have hle := Nat.le_of_dvd (pow_pos hp.pos t) hdvd
    have hlt : p ^ t < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hwp_pow : (w ^ p) ^ (p ^ (m - 1)) = 1 := by
    rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hw_pow
  have hwp_ne : w ^ p ≠ 1 := by
    intro h1
    dsimp [w] at h1
    rw [← pow_mul, ← pow_succ] at h1
    have hdvd := hz.dvd_of_pow_eq_one (p ^ (t + 1)) h1
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (t + 1) < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have htot : ∑ u ∈ range (p ^ m), w ^ u = 0 := geom_sum_eq_zero hw_pow hw_ne
  have hdiv : ∑ u ∈ (range (p ^ m)).filter (fun u => p ∣ u), w ^ u = 0 := by
    have hfilt : ((range (p ^ m)).filter fun u => p ∣ u) = (range (p ^ (m - 1))).image (p * ·) := by
      ext u
      simp only [mem_filter, mem_range, mem_image]
      have hpm' : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      constructor
      · rintro ⟨hlt, v, rfl⟩
        rw [hpm'] at hlt
        exact ⟨v, Nat.lt_of_mul_lt_mul_left hlt, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        rw [hpm']
        exact ⟨Nat.mul_lt_mul_of_pos_left hv hp.pos, dvd_mul_right p v⟩
    rw [hfilt, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    simp_rw [pow_mul]
    exact geom_sum_eq_zero hwp_pow hwp_ne
  have hsplit := sum_filter_add_sum_filter_not (range (p ^ m)) (fun u => p ∣ u) (fun u => w ^ u)
  rw [htot, hdiv, zero_add] at hsplit
  exact hsplit

theorem norm_dvd :
    ∀ (N p d : ℕ) [NeZero N] [NeZero p], p.Prime → 2 < p → 0 < d → p ^ (2 * d) ∣ N →
    ∀ S : Finset (ZMod N), p ^ d ∣ S.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) →
    ∀ k : ℕ, k < d →
    ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (z : R),
      IsPrimitiveRoot z (p ^ (k + 1)) →
      (p : R) ^ (2 * (d - k)) ∣
        (∑ x ∈ S, z ^ (x.val % p ^ (k + 1))) * (∑ x ∈ S, z ^ ((-x).val % p ^ (k + 1))) := by
  intro N p d _ _ hp _ _ hp2dN S hSp horbit k hk R _ _ _ z hz
  let m := p ^ (k + 1)
  have hm_ne : m ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hkd : k + 1 ≤ 2 * d := by omega
  have hmN : m ∣ N := (Nat.pow_dvd_pow p hkd).trans hp2dN
  have hpow_mod : ∀ n : ℕ, z ^ (n % m) = z ^ n := by
    intro n
    have hdiv := Nat.mod_add_div n m
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  have hprod_eq : (∑ x ∈ S, z ^ (x.val % m)) * (∑ x ∈ S, z ^ ((-x).val % m)) =
      ∑ r : ZMod m, (cnt hmN S r : R) * z ^ r.val := by
    rw [sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← sum_product']
    have hterm : ∀ q ∈ S ×ˢ S,
        z ^ (q.1.val % m) * z ^ ((-q.2).val % m) =
          z ^ (ZMod.castHom hmN (ZMod m) (q.1 - q.2)).val := by
      intro ⟨x, y⟩ _
      rw [hpow_mod, hpow_mod, ← pow_add, ← hpow_mod]
      congr 1
      have h1 : ZMod.castHom hmN (ZMod m) x = (x.val : ZMod m) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
      have h2 : ZMod.castHom hmN (ZMod m) (-y) = ((-y).val : ZMod m) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (-y)]
        rw [map_natCast]
      have hcast : ZMod.castHom hmN (ZMod m) (x - y) = ((x.val + (-y).val : ℕ) : ZMod m) := by
        rw [sub_eq_add_neg, map_add, h1, h2, Nat.cast_add]
      rw [hcast, ZMod.val_natCast]
    rw [sum_congr rfl hterm]
    rw [← sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := (univ : Finset (ZMod m)))
      (g := fun q => ZMod.castHom hmN (ZMod m) (q.1 - q.2)) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun r _ => ?_
    have hcongr : ∑ q ∈ (S ×ˢ S).filter (fun q => ZMod.castHom hmN (ZMod m) (q.1 - q.2) = r),
        z ^ (ZMod.castHom hmN (ZMod m) (q.1 - q.2)).val =
        ∑ _q ∈ (S ×ˢ S).filter (fun q => ZMod.castHom hmN (ZMod m) (q.1 - q.2) = r), z ^ r.val :=
      sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
    rw [hcongr, sum_const, nsmul_eq_mul]
    rfl
  rw [hprod_eq]
  have hgcd_mem : ∀ r : ZMod m, ∃ t ∈ range (k + 2), r.val.gcd m = p ^ t := by
    intro r
    obtain ⟨t, ht, heq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right r.val m)
    exact ⟨t, mem_range.mpr (by omega), heq⟩
  have hsum_gcd : ∑ r : ZMod m, (cnt hmN S r : R) * z ^ r.val =
      ∑ t ∈ range (k + 2),
        ∑ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ t), (cnt hmN S r : R) * z ^ r.val := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (ZMod m)))
      (t := (range (k + 2)).image (p ^ ·)) (g := fun r => r.val.gcd m)]
    · rw [sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
    · intro r _
      obtain ⟨t, ht, heq⟩ := hgcd_mem r
      exact mem_image.mpr ⟨t, ht, heq.symm⟩
  rw [hsum_gcd]
  have hconst_layer : ∀ t : ℕ, t ≤ k → ∀ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ t),
      cnt hmN S r = cnt hmN S ((p ^ t : ℕ) : ZMod m) := by
    intro t ht r hr
    have hgcd : r.val.gcd m = p ^ t := (mem_filter.mp hr).2
    have hpt_dvd : p ^ t ∣ r.val := hgcd ▸ Nat.gcd_dvd_left _ _
    let u0 := r.val / p ^ t
    have hcop_u : u0.Coprime (p ^ (k + 1 - t)) := by
      have hdiv := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right r.val hm_pos)
      rw [hgcd] at hdiv
      have hmdiv : m / p ^ t = p ^ (k + 1 - t) := by
        dsimp [m]
        exact Nat.pow_div (by omega) hp.pos
      rwa [hmdiv] at hdiv
    have hcop_m : u0.Coprime m := by
      have hnd : ¬ p ∣ u0 := by
        intro hpu
        have hp_dvd_pow : p ∣ p ^ (k + 1 - t) := dvd_pow_self p (by omega)
        have hp_dvd_1 : p ∣ 1 := hcop_u.gcd_eq_one ▸ Nat.dvd_gcd hpu hp_dvd_pow
        exact hp.not_dvd_one hp_dvd_1
      exact (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (k + 1)
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime u0 m).mpr hcop_m
    have hr_eq : r = (u : ZMod m) * ((p ^ t : ℕ) : ZMod m) := by
      rw [← ZMod.natCast_zmod_val r, ← Nat.mul_div_cancel' hpt_dvd, mul_comm, Nat.cast_mul, hu]
    rw [hr_eq]
    exact cnt_unit_mul hmN horbit u _
  have hvanish : ∀ t ∈ range k,
      ∑ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ t), (cnt hmN S r : R) * z ^ r.val = 0 := by
    intro t ht
    have htk : t < k := mem_range.mp ht
    have hrew : ∑ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ t),
        (cnt hmN S r : R) * z ^ r.val =
        (cnt hmN S ((p ^ t : ℕ) : ZMod m) : R) *
          ∑ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ t), z ^ r.val := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [hconst_layer t htk.le r hr]
    rw [hrew, ramanujan_prime_pow_zero hp htk hz, mul_zero]
  rw [sum_range_succ, sum_range_succ, sum_eq_zero hvanish, zero_add]
  have htop_layer : ∑ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ (k + 1)),
      (cnt hmN S r : R) * z ^ r.val = (cnt hmN S 0 : R) := by
    have hfilt : univ.filter (fun r : ZMod m => r.val.gcd m = p ^ (k + 1)) = {0} := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hgcd
        have hdvd : m ∣ r.val := by
          have h1 : r.val.gcd m ∣ r.val := Nat.gcd_dvd_left _ _
          rw [hgcd] at h1
          exact h1
        have hlt : r.val < m := ZMod.val_lt r
        have hv0 : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact ZMod.val_injective m (by simpa using hv0)
      · rintro rfl; simp [m]
    rw [hfilt, sum_singleton, ZMod.val_zero, pow_zero, mul_one]
  have hm_succ : m = p ^ k * p := pow_succ p k
  have hm_succ' : m = p * p ^ k := pow_succ' p k
  have hmid_layer : ∑ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ k),
      (cnt hmN S r : R) * z ^ r.val = -(cnt hmN S ((p ^ k : ℕ) : ZMod m) : R) := by
    have hrew : ∑ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ k),
        (cnt hmN S r : R) * z ^ r.val =
        (cnt hmN S ((p ^ k : ℕ) : ZMod m) : R) *
          ∑ r ∈ univ.filter (fun r : ZMod m => r.val.gcd m = p ^ k), z ^ r.val := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [hconst_layer k le_rfl r hr]
    rw [hrew]
    have hfilt : univ.filter (fun r : ZMod m => r.val.gcd m = p ^ k) =
        (Ico 1 p).image fun j : ℕ => ((j * p ^ k : ℕ) : ZMod m) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_Ico]
      constructor
      · intro hgcd
        have hdvd : p ^ k ∣ r.val := hgcd ▸ Nat.gcd_dvd_left _ _
        let j := r.val / p ^ k
        have hmul : p ^ k * j = r.val := Nat.mul_div_cancel' hdvd
        have hjp : j < p := by
          have hlt : r.val < m := ZMod.val_lt r
          rw [← hmul, hm_succ] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hj1 : 1 ≤ j := by
          by_contra h0
          have hj0 : j = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
          rw [hj0, mul_zero] at hmul
          rw [← hmul, Nat.gcd_zero_left] at hgcd
          have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
          change p ^ (k + 1) = p ^ k at hgcd
          omega
        exact ⟨j, ⟨hj1, hjp⟩, by rw [mul_comm, hmul, ZMod.natCast_zmod_val]⟩
      · rintro ⟨j, ⟨hj1, hjp⟩, rfl⟩
        have hlt : j * p ^ k < m := by
          rw [hm_succ']
          exact Nat.mul_lt_mul_of_pos_right hjp (pow_pos hp.pos k)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hm_succ', Nat.gcd_mul_right]
        have hcop : j.Coprime p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hjp)).symm
        rw [hcop.gcd_eq_one, one_mul]
    have hinj : Set.InjOn (fun j : ℕ => ((j * p ^ k : ℕ) : ZMod m)) (Ico 1 p) := by
      intro j1 hj1 j2 hj2 heq
      have hlt1 : j1 * p ^ k < m := by
        rw [hm_succ']
        exact Nat.mul_lt_mul_of_pos_right (mem_Ico.mp hj1).2 (pow_pos hp.pos k)
      have hlt2 : j2 * p ^ k < m := by
        rw [hm_succ']
        exact Nat.mul_lt_mul_of_pos_right (mem_Ico.mp hj2).2 (pow_pos hp.pos k)
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) hv
    rw [hfilt, sum_image hinj]
    have hsum_w : ∑ j ∈ Ico 1 p, z ^ (((j * p ^ k : ℕ) : ZMod m)).val = -1 := by
      let w := z ^ (p ^ k)
      have h1 : ∑ j ∈ Ico 1 p, z ^ (((j * p ^ k : ℕ) : ZMod m)).val = ∑ j ∈ Ico 1 p, w ^ j := by
        refine sum_congr rfl fun j hj => ?_
        have hlt : j * p ^ k < m := by
          rw [hm_succ']
          exact Nat.mul_lt_mul_of_pos_right (mem_Ico.mp hj).2 (pow_pos hp.pos k)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, mul_comm, pow_mul]
      rw [h1]
      have hw_pow : w ^ p = 1 := by
        dsimp [w]; rw [← pow_mul, ← pow_succ]; exact hz.pow_eq_one
      have hw_ne : w ≠ 1 := by
        intro hne
        have hdvd := hz.dvd_of_pow_eq_one (p ^ k) hne
        have hle := Nat.le_of_dvd (pow_pos hp.pos k) hdvd
        have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega
      have htot := geom_sum_eq_zero hw_pow hw_ne
      have hsplit : range p = insert 0 (Ico 1 p) := by
        ext j; simp only [mem_range, mem_insert, mem_Ico]; have := hp.pos; omega
      rw [hsplit, sum_insert (by simp), pow_zero] at htot
      exact eq_neg_of_add_eq_zero_right htot
    rw [hsum_w, mul_neg_one]
  rw [htop_layer, hmid_layer]
  have hstep := C_step hp hp2dN horbit (by omega : 1 ≤ k + 1) hkd
  have hCk := C_dvd hp hp2dN hSp horbit (by omega : k ≤ 2 * d)
  have hDk1 := D_dvd hp hp2dN horbit (by omega : 1 ≤ k + 1) hkd
  simp only [Nat.add_sub_cancel] at hstep hDk1
  have hrew : -(cnt hmN S ((p ^ k : ℕ) : ZMod m) : R) + (cnt hmN S 0 : R) =
      (cnt ((Nat.pow_dvd_pow p (by omega : k ≤ 2 * d)).trans hp2dN) S 0 : R) -
        (p : R) * (cnt hmN S ((p ^ k : ℕ) : ZMod m) : R) := by
    have hstepR : (cnt ((Nat.pow_dvd_pow p (by omega : k ≤ 2 * d)).trans hp2dN) S 0 : R) =
        (cnt hmN S 0 : R) + ((p - 1 : ℕ) : R) * (cnt hmN S ((p ^ k : ℕ) : ZMod m) : R) := by
      exact_mod_cast hstep
    rw [hstepR, Nat.cast_sub hp.one_le, Nat.cast_one]
    ring
  rw [hrew]
  have hle_exp : 2 * (d - k) ≤ 2 * d - k := by omega
  have hpow1 : p ^ (2 * (d - k)) ∣ cnt ((Nat.pow_dvd_pow p (by omega : k ≤ 2 * d)).trans hp2dN) S 0 :=
    (Nat.pow_dvd_pow p hle_exp).trans hCk
  have hpow2 : p ^ (2 * (d - k)) ∣ p * cnt hmN S ((p ^ k : ℕ) : ZMod m) := by
    have h1 : p ^ (2 * d - k) ∣ p * cnt hmN S ((p ^ k : ℕ) : ZMod m) := by
      have hsucc : p ^ (2 * d - k) = p * p ^ (2 * d - (k + 1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [hsucc]
      exact mul_dvd_mul_left p hDk1
    exact (Nat.pow_dvd_pow p hle_exp).trans h1
  obtain ⟨q1, hq1⟩ := hpow1
  obtain ⟨q2, hq2⟩ := hpow2
  refine ⟨(q1 : R) - (q2 : R), ?_⟩
  have hq1R : (cnt ((Nat.pow_dvd_pow p (by omega : k ≤ 2 * d)).trans hp2dN) S 0 : R) =
      (p : R) ^ (2 * (d - k)) * (q1 : R) := by exact_mod_cast hq1
  have hq2R : (p : R) * (cnt hmN S ((p ^ k : ℕ) : ZMod m) : R) =
      (p : R) ^ (2 * (d - k)) * (q2 : R) := by exact_mod_cast hq2
  rw [hq1R, hq2R, mul_sub]

end PrimePowerNorm


namespace PowerRamification

open Finset NumberField IsCyclotomicExtension Polynomial
open scoped NumberField
variable {R : Type} [CommRing R] [IsDomain R]
variable {p : ℕ} [NeZero p] {z : R}

private lemma splitPower {t : R} (ht : Prime t) (m n : ℕ) {a b : R}
    (h : t^(m+n) ∣ a*b) : t^m ∣ a ∨ t^n ∣ b := by
  have cancel {x y : R} (e : t*x ∣ t*y) : x ∣ y := by
    obtain ⟨k,hk⟩ := e
    rw [mul_assoc] at hk
    exact ⟨k,mul_left_cancel₀ ht.ne_zero hk⟩
  induction m generalizing n a b with
  | zero => simp
  | succ m ih =>
    induction n generalizing a b with
    | zero => simp
    | succ n ih' =>
      rw [← Nat.add_assoc, pow_succ'] at h
      rcases ht.dvd_or_dvd (dvd_trans (dvd_mul_right _ _) h) with ⟨x,hx⟩|⟨y,hy⟩
      · rw [hx,mul_assoc,show m+1+n=m+(n+1) by omega] at h
        rcases ih (n+1) (cancel h) with d|d
        · exact Or.inl (by rw [hx,pow_succ'];exact mul_dvd_mul_left _ d)
        · exact Or.inr d
      · rw [hy,mul_left_comm] at h
        rcases ih' (cancel h) with d|d
        · exact Or.inl d
        · exact Or.inr (by rw [hy,pow_succ'];exact mul_dvd_mul_left _ d)

omit [IsDomain R] in
private lemma transport {K : Type} [Field K] [CharZero K] (ι : R →+* K)
    (inj : Function.Injective ι) (hz : IsPrimitiveRoot z p)
    (gen : Algebra.adjoin ℤ {z}=⊤) {w : R} (hw : IsPrimitiveRoot w p) :
    ∃ σ : R →+* R, σ z=w := by
  let f := (aeval z : ℤ[X] →ₐ[ℤ] R).toRingHom
  let g := (aeval w : ℤ[X] →ₐ[ℤ] R).toRingHom
  have sur : Function.Surjective f := by
    rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at gen
    exact gen
  have le : RingHom.ker f ≤ RingHom.ker g := by
    intro P h
    change aeval z P = 0 at h
    change aeval w P = 0
    have pos := NeZero.pos p
    have e (x : R) : ι (aeval x P)=aeval (ι x) P := by
      clear h
      induction P using Polynomial.induction_on' with
      | add A B hA hB => rw [map_add,map_add,map_add,hA,hB]
      | monomial n r => simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,
          eq_intCast,map_intCast]
    apply inj
    rw [e,map_zero]
    have h' : aeval (ι z) P=0 := by rw [← e,h,map_zero]
    have rz := hz.map_of_injective inj
    have rw' := hw.map_of_injective inj
    apply aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd (rz.isIntegral pos) h')
    rw [← cyclotomic_eq_minpoly rz pos,cyclotomic_eq_minpoly rw' pos]
    exact minpoly.aeval _ _
  let G : {g : ℤ[X] →+* R // RingHom.ker f ≤ RingHom.ker g} := ⟨g,le⟩
  refine ⟨RingHom.liftOfSurjective f sur G,?_⟩
  have h := DFunLike.congr_fun (RingHom.liftOfSurjective_comp f sur G) X
  change RingHom.liftOfSurjective f sur G (aeval z (X : ℤ[X]))=aeval w X at h
  rwa [aeval_X,aeval_X] at h


open AddMonoidAlgebra in
private lemma coeffCompare {N p k m : ℕ} [NeZero N] [NeZero p] [NeZero m] [Fact p.Prime]
    (S : Finset (ZMod N)) (U V : ℤ[X])
    (e : (∑ x ∈ S, (X:ℤ[X])^(x.val % p^(k+1))) - (m:ℤ[X])*U =
      cyclotomic (p^(k+1)) ℤ * V)
    (i j : ℕ) (hi : i < p^(k+1)) (hj : j < p^(k+1)) (h : i%p^k=j%p^k) :
    (S.filter fun x => x.val%p^(k+1)=i).card % m =
    (S.filter fun x => x.val%p^(k+1)=j).card % m := by
  let n := p^(k+1)
  let t : (AddMonoidAlgebra (ZMod m) (ZMod n)) := single (1:ZMod n) 1
  let F : (AddMonoidAlgebra (ZMod m) (ZMod n)) := ∑ x ∈ S, t^(x.val % n)
  have tn : t^n=1 := by
    unfold t
    rw [single_pow,one_pow,nsmul_eq_mul,mul_one,ZMod.natCast_self,one_def]
  have tm : (m:(AddMonoidAlgebra (ZMod m) (ZMod n)))=0 := by
    have d := congrArg (algebraMap (ZMod m) (AddMonoidAlgebra (ZMod m) (ZMod n))) (ZMod.natCast_self m)
    simpa only [map_natCast,map_zero] using d
  have eq := congrArg (aeval t) e
  simp only [map_sub,map_sum,map_pow,aeval_X,map_mul,map_natCast,tm,zero_mul,sub_zero] at eq
  have eq' := congrArg (aeval t) (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p k)
  simp only [map_mul,map_sub,map_pow,aeval_X,map_one] at eq'
  change _ = t^n-1 at eq'
  rw [tn,sub_self] at eq'
  have fix : F*t^(p^k)=F := by
    apply sub_eq_zero.mp
    rw [← mul_sub_one]
    change F=aeval t _ * aeval t V at eq
    rw [eq,mul_right_comm,eq',zero_mul]
  have periodic (a : ℕ) : F*t^a=F*t^(a%p^k) := by
    have recu (b : ℕ) : F*(t^(p^k))^b=F := by
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ,← mul_assoc,ih,fix]
    calc
      _ = F*t^(a%p^k+p^k*(a/p^k)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,← mul_assoc,mul_right_comm,recu]
  have co (a b : ℕ) (hb : b < n) :
      (F*t^a).coeff ((a:ZMod n)+b) = ((S.filter fun x => x.val%n=b).card:ZMod m) := by
    rw [mul_comm]
    unfold t
    rw [single_pow,one_pow,nsmul_eq_mul,mul_one,coeff_single_mul_add,one_mul]
    unfold F t
    rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    have same (x : ZMod N) : ((↑(x.val%n):ZMod n) = ↑b) ↔ x.val%n=b := by
      rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_mod,Nat.mod_eq_of_lt hb]
    simp only [single_pow,nsmul_eq_mul,mul_one,one_pow,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,same]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change i < n at hi
  change j < n at hj
  have same := co j i hi
  rw [add_comm,periodic,h.symm,← periodic,co i j hj] at same
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp same.symm

omit [IsDomain R] in
private lemma kill {K : Type} [Field K] [CharZero K] (ι : R →+* K)
    (inj : Function.Injective ι) (hz : IsPrimitiveRoot z p) (P : ℤ[X]) (h : aeval z P = 0) :
    cyclotomic p ℤ ∣ P := by
  have e (x : R) : ι (aeval x P)=aeval (ι x) P := by
    clear h
    induction P using Polynomial.induction_on' with
    | add A B hA hB => rw [map_add,map_add,map_add,hA,hB]
    | monomial n r => simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,
        eq_intCast,map_intCast]
  have rz := hz.map_of_injective inj
  rw [cyclotomic_eq_minpoly rz (NeZero.pos p)]
  exact minpoly.isIntegrallyClosed_dvd (rz.isIntegral (NeZero.pos p)) (by rw [← e,h,map_zero])

private lemma conjugate {N n : ℕ} [NeZero N] [NeZero n] {z : R}
    (hz : IsPrimitiveRoot z n) (div : n ∣ N) (σ : R →+* R) (conj : σ z*z=1)
    (x : ZMod N) : σ (z^((-x).val % n))=z^(x.val % n) := by
  have red (a : ℕ) : z^(a%n)=z^a := by
    calc
      _ = z^(a%n)*(z^n)^(a/n) := by rw [hz.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [red,red]
  apply mul_right_cancel₀ (pow_ne_zero (-x).val (hz.ne_zero (NeZero.ne n)))
  rw [map_pow,← mul_pow,conj,one_pow,← pow_add]
  apply Eq.symm
  apply (hz.pow_eq_one_iff_dvd _).mpr
  apply div.trans
  rw [← ZMod.natCast_eq_zero_iff]
  simp

set_option maxHeartbeats 600000 in
theorem solve : ∀ (N p d k : ℕ) [NeZero N] [NeZero p], p.Prime → k < d → p^(k+1)∣N →
    ∀ S : Finset (ZMod N),
    (∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (z : R), IsPrimitiveRoot z (p^(k+1)) → (p:R)^(2*(d-k)) ∣ (∑ x ∈ S, z^(x.val % p^(k+1))) * (∑ x ∈ S, z^((-x).val % p^(k+1)))) →
    ∀ i j : ℕ, i < p^(k+1) → j < p^(k+1) → i%p^k=j%p^k →
      (S.filter fun x => x.val%p^(k+1)=i).card % p^(d-k) =
      (S.filter fun x => x.val%p^(k+1)=j).card % p^(d-k) := by
  intro N p d k _ _ hp _ div S norm
  have : Fact p.Prime := ⟨hp⟩
  let n := p^(k+1)
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (n:ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have : IsCyclotomicExtension {n} ℤ (𝓞 K) := IsCyclotomicExtension.ringOfIntegers
  let ζ := zeta n ℚ K
  have hz : IsPrimitiveRoot ζ (p^(k+1)) := zeta_spec n ℚ K
  let z := hz.toInteger
  have root : IsPrimitiveRoot z n := hz.toInteger_isPrimitiveRoot
  have gen := adjoin_primitive_root_eq_top (A:=ℤ) root
  have cop : (n-1).Coprime n := by
    have := NeZero.pos n
    exact (show (n-1).Coprime (n-1+1) by simp) |>.of_dvd_right (by rw [Nat.sub_add_cancel this])
  obtain ⟨σ,act⟩ := transport (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective root gen
    (root.pow_of_coprime _ cop)
  have conj : σ z*z=1 := by rw [act,← pow_succ,Nat.sub_add_cancel (NeZero.pos n),root.pow_eq_one]
  let r := Module.finrank ℚ K
  have ass : Associated ((z-1)^r) (p:𝓞 K) := by
    have h := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p k hz
    rw [Ideal.map_span,Set.image_singleton,map_natCast,Ideal.span_singleton_pow] at h
    exact Ideal.span_singleton_eq_span_singleton.mp h.symm
  let m := p^(d-k)
  have am : Associated ((z-1)^(r*(d-k))) (m:𝓞 K) := by
    rw [pow_mul,show (m:𝓞 K)=(p:𝓞 K)^(d-k) by simp [m]]
    obtain ⟨u,hu⟩ := ass
    exact ⟨u^(d-k), by rw [Units.val_pow_eq_pow_val,← mul_pow,hu]⟩
  let a := ∑ x ∈ S, z^(x.val % n)
  let b := ∑ x ∈ S, z^((-x).val % n)
  have sq : (m:𝓞 K)*(m:𝓞 K) ∣ a*b := by
    rw [← pow_two,show (m:𝓞 K)=(p:𝓞 K)^(d-k) by simp [m],← pow_mul,mul_comm (d-k)]
    exact norm (𝓞 K) z root
  have both : (z-1)^(r*(d-k)+r*(d-k)) ∣ a*b := by
    rw [pow_add]
    exact (mul_dvd_mul am.dvd am.dvd).trans sq
  have da : (m:𝓞 K) ∣ a := by
    rcases splitPower hz.zeta_sub_one_prime _ _ both with h|h
    · exact am.symm.dvd.trans h
    have eb : σ b=a := by
      unfold b a
      rw [map_sum]
      exact sum_congr rfl fun x _ => conjugate root div σ conj x
    simpa only [map_natCast,eb] using map_dvd σ (am.symm.dvd.trans h)
  obtain ⟨w,hw⟩ := da
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at gen
  obtain ⟨U,hU⟩ := gen w
  let P := ∑ x ∈ S, (X:ℤ[X])^(x.val % n)
  have van : aeval z (P-(m:ℤ[X])*U)=0 := by
    rw [map_sub,map_mul,map_natCast,hU,← hw]
    simp only [P,map_sum,map_pow,aeval_X,a,sub_self]
  obtain ⟨V,hV⟩ := kill (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective root _ van
  exact coeffCompare (k:=k) (p:=p) (m:=m) S U V hV

end PowerRamification

/-!
# Directed first moments at odd prime powers

The p children of every residue class modulo p^k have counts congruent
modulo p^(d-k). We show that the populations modulo p are divisible by p^d.
The increment of the centered representative 2*(x mod p^k)-p^k
is p^k*(2*j+1-p) on child j. Its contribution to the directed first
moment is zero modulo p^(2*d), since the neighboring populations differ
by a multiple of p^d and the centered digits sum to zero. At level one
the wraparound term is twice p times the two endpoint populations.
Reflection in 1 on the full power shows this term vanishes.
-/
namespace PowerMoment
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]


private lemma reflected {p l : ℕ} (pp : p.Prime) (hp : 2<p)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (d : p ∣ N) (d2 : p^(l+1) ∣ N) :
    let f := ZMod.castHom d (ZMod p)
    let g := ZMod.castHom d2 (ZMod (p^(l+1)))
    let P := fun u => (S ×ˢ S).filter fun z => f z.1 - f z.2 = u
    (∑ z ∈ P 1, (g z.1 - g z.2)) = ((P 1).card : ZMod (p^(l+1))) := by
  let : Fact p.Prime := ⟨pp⟩
  intro f g P
  have dp : p ∣ p^(l+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  let a := ZMod.castHom dp (ZMod p)
  let A := univ.filter fun y => a y = 1
  let h := fun z : ZMod N × ZMod N => g z.1 - g z.2
  have link (z) : a (h z) = f z.1 - f z.2 := by
    change a (g z.1 - g z.2) = _
    rw [map_sub,← RingHom.comp_apply,← RingHom.comp_apply,ZMod.castHom_comp]
  have mem (z) (hz : z ∈ P 1) : h z ∈ A :=
    mem_filter.mpr ⟨mem_univ _,(link z).trans (mem_filter.mp hz).2⟩
  have freqA (y) (hy : y ∈ A) :
      ((P 1).filter (fun z => h z=y)).card = freq g S 1 := by
    have one : a y = 1 := (mem_filter.mp hy).2
    have unit : IsUnit y := by
      have eq : (y.val:ZMod p)=1 := by rw [← map_natCast a,ZMod.natCast_zmod_val,one]
      have cp := (ZMod.isUnit_iff_coprime y.val p).mp (by rw [eq]; exact isUnit_one)
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime y.val (p^(l+1))).mpr (cp.pow_right (l+1))
    rw [← equal d2 us y unit]
    unfold freq
    change _=((S ×ˢ S).filter fun z => g (z.1-z.2)=y).card
    congr 1
    ext z
    simp only [P,mem_filter,map_sub,← link]
    change ((_ ∧ a (h z)=1) ∧ h z=y) ↔ _ ∧ h z=y
    grind
  have inv : ∑ y ∈ A, (2-y) = ∑ y ∈ A, y := by
    refine sum_bij' (fun y _ => 2-y) (fun y _ => 2-y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intro y hy
      simp only [A,mem_filter,mem_univ,true_and,map_sub,map_ofNat,(mem_filter.mp hy).2]
      ring
    · intros; abel
    · intros; abel
    · intros; rfl
  have mean : ∑ y ∈ A, y = (A.card : ZMod (p^(l+1))) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at inv
    have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two pp).mpr hp.ne
    have u := (ZMod.isUnit_iff_coprime 2 (p^(l+1))).mpr (cp.pow_right (l+1))
    apply u.mul_right_inj.mp
    push_cast
    linear_combination -inv
  have count : (P 1).card = A.card * freq g S 1 := by
    rw [card_eq_sum_card_fiberwise mem,← smul_eq_mul,← sum_const]
    exact sum_congr rfl freqA
  change ∑ z ∈ P 1, h z = _
  rw [← sum_fiberwise_of_maps_to mem h,count,Nat.cast_mul,mul_comm,← mean,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← freqA y hy,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun z hz => (mem_filter.mp hz).2



variable {p d : ℕ} [NeZero p]

private def levels (S : Finset (ZMod N)) (p d : ℕ) :=
  ∀ k : ℕ, k<d → ∀ i j : ℕ, i<p^(k+1) → j<p^(k+1) → i%p^k=j%p^k →
    (S.filter fun x => x.val%p^(k+1)=i).card % p^(d-k) =
    (S.filter fun x => x.val%p^(k+1)=j).card % p^(d-k)

private lemma center_sum (p : ℕ) (hp : 0<p) (m : ℕ) :
    (∑ j ∈ range p, (2*(j:ZMod m)+1-p))=0 := by
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul,← Nat.cast_sum]
  have e := congrArg (fun x : ℕ => (x:ZMod m)) (sum_range_id_mul_two p)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hp,Nat.cast_one] at e
  linear_combination e

omit [NeZero p] in
private lemma transfer {k u v : ℕ}
    (h : u%p^(d-k)=v%p^(d-k)) (z : ZMod (p^(2*d))) (hz : (p:ZMod (p^(2*d)))^d*z=0) :
    (u:ZMod (p^(2*d)))*p^k*z = v*p^k*z := by
  have E : (p:ZMod (p^(2*d)))^(d-k)*p^k*z=0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ d-k+k)
    rw [← pow_add,ha,pow_add,mul_right_comm,hz,zero_mul]
  have red (w : ℕ) : (w:ZMod (p^(2*d)))*p^k*z = (↑(w%p^(d-k)):ZMod (p^(2*d)))*p^k*z := by
    have e := congrArg (fun n : ℕ => (n:ZMod (p^(2*d)))) (Nat.mod_add_div w (p^(d-k)))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at e
    linear_combination - (p:ZMod (p^(2*d)))^k*z*e + (↑(w/p^(d-k)):ZMod (p^(2*d)))*E
  rw [red u,h,red v]

private def step (p d k : ℕ) (x : ZMod N) : ZMod (p^(2*d)) :=
  2*↑(x.val%p^k) - (p:ZMod (p^(2*d)))^k

omit [NeZero N] in
private lemma digit (hv : levels S p d) (W : ZMod p → ZMod (p^(2*d)))
    (hw : ∀ i, (p:ZMod (p^(2*d)))^d*W i=0)
    (k : ℕ) (lo : 0<k) :
    (∑ x ∈ S, step p d (k+1) x * W ↑x.val) =
      ∑ x ∈ S, step p d k x * W ↑x.val := by
  have hp := NeZero.pos p
  let m := p^k
  let r (x : ZMod N) := x.val % p^(k+1)
  let F (x : ZMod N) := (r x % m,r x / m)
  have size (i j : ℕ) (a : i < m) (b : j<p) : i+m*j < p^(k+1) := by
    have z := Nat.mul_le_mul_left m b
    change m*(j+1) ≤ m*p at z
    rw [Nat.mul_add,mul_one] at z
    rw [pow_succ]
    change i+m*j < m*p
    omega
  have modm (x : ZMod N) : r x%m=x.val%m := Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ k))
  have mem : ∀ x∈S, F x∈range m ×ˢ range p := by
    intro x _
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp _)),mem_range.mpr ?_⟩
    change r x/m < p
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp _),mul_comm]
    simpa only [m,r,pow_succ] using Nat.mod_lt x.val (pow_pos hp (k+1))
  rw [← sub_eq_zero,← sum_sub_distrib,← sum_fiberwise_of_maps_to mem,sum_product]
  refine sum_eq_zero fun i h => ?_
  have hi' := mem_range.mp h
  let U (j) := (S.filter fun x => r x=i+m*j).card
  have s (j : ℕ) (hj : j∈range p) :
      ∑ x ∈ S with F x=(i,j),
          (step p d (k+1) x * W ↑x.val - step p d k x * W ↑x.val) =
        (U 0:ZMod (p^(2*d)))*p^k*W ↑i*(2*j+1-p) := by
    have e : (S.filter fun x => F x=(i,j))=(S.filter fun x => r x=i+m*j) := by
      ext x
      simp only [mem_filter,F,Prod.mk.injEq]
      have h := Nat.mod_add_div (r x) m
      refine and_congr_right fun _ => ⟨fun ⟨a,b⟩ => by rw [← a,← b,h],fun a => ?_⟩
      rw [a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi',
        Nat.add_mul_div_left _ _ (pow_pos hp _),Nat.div_eq_of_lt hi',zero_add]
      exact ⟨rfl,rfl⟩
    have val (x : ZMod N) (he : r x=i+m*j) :
        step p d (k+1) x * W ↑x.val - step p d k x * W ↑x.val =
        (p:ZMod (p^(2*d)))^k*W ↑i*(2*j+1-p) := by
      have ex : x.val % m=i := by
        rw [← modm,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi']
      have co : (x.val:ZMod p)=i := by
        rw [← ex, ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_mod_of_dvd _ (show p∣m from dvd_pow_self p (by omega))).symm
      simp only [step,co,show x.val%p^(k+1)=i+p^k*j from he,show x.val%p^k=i from ex,
        Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      ring
    have con : U j%p^(d-k)=U 0%p^(d-k) := by
      by_cases hi : k<d
      · exact hv k hi _ _ (size i j hi' (mem_range.mp hj))
          (size i 0 hi' hp) (by change _ % m=_ % m; simp)
      · simp [Nat.sub_eq_zero_of_le (not_lt.mp hi),Nat.mod_one]
    rw [e,sum_congr rfl (fun x hx => val x (mem_filter.mp hx).2),
      sum_const,nsmul_eq_mul]
    change (U j:ZMod (p^(2*d)))*_ = _
    rw [← transfer con _ (hw ↑i)]
    ring
  rw [sum_congr rfl s,← mul_sum,center_sum p hp,mul_zero]
private def w (S : Finset (ZMod N)) (i : ZMod p) :=
  (S.filter fun x => (x.val:ZMod p)=i).card

private def pairs (S : Finset (ZMod N)) (p : ℕ) [NeZero p] :=
  (S ×ˢ S).filter fun z => (z.1.val:ZMod p)-z.2.val=1

omit [NeZero N] in
private lemma form (i : ZMod p) :
    w S i=(S.filter fun x => x.val%p=i.val).card := by
  unfold w
  congr 1
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ => ⟨fun e => by rw [← e,ZMod.val_natCast],fun e => ?_⟩
  rw [← ZMod.natCast_mod x.val p,e,ZMod.natCast_zmod_val]

omit [NeZero N] in
private lemma equal_w (hv : levels S p d) (hd : 0<d) (i j : ZMod p) :
    w S i % p^d=w S j % p^d := by
  rw [form,form]
  simpa only [zero_add,pow_one,Nat.sub_zero] using
    hv 0 hd i.val j.val (by simpa using ZMod.val_lt i) (by simpa using ZMod.val_lt j) (by simp [Nat.mod_one])

omit [NeZero N] in
private lemma directed (S : Finset (ZMod N)) (p d : ℕ) [NeZero p]
    (V : ZMod N → ZMod (p^(2*d))) :
    ∑ z ∈ pairs S p, (V z.1-V z.2) =
      ∑ x ∈ S, V x*((w S ((x.val:ZMod p)-1):ZMod (p^(2*d)))-w S ((x.val:ZMod p)+1)) := by
  rw [pairs,sum_filter,sum_product]
  have e (x y : ZMod N) :
      (if (x.val:ZMod p)-y.val=1 then V x-V y else 0)=
      (if (y.val:ZMod p)=x.val-1 then V x else 0) -
      (if (x.val:ZMod p)=y.val+1 then V y else 0) := by
    have e1 : (y.val:ZMod p)=x.val-1 ↔ (x.val:ZMod p)-y.val=1 := by
      constructor <;> intro i <;> linear_combination -i
    have e2 : (x.val:ZMod p)=y.val+1 ↔ (x.val:ZMod p)-y.val=1 := by
      constructor <;> intro i <;> linear_combination i
    simp only [e1,e2]
    split <;> simp
  simp_rw [e,sum_sub_distrib]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold w
  ring

omit [NeZero N] in
private lemma replace_moment (hv : levels S p d) (hd : 0<d) :
    (∑ z ∈ pairs S p, (step p d (2*d) z.1-step p d (2*d) z.2)) =
    ∑ z ∈ pairs S p, (step p d 1 z.1-step p d 1 z.2) := by
  let W (i : ZMod p) := (w S (i-1):ZMod (p^(2*d)))-w S (i+1)
  have hw (i : ZMod p) : (p:ZMod (p^(2*d)))^d * W i=0 := by
    have e : w S (i-1) ≡ w S (i+1) [MOD p^d] := equal_w hv hd _ _
    have c := e.mul_left' (p^d)
    rw [← pow_add,← two_mul,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_pow] at c
    unfold W
    rw [mul_sub,c,sub_self]
  rw [directed,directed]
  have ind (j : ℕ) (hj : 0<j) :
      (∑ x ∈ S, step p d j x * W ↑x.val) = ∑ x ∈ S, step p d 1 x * W ↑x.val := by
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k; rfl
      · exact (digit hv W hw k (by omega)).trans (ih (by omega))
  exact ind (2*d) (by omega)
-- Adapted from the first-power MomentWrap argument of Codex 4e1cd5b1.
private lemma val_sub_pred_val {p : ℕ} [NeZero p] (hp : p.Prime) (i : ZMod p) :
    (i.val : ZMod (p ^ (2*d))) - ((i - 1).val : ZMod (p ^ (2*d))) =
      if i = 0 then 1 - (p : ZMod (p ^ (2*d))) else 1 := by
  have hp1 : 1 ≤ p := hp.one_le
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl, ZMod.val_zero, Nat.cast_zero, zero_sub, zero_sub]
    have hneg1 : (-1 : ZMod p).val = p - 1 := by
      have h1 : ((-1 : ZMod p) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hp1, Nat.cast_one, ZMod.natCast_self, zero_sub]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hneg1, Nat.cast_sub hp1, Nat.cast_one]
    ring
  · rw [if_neg hi]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero i).mp h)
    have hlt : i.val < p := i.val_lt
    have hpred : (i - 1).val = i.val - 1 := by
      have h1 : i - 1 = ((i.val - 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hpred, Nat.cast_sub hpos, Nat.cast_one]
    ring

omit [NeZero N] in
private lemma wrap (S : Finset (ZMod N)) (hp : p.Prime) (d : ℕ) :
    (∑ z ∈ pairs S p, (step p d 1 z.1-step p d 1 z.2)) =
      2*((pairs S p).card:ZMod (p^(2*d))) -
      2*p*↑(w S (0:ZMod p)*w S (-1:ZMod p)) := by
  have point (z) (hz : z ∈ pairs S p) :
      step p d 1 z.1-step p d 1 z.2 =
        2-(if (z.1.val:ZMod p)=0 then (2:ZMod (p^(2*d)))*p else 0) := by
    have e : (z.2.val:ZMod p)=z.1.val-1 := by
      have h : (z.1.val:ZMod p)-z.2.val=1 := (mem_filter.mp hz).2
      linear_combination -h
    have h := val_sub_pred_val (d:=d) hp (z.1.val:ZMod p)
    rw [← e,ZMod.val_natCast,ZMod.val_natCast] at h
    simp only [step,pow_one]
    split_ifs at * <;> linear_combination 2*h
  have shape : ((pairs S p).filter fun z => (z.1.val:ZMod p)=0) =
      (S.filter fun x => (x.val:ZMod p)=0) ×ˢ (S.filter fun x => (x.val:ZMod p)= -1) := by
    ext z
    simp only [pairs,mem_filter,mem_product]
    have h : (z.1.val:ZMod p)=0 → ((z.1.val:ZMod p)-z.2.val=1 ↔ (z.2.val:ZMod p)= -1) := by
      intro h;rw [h,zero_sub,neg_eq_iff_eq_neg]
    grind
  rw [sum_congr rfl point,sum_sub_distrib,← sum_filter,shape,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_product]
  unfold w
  ring

private lemma high (S : Finset (ZMod N)) (hp : p.Prime) (op : 2<p) (hd : 0<d)
    (div : p^(2*d)∣N) (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    (∑ z ∈ pairs S p, (step p d (2*d) z.1-step p d (2*d) z.2)) =
    2*((pairs S p).card:ZMod (p^(2*d))) := by
  have dp := (dvd_pow_self p (by omega : 2*d≠0)).trans div
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom div (ZMod (p^(2*d)))
  have v : ∑ z ∈ pairs S p, (g z.1-g z.2) = ((pairs S p).card:ZMod (p^(2*d))) := by
    have h : pairs S p = (S ×ˢ S).filter fun z => f z.1-f z.2=1 := by
      have e (x : ZMod N) : (x.val:ZMod p)=f x := by rw [← map_natCast f,ZMod.natCast_zmod_val]
      simp only [pairs,e]
    rw [h]
    generalize hg : 2*d=m at div g ⊢
    cases m with
    | zero => omega
    | succ l => exact reflected hp op us dp div
  rw [← v,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have e (x : ZMod N) : (x.val:ZMod (p^(2*d)))=g x := by rw [← map_natCast g,ZMod.natCast_zmod_val]
  simp only [step,ZMod.natCast_mod,e]
  ring
omit [NeZero p] in
private lemma either_dvd (hp : p.Prime) (x y : ℕ) (e : p^(2*d)∣p*(x*y)) :
    p^d∣x ∨ p^d∣y := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  have h := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hp.ne_zero (mul_ne_zero hx hy))).mp e
  rw [Nat.factorization_mul hp.ne_zero (mul_ne_zero hx hy),Nat.factorization_mul hx hy,
    Finsupp.add_apply,Finsupp.add_apply,Nat.Prime.factorization_self hp] at h
  rw [hp.pow_dvd_iff_le_factorization hx,hp.pow_dvd_iff_le_factorization hy]
  omega

theorem solve :
    ∀ (N p d : ℕ) [NeZero N] [NeZero p], p.Prime → 2<p → 0<d → p^(2*d)∣N →
    ∀ S : Finset (ZMod N), (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ k : ℕ, k<d → ∀ i j : ℕ, i<p^(k+1) → j<p^(k+1) → i%p^k=j%p^k →
      (S.filter fun x => x.val%p^(k+1)=i).card % p^(d-k) =
      (S.filter fun x => x.val%p^(k+1)=j).card % p^(d-k)) →
    ∀ i : ℕ, p^d ∣ (S.filter fun x => x.val%p=i).card := by
  intro N p d _ _ hp op hd div S us hv i
  have equ := replace_moment (show levels S p d from hv) hd
  rw [high S hp op hd div us,wrap S hp d] at equ
  have h : p^(2*d) ∣ p*(w S (0:ZMod p)*w S (-1:ZMod p)) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr op.ne
    apply ((ZMod.isUnit_iff_coprime 2 (p^(2*d))).mpr (cp.pow_right _)).mul_right_inj.mp
    rw [mul_zero,Nat.cast_ofNat,Nat.cast_mul]
    linear_combination equ
  obtain ⟨j,hj⟩ : ∃ j : ZMod p, p^d ∣ w S j := by
    rcases either_dvd hp _ _ h with r|r
    · exact ⟨0,r⟩
    · exact ⟨-1,r⟩
  by_cases hi : i<p
  · have eq : w S j ≡ w S (i:ZMod p) [MOD p^d] := equal_w hv hd _ _
    have z := (eq.dvd_iff dvd_rfl).mp hj
    rwa [form,ZMod.val_natCast,Nat.mod_eq_of_lt hi] at z
  · have e : (S.filter fun x => x.val%p=i)=∅ := by
      ext x
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun q => hi (q.2 ▸ Nat.mod_lt x.val hp.pos)
    simp [e]
end PowerMoment

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

theorem FullPopulation : ∀ (N p d : ℕ) [NeZero N] [NeZero p], p.Prime → 2 < p → 0 < d → p^(2*d)∣N →
    ∀ S : Finset (ZMod N), p^d∣S.card → (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ i : ℕ, p^d ∣ (S.filter fun x => x.val%p=i).card := by
  intro N p d _ _ hp odd pos dn S ds us
  apply PowerMoment.solve N p d hp odd pos dn S us
  intro k hk
  exact PowerRamification.solve N p d k hp hk ((pow_dvd_pow p (by omega : k+1 ≤ 2*d)).trans dn)
    S (PrimePowerNorm.norm_dvd N p d hp odd pos dn S ds us k hk)



/-!
For a prime power entirely on one side, lift the three-axis description
to the full prime power. Bound both unit mass and every projected collision
count by a common central population.

Codex 4e1cd5b1, adapting the simple-factor geometry of Antigravity 62c1c436
and the earlier joint axes argument with Codex d6d80914.
-/
namespace Unsplit
namespace Arms
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
private lemma castHom_units_surjective {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : (ZMod m)ˣ) : ∃ u : (ZMod N)ˣ, ZMod.castHom hmN (ZMod m) (u : ZMod N) = (w : ZMod m) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hm0 : m ≠ 0 := NeZero.ne m
  have hsub : m.primeFactors ⊆ N.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans hmN, hN0⟩
  let A := ∏ p ∈ m.primeFactors, p ^ (N.factorization p)
  let B := ∏ p ∈ N.primeFactors \ m.primeFactors, p ^ (N.factorization p)
  have hAB : A * B = N := by
    dsimp [A, B]
    rw [mul_comm, Finset.prod_sdiff hsub]
    exact Nat.prod_factorization_pow_eq_self hN0
  have hcopAB : A.Coprime B := by
    dsimp [A, B]
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
    have hne : p ≠ r := fun h => (mem_sdiff.mp hr).2 (h ▸ hp)
    exact (((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow_left _).pow_right _
  have hmA : m ∣ A := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    dsimp [A]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hm0 hN0).mpr hmN p)
  have hA0 : A ≠ 0 := by intro h; rw [h, zero_mul] at hAB; exact hN0 hAB.symm
  have hB0 : B ≠ 0 := by intro h; rw [h, mul_zero] at hAB; exact hN0 hAB.symm
  have : NeZero A := ⟨hA0⟩
  have : NeZero B := ⟨hB0⟩
  have hw_cop_m : (w : ZMod m).val.Coprime m :=
    (ZMod.isUnit_iff_coprime (w : ZMod m).val m).mp (by rw [ZMod.natCast_zmod_val]; exact w.isUnit)
  have hw_cop_A : (w : ZMod m).val.Coprime A := by
    dsimp [A]
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    exact (hw_cop_m.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)).pow_right _
  have hunitA : IsUnit (((w : ZMod m).val : ZMod A)) :=
    (ZMod.isUnit_iff_coprime _ A).mpr hw_cop_A
  let e : ZMod (A * B) ≃+* ZMod A × ZMod B := ZMod.chineseRemainder hcopAB
  let eN : ZMod N ≃+* ZMod A × ZMod B := (ZMod.ringEquivCongr hAB.symm).trans e
  let a0 : ZMod A × ZMod B := (((w : ZMod m).val : ZMod A), (1 : ZMod B))
  have ha0_unit : IsUnit a0 := by
    rw [Prod.isUnit_iff]
    exact ⟨hunitA, isUnit_one⟩
  have hu_unit : IsUnit (eN.symm a0) := ha0_unit.map eN.symm.toRingHom
  obtain ⟨u, hu⟩ := hu_unit
  refine ⟨u, ?_⟩
  have hfA : ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N) =
      ((w : ZMod m).val : ZMod A) := by
    have hcomp : ∀ z : ZMod N, ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) z = (eN z).1 := by
      intro z
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]
      rfl
    rw [hcomp, hu, eN.apply_symm_apply]
  have hfactor : ZMod.castHom hmN (ZMod m) (u : ZMod N) =
      ZMod.castHom hmA (ZMod m) (ZMod.castHom (⟨B, hAB.symm⟩ : A ∣ N) (ZMod A) (u : ZMod N)) := by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [hfactor, hfA, map_natCast, ZMod.natCast_zmod_val]

private lemma nu_eq_of_gcd {N : ℕ} [NeZero N] {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) (y : ZMod N) :
    nu X y = nu X ((y.val.gcd N : ℕ) : ZMod N) := by
  let d := y.val.gcd N
  let m := N / d
  let q := y.val / d
  have hdN : d ∣ N := Nat.gcd_dvd_right y.val N
  have hdy : d ∣ y.val := Nat.gcd_dvd_left y.val N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdN) hd_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hmN : m ∣ N := Nat.div_dvd_of_dvd hdN
  have hcop : q.Coprime m := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨w, hw⟩ := (ZMod.isUnit_iff_coprime q m).mpr hcop
  obtain ⟨u, hu⟩ := castHom_units_surjective hmN w
  have huq : (((u : ZMod N).val : ℕ) : ZMod m) = (q : ZMod m) := by
    have h1 : ZMod.castHom hmN (ZMod m) (u : ZMod N) = (q : ZMod m) := hu.trans hw
    rw [← ZMod.natCast_zmod_val (u : ZMod N), map_natCast] at h1
    exact h1
  have hmodeq : (u : ZMod N).val ≡ q [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ m).mp huq
  have hmodeq_mul : (u : ZMod N).val * d ≡ q * d [MOD m * d] := by
    change (u : ZMod N).val * d % (m * d) = q * d % (m * d)
    rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
    exact congrArg (· * d) hmodeq
  rw [Nat.div_mul_cancel hdN, Nat.div_mul_cancel hdy] at hmodeq_mul
  have hmul_eq : (u : ZMod N) * (d : ZMod N) = y := by
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ N).mpr hmodeq_mul
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    exact hcast
  conv_lhs => rw [← hmul_eq]
  exact horbit u (d : ZMod N)

private lemma prim_split {N p : ℕ} {S : Finset (ZMod N)} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1 : ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t, ht, ne⟩ := bad
  refine ⟨t, ht, fun h => ne ?_⟩
  change f (t - x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma triple_residues {N r : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hr : r.Prime) (big : 5 ≤ r) (d : r ∣ N)
    (non : S.Nonempty) (hs : IsPrimitive S)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) :
    let f := ZMod.castHom d (ZMod r)
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c := by
  let f := ZMod.castHom d (ZMod r)
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨a, ha⟩ := non
  obtain ⟨b, hb, hb'⟩ := prim_split hr d hs (x := a)
  have ne : f a - f b ≠ 0 := sub_ne_zero.mpr hb'.symm
  have two : (2 : ZMod r) ≠ 0 := by
    exact_mod_cast (show ((2 : ℕ) : ZMod r) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : (3 : ZMod r) ≠ 0 := by
    exact_mod_cast (show ((3 : ℕ) : ZMod r) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨u, hu⟩ := castHom_units_surjective d (Units.mk0 _ two)
  have u2 : f u = 2 := hu
  have v : 0 < nu S (↑u * (a - b)) := by
    rw [orbit]
    exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
  obtain ⟨⟨c, e⟩, m⟩ := card_pos.mp v
  obtain ⟨m, ce⟩ := mem_filter.mp m
  obtain ⟨hc, he⟩ := mem_product.mp m
  have W : 2 * (f a - f b) = f c - f e := by
    change ↑u * (a - b) = c - e at ce
    have H := congrArg f ce
    rwa [map_mul, u2, map_sub, map_sub] at H
  refine ⟨a, ha, b, hb, ?_⟩
  by_contra! h
  have alt (x) (hx : x ∈ S) : f a = f x ∨ f b = f x := by
    by_cases w : f a = f x
    · exact .inl w
    exact .inr (h x hx hb'.symm w)
  rcases alt c hc with k | k <;> rcases alt e he with l | l <;> rw [← k, ← l] at W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W
  · exact ne (by linear_combination W)
  · apply mul_ne_zero three ne
    linear_combination W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W

private lemma center_axes {I A B C : Type} (f : I → A) (g : I → B) (h : I → C)
    (nonf : ∀ a, ∃ b, f b ≠ f a) (nong : ∀ a, ∃ b, g b ≠ g a)
    (pair : ∀ x y, f x = f y ∨ g x = g y ∨ h x = h y)
    (tri : ∃ a b c, h a ≠ h b ∧ h a ≠ h c ∧ h b ≠ h c) :
    ∃ x y z, ∀ i, (f i = x ∧ g i = y) ∨ (f i = x ∧ h i = z) ∨ (g i = y ∧ h i = z) := by
  have twin : ∃ a b, f a = f b ∧ g a = g b ∧ h a ≠ h b := by
    obtain ⟨a, b, c, ab, ac, bc⟩ := tri
    obtain ⟨d, hd⟩ := nonf a
    obtain ⟨e, he⟩ := nong a
    by_contra! bad
    have := bad a b
    have := bad a c
    have := bad b c
    have := pair e a
    have := pair e b
    have := pair e c
    have := pair d a
    have := pair d b
    have := pair d c
    have := pair a b
    have := pair a c
    have := pair b c
    clear nonf nong pair bad
    grind
  obtain ⟨a, b, fac, gac, hab⟩ := twin
  obtain ⟨c, hc⟩ := nonf a
  obtain ⟨d, hd⟩ := nong a
  have cover (i) : f i = f a ∨ g i = g a := by
    have := pair i a
    have := pair i b
    grind
  refine ⟨f a, g a, h c, fun i => ?_⟩
  grind

/-- Unified three-axes structure for `S`: center `(x0, y0)` mod `(p, q)` with constant `r`-residue
`zP` on the `p`-off-center arm and `zQ` on the `q`-off-center arm. -/
private def ThreeAxes {N p q r : ℕ} (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    (S : Finset (ZMod N)) (x0 : ZMod p) (y0 : ZMod q) (zP zQ : ZMod r) : Prop :=
  let fp := ZMod.castHom hpN (ZMod p)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  ∀ x ∈ S,
    (fp x = x0 ∧ fq x = y0) ∨
    (fp x ≠ x0 ∧ fq x = y0 ∧ fr x = zP) ∨
    (fp x = x0 ∧ fq x ≠ y0 ∧ fr x = zQ)

private lemma axes_of_nu1_zero {N M p q r a b k : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hM : M = p ^ a * q ^ b) (hN : N = M * r^k)
    (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty) (hprim : IsPrimitive S)
    (horb : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (hnu1 : nu S 1 = 0) :
    ∃ (x0 : ZMod p) (y0 : ZMod q) (z0 : ZMod r), ThreeAxes hpN hqN hrN S x0 y0 z0 z0 := by
  let fp := ZMod.castHom hpN (ZMod p)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
  have hpair : ∀ x ∈ S, ∀ y ∈ S, fp x = fp y ∨ fq x = fq y ∨ fr x = fr y := by
    intro x hx y hy
    by_contra hno
    push Not at hno
    obtain ⟨hnp, hnq, hnr⟩ := hno
    have hndiv : ∀ (l : ℕ) (hl : l.Prime) (hlN : l ∣ N),
        ZMod.castHom hlN (ZMod l) x ≠ ZMod.castHom hlN (ZMod l) y → ¬ l ∣ (x - y).val := by
      intro l _ hlN hne hdiv
      apply hne
      have h0 : ZMod.castHom hlN (ZMod l) (x - y) = 0 := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdiv
      rwa [map_sub, sub_eq_zero] at h0
    have hcop_p : (x - y).val.Coprime (p ^ a) :=
      (hp.coprime_iff_not_dvd.mpr (hndiv p hp hpN hnp)).symm.pow_right a
    have hcop_q : (x - y).val.Coprime (q ^ b) :=
      (hq.coprime_iff_not_dvd.mpr (hndiv q hq hqN hnq)).symm.pow_right b
    have hcop_r : (x - y).val.Coprime r :=
      (hr.coprime_iff_not_dvd.mpr (hndiv r hr hrN hnr)).symm
    have hgcd1 : (x - y).val.gcd N = 1 := by
      have hg : (x - y).val.gcd N = (x - y).val.gcd (p ^ a * q ^ b * r^k) :=
        congrArg (Nat.gcd _) (hN.trans (by rw [hM]))
      rw [hg]
      exact ((hcop_p.mul_right hcop_q).mul_right (hcop_r.pow_right k)).gcd_eq_one
    have hpos : 0 < nu S (x - y) := by
      unfold nu
      exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
    rw [nu_eq_of_gcd horb (x - y), hgcd1, Nat.cast_one, hnu1] at hpos
    omega
  have hnon_p : ∀ i : {x // x ∈ S}, ∃ j : {x // x ∈ S}, fp j.1 ≠ fp i.1 := by
    intro ⟨x, hx⟩
    obtain ⟨t, ht, hne⟩ := prim_split hp hpN hprim (x := x)
    exact ⟨⟨t, ht⟩, hne⟩
  have hnon_q : ∀ i : {x // x ∈ S}, ∃ j : {x // x ∈ S}, fq j.1 ≠ fq i.1 := by
    intro ⟨x, hx⟩
    obtain ⟨t, ht, hne⟩ := prim_split hq hqN hprim (x := x)
    exact ⟨⟨t, ht⟩, hne⟩
  have hnon_r : ∀ i : {x // x ∈ S}, ∃ j : {x // x ∈ S}, fr j.1 ≠ fr i.1 := by
    intro ⟨x, hx⟩
    obtain ⟨t, ht, hne⟩ := prim_split hr hrN hprim (x := x)
    exact ⟨⟨t, ht⟩, hne⟩
  have hraw : ∃ (x0 : ZMod p) (y0 : ZMod q) (z0 : ZMod r),
      ∀ x ∈ S, (fp x = x0 ∧ fq x = y0) ∨ (fp x = x0 ∧ fr x = z0) ∨ (fq x = y0 ∧ fr x = z0) := by
    by_cases hq5 : 5 ≤ q
    · obtain ⟨a1, ha1, b1, hb1, c1, hc1, h1, h2, h3⟩ :=
        triple_residues hq hq5 hqN hSne hprim horb
      obtain ⟨x0, z0, y0, hall⟩ := center_axes
        (fun i : {x // x ∈ S} => fp i.1) (fun i => fr i.1) (fun i => fq i.1)
        hnon_p hnon_r
        (fun i j => by
          rcases hpair i.1 i.2 j.1 j.2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h))
        ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, h1, h2, h3⟩
      refine ⟨x0, y0, z0, fun x hx => ?_⟩
      rcases hall ⟨x, hx⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inr (Or.inl ⟨h1', h2'⟩)
      · exact Or.inl ⟨h1', h2'⟩
      · exact Or.inr (Or.inr ⟨h2', h1'⟩)
    · have hq_ne4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      have hp2 : p = 2 := by have := hp.two_le; have := hq.two_le; omega
      have hq3 : q = 3 := by have := hp.two_le; have := hq.two_le; omega
      have hr5 : 5 ≤ r := by
        have := hr.two_le
        by_contra hlt
        have : r = 4 := by omega
        rw [this] at hr
        exact absurd hr (by decide)
      obtain ⟨a1, ha1, b1, hb1, c1, hc1, h1, h2, h3⟩ :=
        triple_residues hr hr5 hrN hSne hprim horb
      obtain ⟨x0, y0, z0, hall⟩ := center_axes
        (fun i : {x // x ∈ S} => fp i.1) (fun i => fq i.1) (fun i => fr i.1)
        hnon_p hnon_q
        (fun i j => hpair i.1 i.2 j.1 j.2)
        ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, h1, h2, h3⟩
      exact ⟨x0, y0, z0, fun x hx => hall ⟨x, hx⟩⟩
  obtain ⟨x0, y0, z0, hall⟩ := hraw
  refine ⟨x0, y0, z0, fun x hx => ?_⟩
  by_cases hpx : fp x = x0
  · by_cases hqy : fq x = y0
    · exact Or.inl ⟨hpx, hqy⟩
    · rcases hall x hx with ⟨_, hq'⟩ | ⟨_, hz'⟩ | ⟨hq', _⟩
      · exact absurd hq' hqy
      · exact Or.inr (Or.inr ⟨hpx, hqy, hz'⟩)
      · exact absurd hq' hqy
  · rcases hall x hx with ⟨hp', _⟩ | ⟨hp', _⟩ | ⟨hq', hz'⟩
    · exact absurd hp' hpx
    · exact absurd hp' hpx
    · exact Or.inr (Or.inl ⟨hpx, hq', hz'⟩)


private lemma half {R t : ℕ} (p : 0 < R) (n : ¬R∣t) (d : R∣2*t) : 2*(t%R)=R := by
  have div : R∣2*(t%R) := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp d
  have lo : 0 < t%R := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr n)
  obtain ⟨j,hj⟩ := div
  have small := Nat.mod_lt t p
  have le : j < 2 := Nat.lt_of_mul_lt_mul_left (by omega : R*j < R*2)
  have ne : j ≠ 0 := by intro e;rw [e,mul_zero] at hj;omega
  rwa [show j=1 by omega,mul_one] at hj

private lemma full_axes {N M R p q r a b k : ℕ} [NeZero N] [NeZero M]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p<q) (pr : p≠r) (qr : q≠r)
    (ha : 4≤a) (hb : 4≤b) (hk : 2≤k) (er : R=r^k) (em : M=p^a*q^b) (en : N=M*R)
    (pn : p∣N) (qn : q∣N) (rn : R∣N)
    (S : Finset (ZMod N)) (ps : IsPrimitive S)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z)
    (support : ∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val))
    (same : ∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N,
      z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) :
    ∃ (x0 : ZMod p) (y0 : ZMod q) (u v : ZMod R), ThreeAxes pn qn rn S x0 y0 u v := by
  let f := ZMod.castHom pn (ZMod p)
  let g := ZMod.castHom qn (ZMod q)
  let h := ZMod.castHom rn (ZMod R)
  have rpos := hr.pos
  have rp : 4 ≤ R := by
    rw [er]
    exact le_trans (Nat.pow_le_pow_left hr.two_le 2) (Nat.pow_le_pow_right rpos hk)
  have nn : 1<N := by
    have := Nat.le_of_dvd (NeZero.pos N) rn
    omega
  have z : nu S 1=0 := by
    by_contra n
    have v : (1:ZMod N).val=1 := by
      simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt nn)
    have w := support 1 (by rw [v];exact Nat.coprime_one_left _) n
    rw [v,mul_one] at w
    rcases w with d|⟨_,d⟩
    · have := Nat.le_of_dvd (by decide : 0<1) d;omega
    · have := Nat.le_of_dvd (by decide : 0<2) d;omega
  obtain ⟨p0,pm,_⟩ := prim_split hp pn ps (x:=0)
  have rn' : r ∣ N := dvd_trans (dvd_pow_self _ (by omega : k≠0)) (by rwa [←er])
  obtain ⟨x0,y0,z0,ax⟩ := axes_of_nu1_zero hp hq hr pq pr qr (by omega)
    (by omega) em (show N=M*r^k by rw [←er,en]) pn qn rn' ⟨p0,pm⟩ ps inv z
  have pick {l : ℕ} (hl : l.Prime) (ln : l∣N) (x : ZMod l) :
      ∃ t∈S, ZMod.castHom ln (ZMod l) t ≠ x := by
    have : NeZero l := ⟨hl.ne_zero⟩
    obtain ⟨t,tm,ne⟩ := prim_split hl ln ps (x:=(x.val:ZMod N))
    rw [map_natCast,ZMod.natCast_zmod_val] at ne
    exact ⟨t,tm,ne⟩
  obtain ⟨u,um,ux⟩ := pick hp pn x0
  obtain ⟨v,vm,vy⟩ := pick hq qn y0
  have fg : ∀ t∈S, f t ≠ x0 → g t = y0 := by
    intro t tm off
    rcases ax t tm with ⟨eq,_⟩|⟨_,e,_⟩|⟨eq,_⟩
    · exact (off eq).elim
    · exact e
    · exact (off eq).elim
  have gf : ∀ t∈S, g t ≠ y0 → f t = x0 := by
    intro t tm off
    exact Classical.byContradiction fun ne => off (fg t tm ne)
  have cross (x : ZMod N) (hx : x∈S) (xo : f x ≠ x0)
      (y : ZMod N) (hy : y∈S) (yo : g y ≠ y0) :
      (x-y).val.Coprime M ∧ nu S (x-y) ≠ 0 := by
    have co {l : ℕ} (hl : l.Prime) (ln : l∣N)
        (ne : ZMod.castHom ln (ZMod l) x ≠ ZMod.castHom ln (ZMod l) y) :
        (x-y).val.Coprime l := by
      apply Nat.Coprime.symm
      apply hl.coprime_iff_not_dvd.mpr
      intro div
      apply ne
      apply sub_eq_zero.mp
      rw [←map_sub,← ZMod.natCast_zmod_val (x-y),map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr div
    refine ⟨?_,(show 0<nu S (x-y) from card_pos.mpr
      ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩).ne'⟩
    rw [em]
    exact ((co hp pn (fun e => xo (e.trans (gf y hy yo)))).pow_right a).mul_right
      ((co hq qn (fun e => yo (e.symm.trans (fg x hx xo)))).pow_right b)
  have const : ∀ x y : ZMod N, x.val.Coprime M ∧ nu S x≠0 →
      y.val.Coprime M ∧ nu S y≠0 → h x=h y := by
    intro x y hx hy
    have iff := same x hx.1 hx.2 y hy.1 hy.2
    have mod : x.val % R = y.val % R := by
      by_cases d : R∣x.val
      · rw [Nat.mod_eq_zero_of_dvd d,Nat.mod_eq_zero_of_dvd (iff.mp d)]
      have dn := mt iff.mpr d
      have h1 := half (by omega : 0<R) d ((support x hx.1 hx.2).resolve_left d).2
      have h2 := half (by omega : 0<R) dn ((support y hy.1 hy.2).resolve_left dn).2
      omega
    simp only [h,ZMod.castHom_apply,ZMod.cast_eq_val]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
  have both := cross u um ux v vm vy
  refine ⟨x0,y0,h u,h v,?_⟩
  intro t tm
  by_cases tx : f t=x0
  · by_cases ty : g t=y0
    · exact Or.inl ⟨tx,ty⟩
    have eq := const _ _ (cross u um ux t tm ty) both
    rw [map_sub,map_sub] at eq
    exact Or.inr (Or.inr ⟨tx,ty,by change h t = h v; exact sub_right_inj.mp eq⟩)
  · have eq := const _ _ (cross t tm tx v vm vy) both
    rw [map_sub,map_sub] at eq
    exact Or.inr (Or.inl ⟨tx,fg t tm tx,by change h t = h u; exact sub_left_inj.mp eq⟩)


private lemma threeAxes_U_bound {N M p q r a b : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hM : M = p ^ a * q ^ b) (_hN : N = M * r)
    (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    {S : Finset (ZMod N)} {x0 : ZMod p} {y0 : ZMod q} {zP zQ : ZMod r}
    (hax : ThreeAxes hpN hqN hrN S x0 y0 zP zQ) :
    let fp := ZMod.castHom hpN (ZMod p)
    let fq := ZMod.castHom hqN (ZMod q)
    let Cset := S.filter fun x => fp x = x0 ∧ fq x = y0
    2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤ (S.card - Cset.card) ^ 2 := by
  intro fp fq Cset
  let Parm := S.filter fun x => fp x ≠ x0 ∧ fq x = y0
  let Qarm := S.filter fun x => fp x = x0 ∧ fq x ≠ y0
  have hpart : Cset.card + Parm.card + Qarm.card = S.card := by
    have hd1 : Disjoint Cset Parm := by
      rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    have hd2 : Disjoint (Cset ∪ Parm) Qarm := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hne := (mem_filter.mp h2).2.2
      rcases mem_union.mp h1 with h | h
      · exact hne (mem_filter.mp h).2.2
      · exact hne (mem_filter.mp h).2.2
    have hun : (Cset ∪ Parm) ∪ Qarm = S := by
      ext x
      simp only [mem_union, mem_filter, Cset, Parm, Qarm]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        rcases hax x hx with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl (Or.inl ⟨hx, h1, h2⟩)
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, h1, h2⟩
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hun]
  have hsub : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
      (Parm ×ˢ Qarm) ∪ (Qarm ×ˢ Parm) := by
    intro ⟨u, v⟩ huv
    obtain ⟨huvS, hcop⟩ := mem_filter.mp huv
    obtain ⟨hu, hv⟩ := mem_product.mp huvS
    have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
    have hnp : fp u ≠ fp v := by
      intro heq
      have h0 : fp (u - v) = 0 := by rw [map_sub, heq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact (hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpM).symm) h0
    have hnq : fq u ≠ fq v := by
      intro heq
      have h0 : fq (u - v) = 0 := by rw [map_sub, heq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact (hq.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hqM).symm) h0
    rcases hax u hu with ⟨hup, huq⟩ | ⟨hup, huq, _⟩ | ⟨hup, huq, _⟩ <;>
      rcases hax v hv with ⟨hvp, hvq⟩ | ⟨hvp, hvq, _⟩ | ⟨hvp, hvq, _⟩
    · exact absurd (hup.trans hvp.symm) hnp
    · exact absurd (huq.trans hvq.symm) hnq
    · exact absurd (hup.trans hvp.symm) hnp
    · exact absurd (huq.trans hvq.symm) hnq
    · exact absurd (huq.trans hvq.symm) hnq
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨hu, hup, huq⟩, mem_filter.mpr ⟨hv, hvp, hvq⟩⟩))
    · exact absurd (hup.trans hvp.symm) hnp
    · exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨hu, hup, huq⟩, mem_filter.mpr ⟨hv, hvp, hvq⟩⟩))
    · exact absurd (hup.trans hvp.symm) hnp
  have hU_le : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤
      2 * Parm.card * Qarm.card := by
    calc ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card
        ≤ ((Parm ×ˢ Qarm) ∪ (Qarm ×ˢ Parm)).card := card_le_card hsub
      _ ≤ (Parm ×ˢ Qarm).card + (Qarm ×ˢ Parm).card := card_union_le _ _
      _ = 2 * Parm.card * Qarm.card := by rw [card_product, card_product]; ring
  have hdiff : Parm.card + Qarm.card = S.card - Cset.card := by omega
  have hamgm : 4 * Parm.card * Qarm.card ≤ (Parm.card + Qarm.card) ^ 2 := by
    have : 0 ≤ ((Parm.card : ℤ) - (Qarm.card : ℤ)) ^ 2 := sq_nonneg _
    have hZ : 4 * (Parm.card : ℤ) * (Qarm.card : ℤ) ≤ ((Parm.card : ℤ) + (Qarm.card : ℤ)) ^ 2 := by linarith
    exact_mod_cast hZ
  rw [hdiff] at hamgm
  linarith



private lemma collisions {N M p q r a b : ℕ} [NeZero N] [NeZero M]
    (hcopMr : M.Coprime r) (D L : ℕ) (d : D∣r) (e : N=L*D)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : M = p ^ a * q ^ b) (hN : N = M * r)
    (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    {S : Finset (ZMod N)} {x0 : ZMod p} {y0 : ZMod q} {zP zQ : ZMod r}
    (hax : ThreeAxes hpN hqN hrN S x0 y0 zP zQ) :
    let fp := ZMod.castHom hpN (ZMod p)
    let fq := ZMod.castHom hqN (ZMod q)
    let Cset := S.filter fun x => fp x = x0 ∧ fq x = y0
    ((S ×ˢ S).filter fun z => z.1.val % L = z.2.val % L).card ≤ S.card + (D - 1) * Cset.card := by
  intro fp fq Cset
  let fr := ZMod.castHom hrN (ZMod r)
  have hMN : M ∣ N := ⟨r, hN⟩
  have pos : 0 < L*D := e ▸ NeZero.pos N
  have lp : 0 < L := Nat.pos_of_mul_pos_right pos
  have dp : 0 < D := Nat.pos_of_mul_pos_left pos
  have ml : M ∣ L := by
    apply Nat.dvd_of_mul_dvd_mul_right dp
    rw [←e,hN]
    exact Nat.mul_dvd_mul_left M d
  have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have heq_of_M_r : ∀ u v : ZMod N, u.val % M = v.val % M → fr u = fr v → u = v := by
    intro u v hmod hr_eq
    have hM_eq : ZMod.castHom hMN (ZMod M) u = ZMod.castHom hMN (ZMod M) v := by
      have h1 : ∀ z : ZMod N, ZMod.castHom hMN (ZMod M) z = (z.val : ZMod M) := by
        intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      rw [h1, h1]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
    have hsubM : M ∣ (u - v).val := by
      have h0 : ZMod.castHom hMN (ZMod M) (u - v) = 0 := by rw [map_sub, hM_eq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have hsubr : r ∣ (u - v).val := by
      have h0 : fr (u - v) = 0 := by rw [map_sub, hr_eq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have hsubN : N ∣ (u - v).val := (dvd_of_eq hN).trans (hcopMr.mul_dvd_of_dvd_of_dvd hsubM hsubr)
    have hz : (u - v).val = 0 := Nat.eq_zero_of_dvd_of_lt hsubN (ZMod.val_lt _)
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz)
  have hfp_of_mod : ∀ u v : ZMod N, u.val % M = v.val % M → fp u = fp v := by
    intro u v hmod
    have hM_eq : ZMod.castHom hMN (ZMod M) u = ZMod.castHom hMN (ZMod M) v := by
      have h1 : ∀ z : ZMod N, ZMod.castHom hMN (ZMod M) z = (z.val : ZMod M) := by
        intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      rw [h1, h1]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
    have hfac : fp = (ZMod.castHom hpM (ZMod p)).comp (ZMod.castHom hMN (ZMod M)) :=
      (ZMod.castHom_comp hpM hMN).symm
    change fp u = fp v
    rw [hfac, RingHom.comp_apply, RingHom.comp_apply, hM_eq]
  have hfq_of_mod : ∀ u v : ZMod N, u.val % M = v.val % M → fq u = fq v := by
    intro u v hmod
    have hM_eq : ZMod.castHom hMN (ZMod M) u = ZMod.castHom hMN (ZMod M) v := by
      have h1 : ∀ z : ZMod N, ZMod.castHom hMN (ZMod M) z = (z.val : ZMod M) := by
        intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
      rw [h1, h1]
      exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
    have hfac : fq = (ZMod.castHom hqM (ZMod q)).comp (ZMod.castHom hMN (ZMod M)) :=
      (ZMod.castHom_comp hqM hMN).symm
    change fq u = fq v
    rw [hfac, RingHom.comp_apply, RingHom.comp_apply, hM_eq]
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    (fun z hz => (mem_product.mp (mem_filter.mp hz).1).1)]
  have hfib_le : ∀ u ∈ S,
      (((S ×ˢ S).filter fun z => z.1.val % L = z.2.val % L).filter fun z => z.1 = u).card ≤
        if u ∈ Cset then D else 1 := by
    intro u hu
    split_ifs with huC
    · rw [←card_range D]
      apply card_le_card_of_injOn (fun z => z.2.val / L)
      · intro z _
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul lp).mpr
          (by rw [mul_comm D,←e];exact ZMod.val_lt _))
      · intro z1 hz1 z2 hz2 hfr
        simp only [mem_coe, mem_filter] at hz1 hz2
        have h1 : z1.1 = z2.1 := hz1.2.trans hz2.2.symm
        have hm : z1.2.val % L = z2.2.val % L := by
          rw [← hz1.1.2, h1, hz2.1.2]
        have hv : z1.2.val=z2.2.val := (Nat.mod_add_div _ L).symm.trans
          ((congrArg₂ (·+·) hm (congrArg (L*·) hfr)).trans (Nat.mod_add_div _ L))
        exact Prod.ext h1 (by simpa using congrArg (fun n : ℕ => (n:ZMod N)) hv)
    · have hsub1 : (((S ×ˢ S).filter fun z => z.1.val % L = z.2.val % L).filter fun z => z.1 = u) ⊆
          {(u, u)} := by
        intro ⟨u', v⟩ hz
        simp only [mem_filter, mem_product] at hz
        obtain ⟨⟨⟨_, hv⟩, hmod⟩, hu'⟩ := hz
        change u' = u at hu'
        subst u'
        simp only [mem_singleton, Prod.mk.injEq, true_and]
        have hmod : u.val % M=v.val % M := Nat.ModEq.of_dvd ml hmod
        have hfp : fp u = fp v := hfp_of_mod u v hmod
        have hfq : fq u = fq v := hfq_of_mod u v hmod
        have hfr : fr u = fr v := by
          rcases hax u hu with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact absurd (mem_filter.mpr ⟨hu, h1, h2⟩) huC
          · rcases hax v hv with ⟨k1, _⟩ | ⟨_, _, k3⟩ | ⟨k1, _, _⟩
            · exact absurd (hfp.trans k1) h1
            · exact h3.trans k3.symm
            · exact absurd (hfp.trans k1) h1
          · rcases hax v hv with ⟨_, k2⟩ | ⟨_, k2, _⟩ | ⟨_, _, k3⟩
            · exact absurd (hfq.trans k2) h2
            · exact absurd (hfq.trans k2) h2
            · exact h3.trans k3.symm
        exact (heq_of_M_r u v hmod hfr).symm
      exact (card_le_card hsub1).trans (by simp)
  calc ∑ u ∈ S, (((S ×ˢ S).filter fun z => z.1.val % L = z.2.val % L).filter fun z => z.1 = u).card
      ≤ ∑ u ∈ S, (if u ∈ Cset then D else 1) := sum_le_sum hfib_le
    _ = D * Cset.card + (S.card - Cset.card) := by
        rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
        have hf1 : S.filter (fun u => u ∈ Cset) = Cset := by
          ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
        have hf2 : (S.filter (fun u => u ∉ Cset)).card + Cset.card = S.card := by
          have := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => u ∈ Cset)
          rw [hf1] at this; omega
        rw [hf1, mul_comm]; omega
    _ = S.card + (D - 1) * Cset.card := by
        have hC_le : Cset.card ≤ S.card := card_le_card (filter_subset _ _)
        have hr1 : 1 ≤ D := dp
        have hmul : (D - 1) * Cset.card + Cset.card = D * Cset.card := by
          calc (D - 1) * Cset.card + Cset.card = (D - 1 + 1) * Cset.card := by ring
            _ = D * Cset.card := by rw [Nat.sub_add_cancel hr1]
        omega




end Arms
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
open Arms

theorem bounds :
    ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) →
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) →
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) →
    ∃ B : ℕ, B≤S.card ∧
      2*((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card ≤ (S.card-B)^2 ∧
      ∀ D L : ℕ, D∣R → N=L*D → ((S ×ˢ S).filter fun z => z.1.val%L=z.2.val%L).card ≤ S.card+(D-1)*B := by
  intro N M R p q r a b k _ _ hp hq hr pq pr qr ha hb hk er em en S ps inv support same
  have mn : M ∣ N := ⟨R,en⟩
  have rn : R ∣ N := ⟨M,en.trans (mul_comm M R)⟩
  have pm : p ∣ M := by rw [em]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have qm : q ∣ M := by rw [em]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have pn := pm.trans mn
  have qn := qm.trans mn
  have co : M.Coprime R := by
    rw [em,er]
    exact ((((Nat.coprime_primes hp hr).mpr pr).pow_left a).mul_left
      (((Nat.coprime_primes hq hr).mpr qr).pow_left b)).pow_right k
  obtain ⟨x,y,u,v,ax⟩ := full_axes hp hq hr pq pr qr ha hb hk er em en pn qn rn S ps inv support same
  refine ⟨(S.filter fun z => ZMod.castHom pn (ZMod p) z=x ∧ ZMod.castHom qn (ZMod q) z=y).card,
    card_le_card (filter_subset _ _),
    threeAxes_U_bound hp hq (by omega) (by omega) em en pn qn rn ax,?_⟩
  intro D L d e
  exact collisions co D L d e (by omega) (by omega) em en pn qn rn ax

end Unsplit



namespace Unsplit
open Arms OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

theorem geometry :
    ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) →
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) →
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) →
    ∀ D c : ℕ, (D = p ∨ (p = 2 ∧ q = 3 ∧ M = 24 * D)) → c < D →
    ∃ E : Finset (ZMod N), E ⊆ S ∧ (∀ x ∈ S, x.val % D = c → x ∈ E) ∧
      (((∀ x ∈ E, x.val % D = c) ∧ (∀ x ∈ E, ∀ y ∈ E, x.val % M = y.val % M → x = y)) ∨
        (∀ i : ℕ, (∃ x ∈ S, x.val % D = i) →
          (∀ x ∈ S, x.val % D = i → x ∈ E) ∨
          (i ≠ c ∧ ∃ b0 : ℕ, ∀ x ∈ S, x.val % D = i → x ∉ E ∧ x.val % R = b0))) ∧
      (let U := ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card
       (D = p → E.card ^ 2 + U ≤ S.card ^ 2 ∧ (p = 2 → U ≤ 2 * E.card * (S.card - E.card))) ∧
       (p = 2 → q = 3 → M = 24 * D →
         2 * U ≤ (S.card - E.card) ^ 2 ∨
         ((∀ x ∈ E, x.val % D = c) ∧ (∀ x ∈ E, ∀ y ∈ E, x.val % M = y.val % M → x = y)))) := by
  intro N M R p q r a b k _ _ hp hq hr hpq hpr hqr ha hb hk er hM hN S hprimS horbS supp same D c hD_alt hc
  have rp : 0 < R := by rw [er];exact pow_pos hr.pos _
  have hMN : M ∣ N := ⟨R, hN⟩
  have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hpN : p ∣ N := hpM.trans hMN
  have hqN : q ∣ N := hqM.trans hMN
  have hrN : R ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  let fp := ZMod.castHom hpN (ZMod p)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod R)
  let E0 := S.filter fun x => x.val % D = c
  -- Helper: when `D = p`, `E0` satisfies both quadratic `U` bounds.
  have hDp_bounds : D = p →
      E0.card ^ 2 + ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤ S.card ^ 2 ∧
      (p = 2 → ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤
        2 * E0.card * (S.card - E0.card)) := by
    intro hDp
    have hdisj : Disjoint (E0 ×ˢ E0) ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      obtain ⟨hx, hy⟩ := mem_product.mp h1
      have hcop := (mem_filter.mp h2).2
      have hxm : x.val % p = c := hDp ▸ (mem_filter.mp hx).2
      have hym : y.val % p = c := hDp ▸ (mem_filter.mp hy).2
      have hfp : fp x = fp y := by
        have h1' : ∀ z : ZMod N, fp z = (z.val : ZMod p) := by
          intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        rw [h1', h1']
        exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hxm.trans hym.symm)
      have hp_dvd : p ∣ (x - y).val := by
        have h0 : fp (x - y) = 0 := by rw [map_sub, hfp, sub_self]
        conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (x - y)]
        rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
        exact h0
      exact (hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpM).symm) hp_dvd
    refine ⟨?_, ?_⟩
    · have hsub : (E0 ×ˢ E0) ∪ ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) ⊆ S ×ˢ S :=
        union_subset (product_subset_product (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      have hcard := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_product, card_product, ← sq, ← sq] at hcard
      exact hcard
    · intro hp2
      have hsub : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
          (E0 ×ˢ (S \ E0)) ∪ ((S \ E0) ×ˢ E0) := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hxyS, hcop⟩ := mem_filter.mp hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hxyS
        have hne_mod : x.val % 2 ≠ y.val % 2 := by
          intro heq
          have hfp : fp x = fp y := by
            have h1' : ∀ z : ZMod N, fp z = (z.val : ZMod p) := by
              intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
            rw [h1', h1', hp2]
            exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr heq
          have hp_dvd : p ∣ (x - y).val := by
            have h0 : fp (x - y) = 0 := by rw [map_sub, hfp, sub_self]
            conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (x - y)]
            rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
            exact h0
          exact (hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpM).symm) hp_dvd
        have hD2 : D = 2 := hDp.trans hp2
        have hx2 : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hy2 : y.val % 2 < 2 := Nat.mod_lt _ (by decide)
        have hc2 : c < 2 := hD2 ▸ hc
        by_cases hxE : x ∈ E0
        · refine mem_union.mpr (Or.inl (mem_product.mpr ⟨hxE, mem_sdiff.mpr ⟨hy, fun hyE => ?_⟩⟩))
          have h1 := (mem_filter.mp hxE).2
          have h2 := (mem_filter.mp hyE).2
          rw [hD2] at h1 h2
          exact hne_mod (h1.trans h2.symm)
        · have hx_ne : x.val % 2 ≠ c := by
            intro heq; exact hxE (mem_filter.mpr ⟨hx, hD2 ▸ heq⟩)
          have hy_eq : y.val % 2 = c := by omega
          have hyE : y ∈ E0 := mem_filter.mpr ⟨hy, hD2 ▸ hy_eq⟩
          exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_sdiff.mpr ⟨hx, hxE⟩, hyE⟩))
      calc ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card
          ≤ ((E0 ×ˢ (S \ E0)) ∪ ((S \ E0) ×ˢ E0)).card := card_le_card hsub
        _ ≤ (E0 ×ˢ (S \ E0)).card + ((S \ E0) ×ˢ E0).card := card_union_le _ _
        _ = 2 * E0.card * (S.card - E0.card) := by
            rw [card_product, card_product, Finset.card_sdiff, Finset.inter_eq_left.mpr (filter_subset _ _)]; ring
  -- Branch on whether `E0` projects injectively modulo `M`.
  by_cases hinj : ∀ x ∈ E0, ∀ y ∈ E0, x.val % M = y.val % M → x = y
  · refine ⟨E0, filter_subset _ _, fun x hx hmod => mem_filter.mpr ⟨hx, hmod⟩,
      Or.inl ⟨fun x hx => (mem_filter.mp hx).2, hinj⟩, ?_⟩
    dsimp only
    exact ⟨hDp_bounds, fun _ _ _ => Or.inr ⟨fun x hx => (mem_filter.mp hx).2, hinj⟩⟩
  · push Not at hinj
    obtain ⟨a0, ha0E, b0, hb0E, hmod_ab, hne_ab⟩ := hinj
    have ha0S : a0 ∈ S := (mem_filter.mp ha0E).1
    have hb0S : b0 ∈ S := (mem_filter.mp hb0E).1
    have ha0_c : a0.val % D = c := (mem_filter.mp ha0E).2
    -- Obtain unified `ThreeAxes` centered at `(fp a0, fq a0)`!
    have hax_ex : ∃ zP zQ : ZMod R, ThreeAxes hpN hqN hrN S (fp a0) (fq a0) zP zQ := by
        obtain ⟨x0,y0,ZP,ZQ,hax⟩ :=
          full_axes hp hq hr hpq hpr hqr ha hb hk er hM hN hpN hqN hrN S hprimS horbS supp same
        have hcopMr : M.Coprime R := by
          rw [hM,er]
          exact ((((Nat.coprime_primes hp hr).mpr hpr).pow_left a).mul_left
            (((Nat.coprime_primes hq hr).mpr hqr).pow_left b)).pow_right k
        have hM_eq : ZMod.castHom hMN (ZMod M) a0 = ZMod.castHom hMN (ZMod M) b0 := by
          have h1 : ∀ z : ZMod N, ZMod.castHom hMN (ZMod M) z = (z.val : ZMod M) := by
            intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
          rw [h1, h1]
          exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod_ab
        have hfp_ab : fp a0 = fp b0 := by
          have hfac : fp = (ZMod.castHom hpM (ZMod p)).comp (ZMod.castHom hMN (ZMod M)) :=
            (ZMod.castHom_comp hpM hMN).symm
          change fp a0 = fp b0
          rw [hfac, RingHom.comp_apply, RingHom.comp_apply, hM_eq]
        have hfq_ab : fq a0 = fq b0 := by
          have hfac : fq = (ZMod.castHom hqM (ZMod q)).comp (ZMod.castHom hMN (ZMod M)) :=
            (ZMod.castHom_comp hqM hMN).symm
          change fq a0 = fq b0
          rw [hfac, RingHom.comp_apply, RingHom.comp_apply, hM_eq]
        have hfr_ne : fr a0 ≠ fr b0 := by
          intro heq
          apply hne_ab
          have hsubM : M ∣ (a0 - b0).val := by
            have h0 : ZMod.castHom hMN (ZMod M) (a0 - b0) = 0 := by rw [map_sub, hM_eq, sub_self]
            conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (a0 - b0)]
            rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
            exact h0
          have hsubr : R ∣ (a0 - b0).val := by
            have h0 : fr (a0 - b0) = 0 := by rw [map_sub, heq, sub_self]
            conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (a0 - b0)]
            rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
            exact h0
          have hsubN : N ∣ (a0 - b0).val := (dvd_of_eq hN).trans (hcopMr.mul_dvd_of_dvd_of_dvd hsubM hsubr)
          have hz : (a0 - b0).val = 0 := Nat.eq_zero_of_dvd_of_lt hsubN (ZMod.val_lt _)
          exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz)
        have hcenter : fp a0 = x0 ∧ fq a0 = y0 := by
          rcases hax a0 ha0S with ⟨h1, h2⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩
          · exact ⟨h1, h2⟩
          · rcases hax b0 hb0S with ⟨k1, _⟩ | ⟨_, _, k3⟩ | ⟨k1, _, _⟩
            · exact absurd (hfp_ab.trans k1) h1
            · exact absurd (h3.trans k3.symm) hfr_ne
            · exact absurd (hfp_ab.trans k1) h1
          · rcases hax b0 hb0S with ⟨_, k2⟩ | ⟨_, k2, _⟩ | ⟨_, _, k3⟩
            · exact absurd (hfq_ab.trans k2) h2
            · exact absurd (hfq_ab.trans k2) h2
            · exact absurd (h3.trans k3.symm) hfr_ne
        rw [← hcenter.1, ← hcenter.2] at hax
        exact ⟨ZP,ZQ,hax⟩
    obtain ⟨zP, zQ, hax⟩ := hax_ex
    have hfr_val : ∀ x : ZMod N, ∀ z : ZMod R, fr x = z → x.val % R = z.val := by
      intro x z hxz
      have : NeZero R := ⟨rp.ne'⟩
      have hcast : (x.val : ZMod R) = z := by
        rw [← hxz]; conv_rhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
      have := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast] at this
    rcases hD_alt with hDp | ⟨hp2, hq3, hM24⟩
    · -- Subcase `D = p`: keep `E = E0`, every other occupied mod-`p` class lies on `P_arm`.
      refine ⟨E0, filter_subset _ _, fun x hx hmod => mem_filter.mpr ⟨hx, hmod⟩, Or.inr ?_, ?_⟩
      · intro i ⟨x1, hx1, hxi⟩
        by_cases hic : i = c
        · exact Or.inl fun x hx hmod => mem_filter.mpr ⟨hx, hmod.trans hic⟩
        · refine Or.inr ⟨hic, zP.val, fun x hx hmod => ?_⟩
          have hx_not : x ∉ E0 := fun hmem => hic (hmod.symm.trans (mem_filter.mp hmem).2)
          have hfp_ne : fp x ≠ fp a0 := by
            intro heq
            have h1' : ∀ z : ZMod N, fp z = (z.val : ZMod p) := by
              intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
            rw [h1', h1'] at heq
            have hmodp : x.val % p = a0.val % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp heq
            rw [← hDp, hmod, ha0_c] at hmodp
            exact hic hmodp
          have hfr_x : fr x = zP := by
            rcases hax x hx with ⟨h1, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
            · exact absurd h1 hfp_ne
            · exact h3
            · exact absurd h1 hfp_ne
          exact ⟨hx_not, hfr_val x zP hfr_x⟩
      · dsimp only
        refine ⟨hDp_bounds, fun hp2 hq3 hM24 => ?_⟩
        exfalso
        have hM_ge : 1296 ≤ M := by
          rw [hM, hp2, hq3]
          have h2a : 16 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
          have h3b : 81 ≤ 3 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hb
          have := Nat.mul_le_mul h2a h3b
          linarith
        omega
    · -- Subcase `p = 2, q = 3, M = 24 * D`: enlarge `E` to the full central `(2, 3)`-class!
      let Cset := S.filter fun x => fp x = fp a0 ∧ fq x = fq a0
      have h2D : 2 ∣ D := by
        have h24 : 24 * D = 2 ^ a * 3 ^ b := hM24.symm.trans (by rw [hM, hp2, hq3])
        have h16 : 16 ∣ 24 * D := by
          have h16_2a : 16 ∣ 2 ^ a := by simpa using Nat.pow_dvd_pow 2 ha
          exact h16_2a.trans (h24 ▸ dvd_mul_right _ _)
        have h2_3D : 2 ∣ 3 * D := by
          have h8 : 8 * 2 ∣ 8 * (3 * D) := h16.trans (dvd_of_eq (by ring))
          exact (mul_dvd_mul_iff_left (by decide : 8 ≠ 0)).mp h8
        exact ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).dvd_of_dvd_mul_left h2_3D
      have h3D : 3 ∣ D := by
        have h24 : 24 * D = 2 ^ a * 3 ^ b := hM24.symm.trans (by rw [hM, hp2, hq3])
        have h9 : 9 ∣ 24 * D := by
          have h9_3b : 9 ∣ 3 ^ b := by simpa using Nat.pow_dvd_pow 3 (show 2 ≤ b by omega)
          exact h9_3b.trans (h24 ▸ dvd_mul_left _ _)
        have h3_8D : 3 ∣ 8 * D := by
          have h3 : 3 * 3 ∣ 3 * (8 * D) := h9.trans (dvd_of_eq (by ring))
          exact (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp h3
        exact (show (3 : ℕ).Coprime 8 by decide).dvd_of_dvd_mul_left h3_8D
      have hfp_mod : ∀ x : ZMod N, fp x = fp a0 ↔ x.val % 2 = c % 2 := by
        intro x
        have h1' : ∀ z : ZMod N, fp z = (z.val : ZMod p) := by
          intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        rw [h1', h1', hp2, ZMod.natCast_eq_natCast_iff]
        change x.val % 2 = a0.val % 2 ↔ x.val % 2 = c % 2
        rw [← Nat.mod_mod_of_dvd a0.val h2D, ha0_c]
      have hfq_mod : ∀ x : ZMod N, fq x = fq a0 ↔ x.val % 3 = c % 3 := by
        intro x
        have h1' : ∀ z : ZMod N, fq z = (z.val : ZMod q) := by
          intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        rw [h1', h1', hq3, ZMod.natCast_eq_natCast_iff]
        change x.val % 3 = a0.val % 3 ↔ x.val % 3 = c % 3
        rw [← Nat.mod_mod_of_dvd a0.val h3D, ha0_c]
      have hC_contains : ∀ x ∈ S, x.val % D = c → x ∈ Cset := by
        intro x hx hmod
        refine mem_filter.mpr ⟨hx, ?_, ?_⟩
        · rw [hfp_mod, ← Nat.mod_mod_of_dvd x.val h2D, hmod]
        · rw [hfq_mod, ← Nat.mod_mod_of_dvd x.val h3D, hmod]
      refine ⟨Cset, filter_subset _ _, hC_contains, Or.inr ?_, ?_⟩
      · intro i ⟨x1, hx1, hxi⟩
        by_cases h23 : i % 2 = c % 2 ∧ i % 3 = c % 3
        · left
          intro x hx hmod
          refine mem_filter.mpr ⟨hx, ?_, ?_⟩
          · rw [hfp_mod, ← Nat.mod_mod_of_dvd x.val h2D, hmod, h23.1]
          · rw [hfq_mod, ← Nat.mod_mod_of_dvd x.val h3D, hmod, h23.2]
        · right
          have hic : i ≠ c := fun h => h23 ⟨congrArg (· % 2) h, congrArg (· % 3) h⟩
          by_cases h2ne : i % 2 ≠ c % 2
          · refine ⟨hic, zP.val, fun x hx hmod => ?_⟩
            have hfp_ne : fp x ≠ fp a0 := by
              intro h
              exact h2ne (by rw [← hmod, Nat.mod_mod_of_dvd x.val h2D]; exact (hfp_mod x).mp h)
            have hx_not : x ∉ Cset := fun hmem => hfp_ne (mem_filter.mp hmem).2.1
            have hfr_x : fr x = zP := by
              rcases hax x hx with ⟨h1, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
              · exact absurd h1 hfp_ne
              · exact h3
              · exact absurd h1 hfp_ne
            exact ⟨hx_not, hfr_val x zP hfr_x⟩
          · have h3ne : i % 3 ≠ c % 3 := by
              push Not at h2ne
              exact fun h3 => h23 ⟨h2ne, h3⟩
            refine ⟨hic, zQ.val, fun x hx hmod => ?_⟩
            have hfq_ne : fq x ≠ fq a0 := by
              intro h
              exact h3ne (by rw [← hmod, Nat.mod_mod_of_dvd x.val h3D]; exact (hfq_mod x).mp h)
            have hx_not : x ∉ Cset := fun hmem => hfq_ne (mem_filter.mp hmem).2.2
            have hfr_x : fr x = zQ := by
              rcases hax x hx with ⟨_, h2⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
              · exact absurd h2 hfq_ne
              · exact absurd h2 hfq_ne
              · exact h3
            exact ⟨hx_not, hfr_val x zQ hfr_x⟩
      · dsimp only
        refine ⟨fun hDp => ?_, fun _ _ _ => Or.inl ?_⟩
        · exfalso
          have hM_ge : 1296 ≤ M := by
            rw [hM, hp2, hq3]
            have h2a : 16 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
            have h3b : 81 ≤ 3 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hb
            have := Nat.mul_le_mul h2a h3b
            linarith
          omega
        · exact threeAxes_U_bound hp hq (by omega) (by omega) hM hN hpN hqN hrN hax


end Unsplit



namespace Unsplit.Arms
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset


private lemma integer_test {a b : ℕ} (hb : 0 < b) (x : ℂ)
    (hx : IsIntegral ℤ x) (h : (b : ℂ) * x = (a : ℂ)) : b ∣ a := by
  let q : ℚ := (a : ℚ) / b
  have ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have eq : algebraMap ℚ ℂ q = x := by
    simp only [q, map_div₀, map_natCast]
    exact (div_eq_iff ne).mpr (by rw [mul_comm, h])
  have hi : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective).mp (eq.symm ▸ hx)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e : (b : ℚ) * (z : ℚ) = (a : ℚ) := by
    rw [← map_intCast (algebraMap ℤ ℚ) z, Int.cast_id, hz]
    unfold q
    field_simp
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast e.symm⟩

private lemma chi_isIntegral {N : ℕ} [NeZero N] (x u : ZMod N) : IsIntegral ℤ (chi N x u) := by
  apply IsIntegral.of_pow (NeZero.pos N)
  rw [← chi_nsmul_right, nsmul_eq_mul, ZMod.natCast_self, zero_mul, chi_zero_right]
  exact isIntegral_one

private lemma wave {N M : ℕ} [NeZero N] [NeZero M] (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N / M * t.val : ℕ) : ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val : ZMod M) = f y := by rw [← map_natCast f, ZMod.natCast_zmod_val]
  have z : ((↑(y.val * t.val : ℕ) : ℤ) : ZMod M) = f y * t := by
    rw [Int.cast_natCast, Nat.cast_mul, link, ZMod.natCast_zmod_val]
  let L : ℕ := N / M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val * (L * t.val)) : ℤ))
    (by simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, L]),
    chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N : ℂ) = ↑(N / M : ℕ) * (M : ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N / M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp

private lemma exists_two_prime_diff {N p r : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hSne : S.Nonempty) (hprim : IsPrimitive S)
    (hp : p.Prime) (hr : r.Prime) (hpN : p ∣ N) (hrN : r ∣ N) :
    ∃ x ∈ S, ∃ y ∈ S, ¬ p ∣ (x - y).val ∧ ¬ r ∣ (x - y).val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr.ne_one
  let fp := ZMod.castHom hpN (ZMod p)
  let fr := ZMod.castHom hrN (ZMod r)
  have hkerp : fp.toAddMonoidHom.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ fp.toAddMonoidHom.ker := htop ▸ AddSubgroup.mem_top 1
    change fp 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  have hkerr : fr.toAddMonoidHom.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ fr.toAddMonoidHom.ker := htop ▸ AddSubgroup.mem_top 1
    change fr 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  have hdiv_p : ∀ z : ZMod N, p ∣ z.val ↔ fp z = 0 := by
    intro z
    have hcast : fp z = (z.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]
  have hdiv_r : ∀ z : ZMod N, r ∣ z.val ↔ fr z = 0 := by
    intro z
    have hcast : fr z = (z.val : ZMod r) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff]
  by_contra hno
  push Not at hno
  have hall : ∀ x ∈ S, ∀ y ∈ S, fp x = fp y ∨ fr x = fr y := by
    intro x hx y hy
    by_cases hpx : p ∣ (x - y).val
    · left
      have h0 : fp (x - y) = 0 := (hdiv_p (x - y)).mp hpx
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    · right
      have h0 : fr (x - y) = 0 := (hdiv_r (x - y)).mp (hno x hx y hy hpx)
      rw [map_sub, sub_eq_zero] at h0
      exact h0
  obtain ⟨x0, hx0⟩ := hSne
  have hnp := hprim.1 fp.toAddMonoidHom.ker hkerp x0
  push Not at hnp
  obtain ⟨x1, hx1, hne_p⟩ := hnp
  have hfp_ne : fp x1 ≠ fp x0 := by
    intro heq
    apply hne_p
    change fp (x1 - x0) = 0
    rw [map_sub, sub_eq_zero]
    exact heq
  have hfr_eq : fr x1 = fr x0 := (hall x1 hx1 x0 hx0).resolve_left hfp_ne
  apply hprim.1 fr.toAddMonoidHom.ker hkerr x0
  intro y hy
  change fr (y - x0) = 0
  rw [map_sub, sub_eq_zero]
  by_cases hfy : fr y = fr x0
  · exact hfy
  · have hp0 : fp y = fp x0 := (hall y hy x0 hx0).resolve_right hfy
    have hfy1 : fr y ≠ fr x1 := by rw [hfr_eq]; exact hfy
    have hp1 : fp y = fp x1 := (hall y hy x1 hx1).resolve_right hfy1
    exact absurd (hp1.symm.trans hp0) hfp_ne

private lemma card_sq_dvd_proj_diff {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) :
    S.card ^ 2 ∣ M * T.card * ((S ×ˢ S).filter fun q =>
      ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card := by
  let f := ZMod.castHom hMN (ZMod M)
  let D := ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card
  have hfour : (M : ℂ) * (D : ℂ) =
      ∑ a : ZMod M, ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) *
        chi M a (-1) := by
    have hnorm : ∀ a : ZMod M,
        ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) =
          ∑ q ∈ S ×ˢ S, chi M a (f (q.1 - q.2)) := by
      intro a
      rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← sum_product']
      refine sum_congr rfl fun ⟨x, y⟩ _ => ?_
      rw [wave hMN a x, wave hMN a y, ← Complex.star_def, ← chi_sub_right, map_sub]
    simp_rw [hnorm, sum_mul]
    rw [sum_comm]
    have hinner : ∀ q ∈ S ×ˢ S,
        ∑ a : ZMod M, chi M a (f (q.1 - q.2)) * chi M a (-1) =
          if f (q.1 - q.2) = 1 then (M : ℂ) else 0 := by
      intro q _
      have hrew : ∀ a : ZMod M, chi M a (f (q.1 - q.2)) * chi M a (-1) =
          chi M a (f (q.1 - q.2) - 1) := by
        intro a; rw [← chi_add_right, ← sub_eq_add_neg]
      simp_rw [hrew, sum_chi_eq, sub_eq_zero]
    rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  have hTmul : ((M * T.card * D : ℕ) : ℂ) =
      ((S.card ^ 2 : ℕ) : ℂ) *
        ∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1) := by
    calc ((M * T.card * D : ℕ) : ℂ)
        = (T.card : ℂ) * ((M : ℂ) * (D : ℂ)) := by push_cast; ring
      _ = ∑ a : ZMod M,
            ((T.card : ℂ) * ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ)) *
              chi M a (-1) := by
            rw [hfour, Finset.mul_sum]
            refine sum_congr rfl fun a _ => by ring
      _ = ∑ a : ZMod M,
            (((S.card : ℂ) ^ 2 * (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ)) * chi M a (-1)) := by
            refine sum_congr rfl fun a _ => ?_
            have hda := hd.2.2 ((N / M * a.val : ℕ) : ZMod N)
            have hdaC : (T.card : ℂ) *
                ((‖∑ s ∈ S, chi N ((N / M * a.val : ℕ) : ZMod N) s‖ ^ 2 : ℝ) : ℂ) =
                (S.card : ℂ) ^ 2 * (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) := by
              exact_mod_cast hda
            rw [hdaC]
      _ = ((S.card ^ 2 : ℕ) : ℂ) *
            ∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun a _ => by push_cast; ring
  have hint : IsIntegral ℤ
      (∑ a : ZMod M, (nu T ((N / M * a.val : ℕ) : ZMod N) : ℂ) * chi M a (-1)) := by
    apply IsIntegral.sum
    intro a _
    have hn : IsIntegral ℤ ((nu T ((N / M * a.val : ℕ) : ZMod N) : ℕ) : ℂ) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ)
        (x := ((nu T ((N / M * a.val : ℕ) : ZMod N) : ℕ) : ℤ)))
    exact hn.mul (chi_isIntegral a (-1))
  exact integer_test (pow_pos hd.1.card_pos 2) _ hint hTmul.symm

private lemma card_coprime_eq_totient_mul {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {S : Finset (ZMod N)} (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) :
    ((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).card =
      M.totient * ((S ×ˢ S).filter fun q => ZMod.castHom hMN (ZMod M) (q.1 - q.2) = 1).card := by
  let f := ZMod.castHom hMN (ZMod M)
  have hcnt_unit : ∀ u : (ZMod M)ˣ,
      ((S ×ˢ S).filter fun q => f (q.1 - q.2) = (u : ZMod M)).card =
        ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card := by
    intro u
    obtain ⟨v, hv⟩ := castHom_units_surjective hMN u
    have hfib : ∀ r : ZMod M,
        ((S ×ˢ S).filter fun q => f (q.1 - q.2) = r).card =
          ∑ y ∈ univ.filter (fun y : ZMod N => f y = r), nu S y := by
      intro r
      rw [card_eq_sum_card_fiberwise
        (f := fun q : ZMod N × ZMod N => q.1 - q.2)
        (t := univ.filter fun y : ZMod N => f y = r)
        (fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)]
      refine sum_congr rfl fun y hy => ?_
      unfold nu
      congr 1
      ext q
      simp only [mem_filter]
      have hyr := (mem_filter.mp hy).2
      constructor
      · rintro ⟨⟨hqS, _⟩, heq⟩; exact ⟨hqS, heq.symm⟩
      · rintro ⟨hqS, heq⟩; exact ⟨⟨hqS, heq ▸ hyr⟩, heq.symm⟩
    rw [hfib (u : ZMod M), hfib 1]
    refine sum_nbij' (fun y => (v⁻¹ : (ZMod N)ˣ) * y) (fun y => (v : ZMod N) * y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hvinv : f (v⁻¹ : (ZMod N)ˣ) = (u⁻¹ : (ZMod M)ˣ) := by
        have h1 : (u : ZMod M) * f (v⁻¹ : (ZMod N)ˣ) = 1 := by
          rw [← hv, ← map_mul, Units.mul_inv, map_one]
        exact Units.eq_inv_of_mul_eq_one_left h1
      rw [map_mul, hvinv, (mem_filter.mp hy).2, Units.inv_mul]
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [map_mul, hv, (mem_filter.mp hy).2, mul_one]
    · intro y _; rw [← mul_assoc, Units.mul_inv, one_mul]
    · intro y _; rw [← mul_assoc, Units.inv_mul, one_mul]
    · intro y _; exact (horbit v⁻¹ y).symm
  have hcop_iff : ∀ z : ZMod N, z.val.Coprime M ↔ IsUnit (f z) := by
    intro z
    have hcast : f z = (z.val : ZMod M) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      rw [map_natCast]
    rw [hcast, ZMod.isUnit_iff_coprime]
  rw [card_eq_sum_card_fiberwise
    (f := fun q : ZMod N × ZMod N => f (q.1 - q.2))
    (t := (univ : Finset (ZMod M)ˣ).image (fun u : (ZMod M)ˣ => (u : ZMod M)))]
  · rw [sum_image (fun a _ b _ h => Units.ext h)]
    have hterm : ∀ u ∈ (univ : Finset (ZMod M)ˣ),
        (((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).filter fun q =>
          f (q.1 - q.2) = (u : ZMod M)).card =
          ((S ×ˢ S).filter fun q => f (q.1 - q.2) = 1).card := by
      intro u _
      have hfilt : (((S ×ˢ S).filter fun q => (q.1 - q.2).val.Coprime M).filter fun q =>
          f (q.1 - q.2) = (u : ZMod M)) =
          ((S ×ˢ S).filter fun q => f (q.1 - q.2) = (u : ZMod M)) := by
        ext q
        simp only [mem_filter, hcop_iff]
        constructor
        · rintro ⟨⟨hqS, _⟩, heq⟩; exact ⟨hqS, heq⟩
        · rintro ⟨hqS, heq⟩; exact ⟨⟨hqS, heq ▸ u.isUnit⟩, heq⟩
      rw [hfilt, hcnt_unit u]
    rw [sum_congr rfl hterm, sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
  · intro q hq
    obtain ⟨u, hu⟩ := (hcop_iff (q.1 - q.2)).mp (mem_filter.mp hq).2
    exact mem_image.mpr ⟨u, mem_univ _, hu⟩

private lemma cauchy_schwarz_mod {N r : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hr : r.Prime) (hrN : r ∣ N) :
    r * ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card ≤ (r - 1) * S.card ^ 2 := by
  have : NeZero r := ⟨hr.ne_zero⟩
  let f := ZMod.castHom hrN (ZMod r)
  let w : ZMod r → ℕ := fun i => (S.filter fun x => f x = i).card
  have hsum : ∑ i : ZMod r, w i = S.card := by
    simpa [w] using (card_eq_sum_card_fiberwise (s := S) (t := univ) (f := f)
      (fun _ _ => mem_univ _)).symm
  have hdiv_iff : ∀ x y : ZMod N, r ∣ (x - y).val ↔ f x = f y := by
    intro x y
    have hcast : f (x - y) = ((x - y).val : ZMod r) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rw [← ZMod.natCast_eq_zero_iff, ← hcast, map_sub, sub_eq_zero]
  have hdiag : ((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).card = ∑ i : ZMod r, w i ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun z : ZMod N × ZMod N => f z.1)
      (t := (univ : Finset (ZMod r))) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    have hfilt : (((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).filter fun z => f z.1 = i) =
        (S.filter fun x => f x = i) ×ˢ (S.filter fun y => f y = i) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, hdiv_iff]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxi⟩; exact ⟨⟨hx, hxi⟩, ⟨hy, hxy.symm.trans hxi⟩⟩
      · rintro ⟨⟨hx, hxi⟩, ⟨hy, hyi⟩⟩; exact ⟨⟨⟨hx, hy⟩, hxi.trans hyi.symm⟩, hxi⟩
    rw [hfilt, card_product, sq]
  have hcomp : ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card +
      ((S ×ˢ S).filter fun z => r ∣ (z.1 - z.2).val).card = S.card ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := S ×ˢ S)
      (p := fun z : ZMod N × ZMod N => r ∣ (z.1 - z.2).val)
    rw [card_product, ← sq] at h
    omega
  have hid : ∑ i : ZMod r, ∑ j : ZMod r, ((w i : ℤ) - (w j : ℤ)) ^ 2 =
      2 * ((r : ℤ) * ∑ i : ZMod r, (w i : ℤ) ^ 2 - (S.card : ℤ) ^ 2) := by
    have hexp : ∀ i j : ZMod r,
        ((w i : ℤ) - (w j : ℤ)) ^ 2 = (w i : ℤ) ^ 2 - 2 * (w i : ℤ) * (w j : ℤ) + (w j : ℤ) ^ 2 := by
      intro i j; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hmid : ∑ i : ZMod r, ∑ j : ZMod r, 2 * (w i : ℤ) * (w j : ℤ) =
        2 * (∑ i : ZMod r, (w i : ℤ)) ^ 2 := by
      rw [sq, sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun j _ => by ring
    have hsumZ : ∑ i : ZMod r, (w i : ℤ) = (S.card : ℤ) := by exact_mod_cast hsum
    rw [hmid, hsumZ, ← Finset.mul_sum]
    ring
  have hnonneg : 0 ≤ ∑ i : ZMod r, ∑ j : ZMod r, ((w i : ℤ) - (w j : ℤ)) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hcs_int : (S.card : ℤ) ^ 2 ≤ (r : ℤ) * ∑ i : ZMod r, (w i : ℤ) ^ 2 := by linarith
  have hcs : S.card ^ 2 ≤ r * ∑ i : ZMod r, w i ^ 2 := by exact_mod_cast hcs_int
  have hr1 : 1 ≤ r := hr.one_le
  rw [hdiag] at hcomp
  have hmul : r * ((S ×ˢ S).filter fun z => ¬ r ∣ (z.1 - z.2).val).card +
      r * ∑ i : ZMod r, w i ^ 2 = r * S.card ^ 2 := by
    rw [← mul_add, hcomp]
  have hsub : r * S.card ^ 2 = (r - 1) * S.card ^ 2 + S.card ^ 2 := by
    calc r * S.card ^ 2 = ((r - 1) + 1) * S.card ^ 2 := by congr 1; omega
      _ = (r - 1) * S.card ^ 2 + S.card ^ 2 := by ring
  omega



private lemma factorization_paqbr {N a b c p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N = p ^ a * q ^ b * r^c) :
    N.factorization p = a ∧ N.factorization q = b ∧ N.factorization r = c := by
  have hfac : ∀ π : ℕ, N.factorization π =
      (if p = π then a else 0) + (if q = π then b else 0) + (if r = π then c else 0) := by
    intro π
    rw [hN, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
        (pow_ne_zero _ hr.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
    simp only [Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
      hr.factorization_pow, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac p]; simp [hpq.symm, hpr.symm]
  · rw [hfac q]; simp [hpq, hqr.symm]
  · rw [hfac r]; simp [hpr, hqr]

private lemma factor_paqbr {N a b c p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N = p ^ a * q ^ b * r^c) (hst : s * t = N) (hs_pos : 0 < s) (ht_pos : 0 < t) :
    ∃ sa sb sr ta tb tr : ℕ,
      sa + ta = a ∧ sb + tb = b ∧ sr + tr = c ∧
      s = p ^ sa * q ^ sb * r ^ sr ∧ t = p ^ ta * q ^ tb * r ^ tr := by
  have hfacN := factorization_paqbr hp hq hr hpq hpr hqr hN
  have hsub : ∀ X : ℕ, X ∣ N → X.primeFactors ⊆ ({p, q, r} : Finset ℕ) := by
    intro X hXN π hπ
    rw [Nat.mem_primeFactors] at hπ
    have hπN : π ∣ p ^ a * q ^ b * r^c := hN ▸ hπ.2.1.trans hXN
    rcases hπ.1.dvd_mul.mp hπN with h1 | h3
    · rcases hπ.1.dvd_mul.mp h1 with h2 | h4
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hp).mp (hπ.1.dvd_of_dvd_pow h2); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hq).mp (hπ.1.dvd_of_dvd_pow h4); simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hr).mp (hπ.1.dvd_of_dvd_pow h3); simp [this]
  have hrep : ∀ X : ℕ, 0 < X → X ∣ N →
      X = p ^ (X.factorization p) * q ^ (X.factorization q) * r ^ (X.factorization r) := by
    intro X hX hXN
    have hprod : X = ∏ π ∈ ({p, q, r} : Finset ℕ), π ^ (X.factorization π) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hX.ne']
      refine prod_subset (hsub X hXN) fun π _ hnot => ?_
      have hz : X.factorization π = 0 := by
        by_contra hne
        have hmem : π ∈ X.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem
        exact hnot hmem
      dsimp only
      rw [hz, pow_zero]
    calc X = ∏ π ∈ ({p, q, r} : Finset ℕ), π ^ (X.factorization π) := hprod
      _ = p ^ (X.factorization p) * q ^ (X.factorization q) * r ^ (X.factorization r) := by
          rw [prod_insert (by simp [hpq, hpr]), prod_insert (by simp [hqr]), prod_singleton]
          ring
  refine ⟨s.factorization p, s.factorization q, s.factorization r,
    t.factorization p, t.factorization q, t.factorization r, ?_, ?_, ?_,
    hrep s hs_pos ⟨t, hst.symm⟩, hrep t ht_pos ⟨s, hst.symm.trans (mul_comm _ _)⟩⟩
  · have h := congrArg (fun k => k.factorization p) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.1] at h
    exact h
  · have h := congrArg (fun k => k.factorization q) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.2.1] at h
    exact h
  · have h := congrArg (fun k => k.factorization r) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.2.2] at h
    exact h



private lemma balanced {a b i j q r k c s t C : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qr : 2 ≠ r) (ha : 4 ≤ a) (big : 5 ≤ q) (large : 2^(a-1) ≤ q+1)
    (le : i ≤ a) (es : s=2^i*q^j) (et : t=2^(a-i)*q^k*r^c)
    (low : (q-1)*(2^a*q^b) ≤ q*s^2) (hi : (q-1)*s^2 ≤ q*(2^a*q^b))
    (hc : C*(2^a*q^b)=s^3)
    (proj : ∃ D : ℕ, 0<D ∧ s^2 ∣ q^b*t*D ∧ q^b*D ≤ s^2) :
    2*i=a ∧ 2*j=b := by
  have pq : 2≠q := by omega
  have p := Nat.prime_two
  have poq := hq.pos
  have s0 : 0 < s := by rw [es]; positivity
  have qb : 0 < q^b := pow_pos hq.pos _
  have lt : 2^a < 4*(q-1) := by
    have e : 2^(a-1)*2=2^a := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have i0 : 0 < i := by
    by_contra! h
    have d : 2 ∣ s^3 := by
      rw [←hc]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
    have ds := p.dvd_of_dvd_pow d
    rw [es,show i=0 by omega,pow_zero,one_mul] at ds
    exact pq ((Nat.prime_dvd_prime_iff_eq p hq).mp (p.dvd_of_dvd_pow ds))
  have sq : s^2 = 2^(2*i)*q^(2*j) := by rw [es,mul_pow,←pow_mul,←pow_mul,mul_comm i,mul_comm j]
  have ej : 2*j=b := by
    rcases lt_trichotomy (2*j) b with l|e|g
    · have inner : i<a := by
        by_contra! h
        obtain rfl : i=a := by omega
        obtain ⟨D,pos,dv,bnd⟩ := proj
        rw [sq] at dv bnd
        rw [et,Nat.sub_self,pow_zero,one_mul] at dv
        have co := (((Nat.coprime_primes p hq).mpr pq).pow_right b).mul_right
          ((((Nat.coprime_primes p hq).mpr pq).pow_right k).mul_right
            (((Nat.coprime_primes p hr).mpr qr).pow_right c))
        have div : 2^(2*i) ∣ D :=
          (co.pow_left _).dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans dv)
        have w := (Nat.mul_le_mul_left (q^b) (Nat.le_of_dvd pos div)).trans bnd
        rw [mul_comm (q^b)] at w
        exact (pow_lt_pow_right₀ hq.one_lt l).not_ge (Nat.le_of_mul_le_mul_left w (by positivity))
      have bound : 4*(q*s^2) ≤ 2^a*(2^a*q^b) := by
        rw [sq]
        calc
          _ = 2^(2*i+2)*q^(2*j+1) := by rw [pow_add,pow_succ]; ring
          _ ≤ 2^(a+a)*q^b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.pow_le_pow_right poq l)
          _ = _ := by rw [pow_add,mul_assoc]
      have h := (Nat.mul_le_mul_left 4 low).trans bound
      rw [←mul_assoc] at h
      exfalso
      exact lt.not_ge (Nat.le_of_mul_le_mul_right h (by positivity))
    · exact e
    · have l : 4*(q^b*q) ≤ s^2 := by
        rw [sq,←pow_succ]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 2≤2*i by omega)) (Nat.pow_le_pow_right poq g)
      have hh := (Nat.mul_le_mul_left (q-1) l).trans hi
      have hh' : 4*(q-1)*(q^b*q) ≤ 2^a*(q^b*q) := by
        calc
          _ = (q-1)*(4*(q^b*q)) := by ring
          _ ≤ q*(2^a*q^b) := hh
          _ = _ := by ring
      exfalso
      exact lt.not_ge (Nat.le_of_mul_le_mul_right hh' (by positivity))
  rw [ej] at sq
  refine ⟨?_,ej⟩
  rcases lt_trichotomy (2*i) a with l|e|g
  · have step : 2*s^2 ≤ 2^a*q^b := by
      rw [sq,←mul_assoc,←pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)
    have h := (Nat.mul_le_mul_left (q-1) step).trans low
    rw [←mul_assoc] at h
    have := Nat.le_of_mul_le_mul_right h (by positivity)
    omega
  · exact e
  · have step : 2*(2^a*q^b) ≤ s^2 := by
      rw [sq,←mul_assoc,←pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) g)
    have h := (Nat.mul_le_mul_left (q-1) step).trans hi
    rw [←mul_assoc] at h
    have := Nat.le_of_mul_le_mul_right h (by positivity)
    omega



private theorem one_power {N p a : ℕ} [NeZero N] {S T : Finset (ZMod N)}
    (hp : p.Prime) (ha : 0 < a) (d : p ^ a ∣ N)
    (hd : IsFormallyDual S T) (hprim : IsPrimitive S)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u * z) = nu S z) :
    ∃ D : ℕ, 0 < D ∧ S.card ^ 2 ∣ p ^ a * T.card * D ∧ p ^ a * D ≤ S.card ^ 2 := by
  have hpN := (dvd_pow_self p ha.ne').trans d
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let D := ((S ×ˢ S).filter fun z => ZMod.castHom d (ZMod (p ^ a)) (z.1 - z.2) = 1).card
  let U := (S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime (p ^ a)
  have size : U.card = (p ^ a).totient * D := card_coprime_eq_totient_mul d inv
  refine ⟨D, ?_, card_sq_dvd_proj_diff d hd, ?_⟩
  · obtain ⟨x, hx, y, hy, nd, _⟩ := exists_two_prime_diff hd.1 hprim hp hp hpN hpN
    have pos : 0 < U.card := card_pos.mpr
      ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩,
        (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right _⟩⟩
    exact Nat.pos_of_ne_zero (fun z => by rw [size, z, mul_zero] at pos; omega)
  have sub : U ⊆ (S ×ˢ S).filter fun z => ¬ p ∣ (z.1 - z.2).val := by
    intro z hz
    obtain ⟨m, c⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m, hp.coprime_iff_not_dvd.mp
      (c.coprime_dvd_right (dvd_pow_self p ha.ne')).symm⟩
  have b := (Nat.mul_le_mul_left p (card_le_card sub)).trans (cauchy_schwarz_mod S hp hpN)
  have ee : p * p ^ (a - 1) = p ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
  rw [size, Nat.totient_prime_pow hp ha, ← mul_assoc, ← mul_assoc, ee, mul_comm (p ^ a), mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.sub_pos_of_lt hp.one_lt)



private lemma arm_arith (A B q s V U : ℕ) (ap : 4 ≤ A) (pos : 0 < s)
    (qs : A^2 ≤ 2*(q+1)) (sz : s=A*B) (v : (q-1)*B ≤ 2*V)
    (small : V ≤ s) (lo : 2*s^2 ≤ 5*U) (hi : U ≤ 2*(s-V)*V) : False := by
  have sm : 3*A ≤ 2*(q-1) := by
    have := Nat.mul_le_mul_right A ap
    nlinarith [show q ≤ q-1+1 by omega]
  have major : 3*s ≤ 4*V := by
    nlinarith only [sz, Nat.mul_le_mul_right B sm, v]
  have bd : 8*U ≤ 3*s^2 := by
    have t : 3*s*(3*s)+4*V*(4*V) ≥ 2*(3*s)*(4*V) := by
      exact_mod_cast (by nlinarith only [sq_nonneg ((3:ℤ)*s-4*V)] :
        (3:ℤ)*s*(3*s)+4*V*(4*V) ≥ 2*(3*s)*(4*V))
    have ev := Nat.sub_add_cancel small
    nlinarith only [hi,congrArg (·*V) ev, major,t, Nat.mul_le_mul_right s major]
  nlinarith only [lo,bd,show 0<s^2 by positivity]

private lemma support {N q B : ℕ} [NeZero N] (hq : q.Prime) (hqN : q ∣ N) (two : 2 ∣ N)
    (S : Finset (ZMod N)) (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z)
    (pop : ∀ i : ℕ, B ∣ (S.filter fun x => x.val%q=i).card)
    (y0 : ZMod q) (x0 : ZMod 2)
    (arm : ∀ x∈S, ZMod.castHom hqN (ZMod q) x ≠ y0 → ZMod.castHom two (ZMod 2) x=x0)
    (wit : ∃ t : ZMod N, 0<nu S t ∧ ZMod.castHom two (ZMod 2) t≠0 ∧
      ZMod.castHom hqN (ZMod q) t≠0) :
    (q-1)*B ≤ 2*(S.filter fun x => ZMod.castHom hqN (ZMod q) x ≠ y0).card := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let f := ZMod.castHom hqN (ZMod q)
  let g := ZMod.castHom two (ZMod 2)
  let A := S.filter fun x => f x ≠ y0
  let J := A.image f
  obtain ⟨t,nt,gt,ft⟩ := wit
  have covers : (univ.erase (0 : ZMod q)) ⊆
      (J.image (·-y0)) ∪ (J.image (y0-·)) := by
    intro z hz
    have zn := (mem_erase.mp hz).1
    let w := Units.mk0 (z / f t) (div_ne_zero zn ft)
    obtain ⟨u,hu⟩ := castHom_units_surjective hqN w
    have uv : f (↑u*t) = z := by
      rw [map_mul,show f (u:ZMod N)=↑w from hu]
      exact div_mul_cancel₀ z ft
    have gu : g (↑u*t) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero (u.isUnit.map g).ne_zero gt
    have pos : 0<nu S (↑u*t) := by rw [inv];exact nt
    obtain ⟨⟨x,y⟩,xy⟩ := card_pos.mp pos
    obtain ⟨m,e⟩ := mem_filter.mp xy
    obtain ⟨hx,hy⟩ := mem_product.mp m
    change ↑u*t=x-y at e
    rw [e,map_sub] at uv gu
    have fp : f x ≠ f y := sub_ne_zero.mp (uv.trans_ne zn)
    have gp : g x ≠ g y := sub_ne_zero.mp gu
    by_cases h : f x=y0
    · have off : f y ≠ y0 := by rw [←h];exact fp.symm
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨f y,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,off⟩,rfl⟩,by rw [←h];exact uv⟩))
    · have center : f y=y0 := by
        by_contra off
        exact gp ((arm x hx h).trans (arm y hy off).symm)
      exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨f x,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩,by rw [←center];exact uv⟩))
  have count : q-1 ≤ 2*J.card := by
    have le := (card_le_card covers).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at le
    rw [two_mul]
    exact le.trans (Nat.add_le_add card_image_le card_image_le)
  have size : J.card*B ≤ A.card := by
    calc
      _ = ∑ _ ∈ J, B := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ J, (A.filter fun x => f x = i).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        have off := (mem_filter.mp hx).2
        have eq : (A.filter fun y => f y=f x) =
            (S.filter fun y => y.val%q=(f x).val) := by
          ext y
          have cast : (f y).val = y.val%q := by
            simp only [f,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
          have ve : (f y).val = (f x).val ↔ f y=f x := by
            constructor
            · intro e
              simpa using congrArg (fun n : ℕ => (n:ZMod q)) e
            · exact fun h => congrArg ZMod.val h
          simp only [A,mem_filter,←cast,ve]
          exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ off⟩,h.2⟩⟩
        refine Nat.le_of_dvd (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩) ?_
        rw [eq]
        exact pop _
      _ = A.card := (card_eq_sum_card_fiberwise (s:=A) (t:=J) (f:=f)
        (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩)).symm
  have h := Nat.mul_le_mul_right B count
  rw [mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left 2 size)




theorem small_q {N M q r a b c C : ℕ} [NeZero N] [NeZero M]
    (hq : q.Prime) (hr : r.Prime) (pr : 2 ≠ r) (qr : q ≠ r)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (big : 5 ≤ q) (em : M=2^a*q^b) (en : N=M*r^c) (cpos : 2≤c)
    (S T : Finset (ZMod N)) (hd : IsFormallyDual S T) (ps : IsPrimitive S)
    (card : S.card*T.card=N) (nd : ¬r∣S.card)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z)
    (low : (q-1)*M ≤ q*S.card^2) (hi : (q-1)*S.card^2 ≤ q*M)
    (hc : C*M=S.card^3) (zero : nu S 1=0)
    (mass : M.totient ≤ ((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card) :
    q+1 < 2^(a-1) := by
  classical
  by_contra! large
  have pq : 2 ≠ q := by omega
  have hp := Nat.prime_two
  have pos := hd.1.card_pos
  have : NeZero q := ⟨hq.ne_zero⟩
  have pm : 2 ∣ M := by rw [em]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have qm : q^b ∣ M := by rw [em]; exact dvd_mul_left _ _
  have qm' := (dvd_pow_self q (by omega : b≠0)).trans qm
  have mn : M ∣ N := by rw [en]; exact dvd_mul_right _ _
  have pn := pm.trans mn
  have qn := qm'.trans mn
  have rn : r ∣ N := by rw [en]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  obtain ⟨i,j,v,l,k,w,u1,u2,u3,es,et⟩ :=
    factor_paqbr hp hq hr pq pr qr (en.trans (congrArg (·*r^c) em)) card pos hd.2.1.card_pos
  have vz : v=0 := by
    by_contra n
    exact nd (by rw [es];exact dvd_mul_of_dvd_right (dvd_pow_self _ n) _)
  rw [vz,pow_zero,mul_one] at es
  rw [show w=c by omega,show l=a-i by omega] at et
  have proj := one_power hq (by omega) (qm.trans mn) hd ps inv
  obtain ⟨ei,ej⟩ := balanced hq hr pr ha big large (by omega : i ≤ a) es et
    (by rwa [←em]) (by rwa [←em]) (C:=C) (by rwa [←em]) proj
  have sq : S.card^2=M := by
    rw [es,mul_pow,←pow_mul,←pow_mul,mul_comm i,mul_comm j,ei,ej,em]
  have pop := FullPopulation N q j hq (by omega) (by omega) (by rw [ej];exact qm.trans mn)
    S (by rw [es]; exact dvd_mul_left _ _) inv
  obtain ⟨x0,y0,z0,ax⟩ := axes_of_nu1_zero hp hq hr (by omega) pr qr
    (by omega) (by omega) em en pn qn rn hd.1 ps inv zero
  let f := ZMod.castHom pn (ZMod 2)
  let g := ZMod.castHom qn (ZMod q)
  have arm : ∀ x∈S, g x ≠ y0 → f x=x0 := by
    intro x hx h
    rcases ax x hx with ⟨_,e⟩|⟨_,e,_⟩|⟨e,_,_⟩
    · exact (h e).elim
    · exact (h e).elim
    · exact e
  let A := S.filter fun x => g x ≠ y0
  let B := S.filter fun x => ¬g x ≠ y0
  let U := (S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M
  have nz {p : ℕ} (h : p.Prime) (dp : p∣M) (d : p∣N)
      {t : ZMod N} (c : t.val.Coprime M) : ZMod.castHom d (ZMod p) t ≠ 0 := by
    intro e
    conv_lhs at e => rw [← ZMod.natCast_zmod_val t]
    rw [map_natCast,ZMod.natCast_eq_zero_iff] at e
    exact (h.coprime_iff_not_dvd.mp (c.coprime_dvd_right dp).symm) e
  have up : 0 < U.card := (Nat.totient_pos.mpr (NeZero.pos M)).trans_le mass
  obtain ⟨⟨x,y⟩,m⟩ := card_pos.mp up
  obtain ⟨xy,c⟩ := mem_filter.mp m
  have diff : 0 < nu S (x-y) :=
    card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨xy,rfl⟩⟩
  have vbound := support hq qn pn S inv pop y0 x0 arm
    ⟨x-y,diff,nz hp pm pn c,nz hq qm' qn c⟩
  have pairs : U ⊆ (B ×ˢ A) ∪ (A ×ˢ B) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨mem,co⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp mem
    change (u-v).val.Coprime M at co
    have ne : f u ≠ f v := sub_ne_zero.mp (by rw [←map_sub];exact nz hp pm pn co)
    have ng : g u ≠ g v := sub_ne_zero.mp (by rw [←map_sub];exact nz hq qm' qn co)
    by_cases h : g u=y0
    · have off : g v ≠ y0 := by rw [←h];exact ng.symm
      exact mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨hu,not_not.mpr h⟩,
        mem_filter.mpr ⟨hv,off⟩⟩))
    · have center : ¬g v ≠ y0 := fun off => ne ((arm u hu h).trans (arm v hv off).symm)
      exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨hu,h⟩,
        mem_filter.mpr ⟨hv,center⟩⟩))
  have sub : A.card+B.card=S.card := card_filter_add_card_filter_not _
  have cop := (Nat.coprime_primes hp hq).mpr pq
  have phi : 2*q*M.totient = (q-1)*M := by
    rw [em,Nat.totient_mul ((cop.pow_left a).pow_right b),
      Nat.totient_prime_pow hp (by omega),Nat.totient_prime_pow hq (by omega)]
    have ep : 2*2^(a-1)=2^a := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    have eq : q*q^(b-1)=q^b := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    conv_rhs => rw [←ep,←eq]
    ring
  refine arm_arith (2^i) (q^j) q S.card A.card U.card
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i by omega)) pos
    ?_ es vbound (by omega) ?_ ?_
  · rw [←pow_mul,mul_comm i,ei]
    have e : 2*2^(a-1)=2^a := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    omega
  · rw [sq]
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    have ht := Nat.mul_le_mul_right M (show 4*q ≤ 5*(q-1) by omega)
    change M.totient ≤ U.card at mass
    nlinarith only [ht,phi,Nat.mul_le_mul_left q mass]
  · have hbnd := (card_le_card pairs).trans (card_union_le _ _)
    rw [card_product,card_product] at hbnd
    rw [show S.card-A.card=B.card by omega]
    nlinarith only [hbnd]

end Unsplit.Arms



namespace LinearEnd

private lemma bound {s E M C : ℕ} (h : s^3 ≤ C*M)
    (b : 4*C ≤ 5*E) : 4*s^3 ≤ 5*E*M := by
  calc
    _ ≤ 4*(C*M) := Nat.mul_le_mul_left _ h
    _ = 4*C*M := by ring
    _ ≤ _ := Nat.mul_le_mul_right M b

private lemma odd_case {s E M U C : ℕ} (hs : 0<s) (hm : 0<M) (h : s^3 ≤ C*M)
    (b : 4*C ≤ 5*E) (u : 8*M ≤ 15*U)
    (l : 2*U ≤ s^2) (t : 4*s^2 ≤ 5*M) (e : E^2+U ≤ s^2) : False := by
  have x := bound h b
  have big : 64*s ≤ 75*E := by
    apply Nat.le_of_mul_le_mul_right _ hm
    nlinarith only [x, Nat.mul_le_mul_right s (show 16*M ≤ 15*s^2 by omega)]
  have sq := Nat.pow_le_pow_left big 2
  have low : 32*s^2 ≤ 75*U := by omega
  nlinarith only [sq, low, e, show 0<s^2 by positivity]

private lemma even_case {s E M U C : ℕ} (hs : 0<s) (h : s^3 ≤ C*M)
    (b : 4*C ≤ 5*E) (u : 2*M ≤ 5*U)
    (es : E ≤ s) (e : U ≤ 2*E*(s-E)) : False := by
  have x := bound h b
  have cubic : 27*E^2*(s-E) ≤ 4*s^3 := by
    have nonneg := mul_nonneg (sq_nonneg ((3:ℤ)*E-2*s))
      (show 0 ≤ (3:ℤ)*E+s by positivity)
    have goal : 27*(E:ℤ)^2*(↑(s-E:ℕ):ℤ) ≤ 4*(s:ℤ)^3 := by
      rw [Int.natCast_sub es]
      nlinarith only [nonneg]
    exact_mod_cast goal
  have step : M ≤ 5*E*(s-E) := by nlinarith only [u,e]
  have lt : 4*s^3 ≤ 25*E^2*(s-E) := by
    nlinarith only [x, Nat.mul_le_mul_left (5*E) step]
  have ep : 0 < s^3 := by positivity
  nlinarith only [cubic, lt, ep]

private lemma small_case {s E M C : ℕ} (hs : 0<s) (hm : 1296≤M)
    (h : s^3 ≤ C*M) (b : 2*C ≤ 3*E) (low : 2*M ≤ 3*s^2)
    (hi : 2*s^2 ≤ 3*M) (es : E ≤ s)
    (small : 2*M ≤ 3*(s-E)^2 ∨ E≤12) : False := by
  have big : 4*s ≤ 9*E := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<M by omega)
    nlinarith only [Nat.mul_le_mul_right s low,h,Nat.mul_le_mul_right M b]
  rcases small with small|small
  · have step := Nat.pow_le_pow_left (show 9*(s-E) ≤ 5*s by omega) 2
    nlinarith only [hi,small,step,show 0<s^2 by positivity]
  · have step := Nat.pow_le_pow_left (show s ≤ 27 by omega) 2
    omega


private lemma scale {q m n : ℕ} (big : 5 ≤ q) (h : (q-1)*n ≤ q*m) : 4*n ≤ 5*m := by
  by_contra! hbad
  have hn : m ≤ n := by omega
  have e : q = q-1+1 := by omega
  nlinarith only [hbad,h,congrArg (·*m) e,
    Nat.mul_le_mul_left (q-1-4) hn,
    congrArg (·*m) (show q-1-4+4=q-1 by omega),
    congrArg (·*n) (show q-1-4+4=q-1 by omega)]

theorem solve :
    ∀ (M p q a b s C E : ℕ), p.Prime → q.Prime → p<q → 4≤a → 4≤b →
    M=p^a*q^b → 0 < s → s^3 ≤ C*M → (q-1)*M ≤ q*s^2 → (q-1)*s^2 ≤ q*M →
    2*M.totient ≤ s^2 → (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) → E ≤ s →
    p*M.totient*C ≤ (p-1)*M*E →
    (5≤q → E^2+M.totient ≤ s^2 ∧ (p=2 → M.totient ≤ 2*E*(s-E))) →
    (q=3 → 2*M.totient ≤ (s-E)^2 ∨ E≤12) → False := by
  intro M p q a b s C E hp hq pq ha hb eq hs h low hi minU casesP sub parseval single dbl
  have pp := hp.two_le
  have pos : 0 < M := by rw [eq]; exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have cop := (Nat.coprime_primes hp hq).mpr pq.ne
  have phi : p*q*M.totient = (q-1)*((p-1)*M) := by
    rw [eq, Nat.totient_mul ((cop.pow_left a).pow_right b),
      Nat.totient_prime_pow hp (by omega),Nat.totient_prime_pow hq (by omega)]
    have ep : p * p^(a-1)=p^a := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    have eq' : q * q^(b-1)=q^b := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    conv_rhs => rw [←ep,←eq']
    ring
  have den : 0 < (p-1)*M := Nat.mul_pos (by omega) pos
  have en : (q-1)*C ≤ q*E := by
    apply Nat.le_of_mul_le_mul_right _ den
    calc
      _ = p*q*M.totient*C := by rw [phi]; ring
      _ = q*(p*M.totient*C) := by ring
      _ ≤ q*((p-1)*M*E) := Nat.mul_le_mul_left _ parseval
      _ = _ := by ring
  by_cases small : q=3
  · have two : p=2 := by omega
    obtain rfl := two
    obtain rfl := small
    have big : 1296≤M := by
      rw [eq]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
        (Nat.pow_le_pow_right (by decide : 0 < 3) hb)
    norm_num at en low hi phi
    apply small_case hs big h en low hi sub
    rcases dbl rfl with he|he
    · left; omega
    · exact Or.inr he
  have big : 5 ≤ q := by
    by_contra! tiny
    have eq4 : q=4 := by omega
    rw [eq4] at hq
    norm_num at hq
  have val := scale big en
  have size := scale big hi
  have mass : 4*((p-1)*M) ≤ 5*(p*M.totient) :=
    scale big (by rw [←phi]; exact le_of_eq (by ring))
  rcases casesP with rfl|⟨rfl,_⟩
  · norm_num at mass
    exact even_case hs h val (show 2*M ≤ 5*M.totient by omega) sub ((single big).2 rfl)
  · norm_num at mass
    exact odd_case hs pos h val (show 8*M ≤ 15*M.totient by omega) minU size (single big).1

end LinearEnd



open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
namespace LinearAntipodal

private lemma chi_mul_eq_chi_one {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma chi_eq_one_iff {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = 1 ↔ y * x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact chi_one_ne_one hne (by rw [← chi_mul_eq_chi_one]; exact h)
  · intro h
    rw [chi_mul_eq_chi_one, h, chi_zero_right]


private lemma faithful {M : ℕ} [NeZero M] (u : (ZMod M)ˣ) :
    Function.Injective (chi M ↑u) := by
  intro x y he
  have n : chi M ↑u y ≠ 0 := by
    intro e
    simpa [e] using norm_chi (u : ZMod M) y
  have h : chi M ↑u (x-y)=1 := by
    apply mul_right_cancel₀ n
    rw [← chi_add_right,sub_add_cancel,he,one_mul]
  have kill := (chi_eq_one_iff _ _).mp h
  exact sub_eq_zero.mp (u.isUnit.mul_right_eq_zero.mp kill)

theorem solve :
    ∀ (N M D c : ℕ) [NeZero N] [NeZero M], M=24*D → 0<D →
    ∀ E : Finset (ZMod N), (∀ x∈E, x.val%D=c) →
    (∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y) →
    ∃ A : Finset (ZMod N), A⊆E ∧ A.card ≤ 12 ∧
      ∀ u : (ZMod M)ˣ, (∑ x ∈ A, chi M ↑u (x.val:ZMod M)) =
        ∑ x ∈ E, chi M ↑u (x.val:ZMod M) := by
  classical
  intro N M D c _ _ eq dp E hc inj
  let L := 12*D
  have dl : D ∣ L := dvd_mul_left _ _
  have pl : 0 < L := by unfold L; positivity
  let f := fun x : ZMod N => x.val%L
  let solo := fun x => ∀ y ∈ E, f x=f y → x=y
  let A := E.filter solo
  let B := E.filter fun x => ¬solo x
  have bound : A.card ≤ 12 := by
    rw [← card_range 12]
    apply card_le_card_of_injOn (fun x => f x / D)
    · intro x _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul dp).mpr (Nat.mod_lt _ pl))
    · intro x hx y hy he
      obtain ⟨xe,xx⟩ := mem_filter.mp hx
      have ye := (mem_filter.mp hy).1
      apply xx y ye
      have same : f x % D = f y % D := by
        unfold f
        rw [Nat.mod_mod_of_dvd _ dl, Nat.mod_mod_of_dvd _ dl,hc x xe,hc y ye]
      exact (Nat.mod_add_div (f x) D).symm.trans
        ((congrArg₂ (·+·) same (congrArg (D*·) he)).trans (Nat.mod_add_div (f y) D))
  refine ⟨A,filter_subset _ _,bound,?_⟩
  intro u
  let F := fun x : ZMod N => chi M ↑u (x.val:ZMod M)
  have unique : ∀ x∈E, ∀ y∈E, F x=F y → x=y := by
    intro x hx y hy he
    exact inj x hx y hy ((ZMod.natCast_eq_natCast_iff _ _ _).mp (faithful u he))
  have neg : ∀ x∈E, ∀ y∈E, f x=f y → x≠y → F x= -F y := by
    intro x hx y hy ff ne
    have tw : (2*x.val:ℕ) ≡ 2*y.val [MOD M] := by
      change 2*x.val%M=2*y.val%M
      have em : M = 2*L := by unfold L; omega
      rw [em,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
      exact congrArg (2*·) ff
    have e : (x.val:ZMod M)+(x.val:ZMod M)=(y.val:ZMod M)+(y.val:ZMod M) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,two_mul] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr tw
    have h : F x ^ 2 = F y ^ 2 := by
      unfold F
      rw [sq,sq,←chi_add_right,←chi_add_right,e]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (fun h => ne (unique x hx y hy h))
  have pair : ∀ x ∈ B, ∃ y∈B, F x= -F y ∧ y≠x := by
    intro x hx
    obtain ⟨xe,n⟩ := mem_filter.mp hx
    unfold solo at n
    push Not at n
    obtain ⟨y,ye,ff,ne⟩ := n
    exact ⟨y,mem_filter.mpr ⟨ye,fun sy => ne.symm (sy x xe ff.symm)⟩,
      neg x xe y ye ff ne,ne.symm⟩
  choose g gm gn gg using pair
  have zero : ∑ x∈B, F x=0 := by
    refine sum_involution g (fun x hx => by rw [gn x hx, neg_add_cancel])
      (fun x hx _ => gg x hx) gm ?_
    intro x hx
    exact unique _ (mem_filter.mp (gm _ (gm x hx))).1 x (mem_filter.mp hx).1
      ((gn x hx).trans (congrArg Neg.neg (gn _ (gm x hx))) |>.trans (neg_neg _)).symm
  have result := sum_filter_add_sum_filter_not E solo F
  change (∑ x∈A, F x) + (∑ x∈B, F x) = _ at result
  rw [zero,add_zero] at result
  exact result

end LinearAntipodal


/-!
Filtered Parseval for a set or its projection onto a cyclic quotient.
The latter counts collisions with their actual multiplicities.
Proof by Codex d6d80914 using the earlier StrongPhase argument.
-/

namespace LinearLocal

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N]
private def units (N : ℕ) [NeZero N] :=
  univ.image (fun u : (ZMod N)ˣ => (u:ZMod N))

private lemma total (N : ℕ) [NeZero N] : (units N).card = N.totient := by
  rw [units,card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]


private lemma blocks {m : ℕ} [NeZero m] (d : m ∣ N) (n : ℕ) (e : N=m*n) (b : ZMod m) :
    (univ.filter (fun y : ZMod N => ZMod.castHom d (ZMod m) y=b)).card = n := by
  let f := ZMod.castHom d (ZMod m)
  have size (i : ZMod m) : (univ.filter (fun y => f y=i)).card =
      (univ.filter (fun y => f y=b)).card := by
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective d (b-i)
    change f x=b-i at hx
    refine card_bij' (fun y _ => y+x) (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intro y h
      simp [hx,(mem_filter.mp h).2]
    · intros; abel
    · intros; abel
  have E := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)
  simp_rw [size] at E
  rw [card_univ,ZMod.card,sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (E.symm.trans e)



private lemma multi {p : ℕ} (d : p∣N) (A : Finset (ZMod N))
    (miss : ∀ y : ZMod N, p*y∉A) (F : ZMod N → ℝ)
    (hf : ∀ y, 0≤F y) :
    ∑ y : ZMod N, F (p*y) ≤ (p:ℝ) * ∑ y ∈ univ \ A, F y := by
  obtain ⟨m,hm⟩ := d
  have : NeZero m := ⟨by intro h; exact NeZero.ne N (by rw [hm,h,mul_zero])⟩
  have pp := Nat.pos_of_dvd_of_pos (show p∣N from ⟨m,hm⟩) (NeZero.pos N)
  let dm : m ∣ N := ⟨p,hm.trans (mul_comm ..)⟩
  let f := ZMod.castHom dm (ZMod m)
  have mem : ∀ y ∈ univ, (p:ZMod N)*y ∈ univ \ A :=
    fun y _ => mem_sdiff.mpr ⟨mem_univ _,miss y⟩
  rw [← sum_fiberwise_of_maps_to mem,mul_sum]
  refine sum_le_sum fun z _ => ?_
  let B := univ.filter fun y : ZMod N => p*y=z
  have le : B.card ≤ p := by
    rcases B.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have eq := blocks dm p (hm.trans (mul_comm ..)) (f x)
    refine le_trans (card_le_card ?_) eq.le
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have e : (p:ZMod N)*y=p*x := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    rw [← sub_eq_zero,← mul_sub,← ZMod.natCast_zmod_val (y-x),← Nat.cast_mul,
       ZMod.natCast_eq_zero_iff] at e
    conv_lhs at e => rw [hm]
    have t := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mul_dvd_mul_left pp e)
    rw [← map_natCast f,ZMod.natCast_zmod_val,map_sub] at t
    exact sub_eq_zero.mp t
  change (∑ y ∈ B, F (p*y)) ≤ _
  rw [sum_congr rfl (show ∀ y∈B, F (p*y)=F z from fun y hy => congrArg F (mem_filter.mp hy).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (hf z)


private lemma pl {ι : Type} (E : Finset ι) (g : ι → ZMod N) (p : ℕ) :
    ∑ y : ZMod N, ‖∑ x ∈ E, chi N (p*y) (g x)‖^2 =
    (N:ℝ)*((E ×ˢ E).filter fun z => (p:ZMod N)*(g z.1-g z.2)=0).card := by
  have point (y : ZMod N) :
      ((‖∑ x ∈ E,chi N (p*y) (g x)‖:ℝ):ℂ)^2 =
      ∑ z ∈ E ×ˢ E,chi N y (p*(g z.1-g z.2)) := by
    rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def,
      star_sum,Finset.sum_mul_sum,← Finset.sum_product']
    refine sum_congr rfl fun z _ => ?_
    rw [← chi_sub_right]
    apply (chi_eq_exp_of_intCast _ _ (((g z.1-g z.2)*(p*y)).val:ℤ) (by simp)).trans
    exact (chi_eq_exp_of_intCast _ _ _ (by simp;ring)).symm
  apply Complex.ofReal_injective
  push_cast
  simp_rw [point]
  rw [sum_comm]
  simp_rw [sum_chi_eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

private lemma portion {ι : Type} (E : Finset ι) (g : ι → ZMod N) {p C : ℕ}
    (d : p∣N) (A : Finset (ZMod N)) (miss : ∀ y : ZMod N, p*y∉A)
    (h : ∀ y ∈ A, ‖∑ x ∈ E,chi N y (g x)‖^2=(C:ℝ)) :
    p*A.card*C ≤ (p-1)*N*((E ×ˢ E).filter fun z => g z.1=g z.2).card := by
  let F (y : ZMod N) := ‖∑ x ∈ E,chi N y (g x)‖^2
  let L := (E ×ˢ E).filter fun z => g z.1=g z.2
  have v : ∑ y ∈ A,F y=(A.card:ℝ)*C := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl h
  have all : ∑ y,F y=(N:ℝ)*L.card := by
    simpa [F,L,sub_eq_zero] using pl E g 1
  have low := multi d A miss F (fun y => sq_nonneg _)
  have b : (N:ℝ)*L.card ≤ p*∑ y ∈ univ \ A,F y := by
    refine le_trans ?_ low
    change _ ≤ ∑ y : ZMod N, ‖∑ x ∈ E, chi N (p*y) (g x)‖^2
    rw [pl]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,by rw [e,sub_self,mul_zero]⟩
  have s := sum_sdiff (f:=F) (subset_univ A)
  rw [v,all] at s
  have t := add_le_add_left b ((p:ℝ)*((A.card:ℝ)*C))
  rw [← mul_add,s] at t
  have m : N*L.card+p*(A.card*C) ≤ p*(N*L.card) := by exact_mod_cast t
  change _ ≤ (p-1)*N*L.card
  rw [mul_assoc (p-1),Nat.sub_mul,one_mul,mul_assoc p]
  omega

private lemma dis {M p : ℕ} (d : M∣N) (hp : p.Prime) (div : p∣M) (y : ZMod N) :
    ¬ ((p:ZMod N)*y).val.Coprime M := by
  intro h
  have v := hp.coprime_iff_not_dvd.mp (h.coprime_dvd_right div).symm
  apply v
  rw [← ZMod.natCast_eq_zero_iff]
  let f := ZMod.castHom (div.trans d) (ZMod p)
  rw [← map_natCast f,ZMod.natCast_zmod_val,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

theorem filtered :
    ∀ (N M p C : ℕ) [NeZero N] [NeZero M], M∣N → p.Prime → p∣M →
    ∀ E : Finset (ZMod N),
    (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ E, chi N y x‖^2=(C:ℝ)) →
    p*M.totient*C ≤ (p-1)*M*E.card := by
  intro N M p C _ _ dm hp div E norm
  obtain ⟨k,e⟩ := dm
  have d : M∣N := ⟨k,e⟩
  let f := ZMod.castHom d (ZMod M)
  let A := univ.filter fun y : ZMod N => y.val.Coprime M
  have ok (y) : y ∈ A ↔ f y ∈ units M := by
    simp only [A,mem_filter,mem_univ,true_and,← ZMod.isUnit_iff_coprime,← map_natCast f,
      ZMod.natCast_zmod_val,units,mem_image]
    exact ⟨fun h => ⟨h.unit,h.unit_spec⟩,fun ⟨u,e⟩ => e ▸ u.isUnit⟩
  have size : A.card=M.totient*k := by
    rw [card_eq_sum_card_fiberwise (s:=A) (t:=units M) (f:=f) (fun y hy => (ok y).mp hy)]
    have count (x) (hx : x∈units M) : (A.filter fun y => f y=x).card=k := by
      have eq : (A.filter fun y => f y=x)=univ.filter fun y => f y=x := by
        ext y
        simp only [mem_filter,ok,mem_univ,true_and]
        exact ⟨And.right,fun e => ⟨by rwa [e],e⟩⟩
      rw [eq]
      exact blocks d k e x
    rw [sum_const_nat count,total]
  have b := portion E id (C:=C) (div.trans d) A
    (fun y h => dis d hp div y (mem_filter.mp h).2)
    (fun y h => norm y (mem_filter.mp h).2)
  have ex : ((E ×ˢ E).filter fun z => id z.1=id z.2).card=E.card := by
    rw [← nu_zero_eq E]
    simp [nu,eq_comm,sub_eq_zero]
  rw [ex,size] at b
  have kp : 0<k := Nat.pos_of_ne_zero (fun z => NeZero.ne N (by rw [e,z,mul_zero]))
  apply Nat.le_of_mul_le_mul_right _ kp
  calc
    _ = p*(M.totient*k)*C := by ring
    _ ≤ _ := b
    _ = _ := by
      conv => lhs;lhs;rhs;rw [e]
      ring

theorem projected :
    ∀ (N M p C : ℕ) [NeZero N] [NeZero M], M∣N → p.Prime → p∣M →
    ∀ E : Finset (ZMod N),
    (∀ u : (ZMod M)ˣ, ‖∑ x ∈ E, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) →
    p*M.totient*C ≤ (p-1)*M*((E ×ˢ E).filter fun z => z.1.val%M=z.2.val%M).card := by
  intro N M p C _ _ _ hp div E norm
  have b := portion E (fun x => (x.val:ZMod M)) (C:=C) div (units M) (by
    intro y h
    obtain ⟨u,_,hu⟩ := mem_image.mp h
    exact dis (dvd_refl M) hp div y (by rw [← hu]; exact ZMod.val_coe_unit_coprime u))
    (by intro y hy; obtain ⟨u,_,rfl⟩ := mem_image.mp hy;exact norm u)
  simp only [total,ZMod.natCast_eq_natCast_iff,Nat.ModEq] at b
  exact b

end LinearLocal



namespace UnsplitEnergy
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def Target : Prop :=
  ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    (∃ C e : ℕ, 1≤e ∧ (e=1 ∨ (e=2 ∧ p=2 ∧ q=3)) ∧ C*M=e*S.card^3 ∧
      (q-1)*M≤q*S.card^2 ∧ (q-1)*S.card^2≤q*M ∧
      2*M.totient≤S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧
      (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      nu S 1=0 ∧
      (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) ∧
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) ∧
      M.totient≤((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card) →
    ∃ C E : ℕ, S.card^3 ≤ C*M ∧ (q-1)*M ≤ q*S.card^2 ∧ (q-1)*S.card^2 ≤ q*M ∧
      2*M.totient ≤ S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧ E ≤ S.card ∧
      p*M.totient*C ≤ (p-1)*M*E ∧
      (5≤q → E^2+M.totient ≤ S.card^2 ∧ (p=2 → M.totient ≤ 2*E*(S.card-E))) ∧
      (q=3 → 2*M.totient ≤ (S.card-E)^2 ∨ E≤12)

def H1 : Prop :=
  ∀ (N M D c : ℕ) [NeZero N] [NeZero M], M=24*D → 0<D →
    ∀ E : Finset (ZMod N), (∀ x∈E, x.val%D=c) →
    (∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y) →
    ∃ A : Finset (ZMod N), A⊆E ∧ A.card ≤ 12 ∧
      ∀ u : (ZMod M)ˣ, (∑ x ∈ A, chi M ↑u (x.val:ZMod M)) =
        ∑ x ∈ E, chi M ↑u (x.val:ZMod M)

def H2 : Prop :=
  (∀ (N M p C : ℕ) [NeZero N] [NeZero M], M∣N → p.Prime → p∣M →
    ∀ E : Finset (ZMod N),
    (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ E, chi N y x‖^2=(C:ℝ)) →
    p*M.totient*C ≤ (p-1)*M*E.card) ∧
  (∀ (N M p C : ℕ) [NeZero N] [NeZero M], M∣N → p.Prime → p∣M →
    ∀ E : Finset (ZMod N),
    (∀ u : (ZMod M)ˣ, ‖∑ x ∈ E, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) →
    p*M.totient*C ≤ (p-1)*M*((E ×ˢ E).filter fun z => z.1.val%M=z.2.val%M).card)

def H3 : Prop :=
  ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    (∃ C e : ℕ, 1≤e ∧ (e=1 ∨ (e=2 ∧ p=2 ∧ q=3)) ∧ C*M=e*S.card^3 ∧
      (q-1)*M≤q*S.card^2 ∧ (q-1)*S.card^2≤q*M ∧
      2*M.totient≤S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧
      (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      nu S 1=0 ∧
      (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) ∧
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) ∧
      M.totient≤((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card) →
    ∃ (C : ℕ) (E : Finset (ZMod N)), S.card^3 ≤ C*M ∧ (q-1)*M ≤ q*S.card^2 ∧
      (q-1)*S.card^2 ≤ q*M ∧ 2*M.totient ≤ S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧ E⊆S ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ E, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      ((∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y) ∨
        (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ E, chi N y x‖^2=(C:ℝ))) ∧
      (5≤q → E.card^2+M.totient ≤ S.card^2 ∧ (p=2 → M.totient ≤ 2*E.card*(S.card-E.card))) ∧
      (q=3 → 2*M.totient ≤ (S.card-E.card)^2 ∨
        ∃ D c : ℕ, M=24*D ∧ 0<D ∧ (∀ x∈E, x.val%D=c) ∧ (∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y))

theorem main : H1 → H2 → H3 → Target := by
  intro cancel energy locate N M R p q r a b k _ _ hp hq hr pq pr qr ha hb hk er em en
    S T hd ps pt card nd inv dv wit
  obtain ⟨C,E,size,lo,hi,low,choices,sub,proj,split,large,small⟩ :=
    locate N M R p q r a b k hp hq hr pq pr qr ha hb hk er em en S T hd ps pt card nd inv dv wit
  have pm : p∣M := by rw [em]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have mn : M∣N := by rw [en]; exact dvd_mul_right _ _
  have enough (A : Finset (ZMod N)) (incl : A⊆E)
      (inj : ∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y)
      (norm : ∀ u : (ZMod M)ˣ, ‖∑ x ∈ A, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) :
      p*M.totient*C ≤ (p-1)*M*A.card := by
    refine le_trans (energy.2 N M p C mn hp pm A norm) (Nat.mul_le_mul_left _ ?_)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    · rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw e
      have diag : ∀ t ∈ ((A ×ˢ A).filter fun z => z.1.val%M=z.2.val%M), t.1=t.2 := by
        intro t ht
        obtain ⟨u,h⟩ := Finset.mem_filter.mp ht
        obtain ⟨l,r'⟩ := Finset.mem_product.mp u
        exact inj _ (incl l) _ (incl r') h
      exact Prod.ext e ((diag _ hxy).symm.trans (e.trans (diag _ hzw)))
  by_cases thin : q=3 ∧ ¬2*M.totient ≤ (S.card-E.card)^2
  · obtain ⟨D,c,m,d,coset,inj⟩ := (small thin.1).resolve_left thin.2
    obtain ⟨A,inc,ac,same⟩ := cancel N M D c m d E coset inj
    refine ⟨C,A.card,size,lo,hi,low,choices,Finset.card_le_card (inc.trans sub),
      enough A inc inj ?_,fun h => False.elim (by omega),fun _ => Or.inr ac⟩
    intro u
    rw [same u,proj]
  · refine ⟨C,E.card,size,lo,hi,low,choices,Finset.card_le_card sub,?_,large,
      fun h => Or.inl (Classical.byContradiction fun neg => thin ⟨h,neg⟩)⟩
    rcases split with inj|ambient
    · exact enough E (Finset.Subset.refl E) inj proj
    · exact energy.1 N M p C mn hp pm E ambient

end UnsplitEnergy



namespace LinearLift

private lemma firstOrder {r a x : ℕ} (ha : 2≤a) (d : r^(a-1) ∣ x)
    (j : ℕ) : (1+x)^j ≡ 1+x*j [MOD r^a] := by
  have v : r^a ∣ x*x := by
    refine dvd_trans ?_ (Nat.mul_dvd_mul d d)
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have E : (x:ZMod (r^a))*(x:ZMod (r^a))=0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr v
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (j:ZMod (r^a)) * E

private lemma reach {r a v M : ℕ} (hr : r.Prime) (ha : 2≤a)
    (eq : padicValNat r (v-1)=a-1) (gt : 1<v) :
    ∃ j : ℕ, v^j ≡ 1+r^(a-1)*M [MOD r^a] := by
  have : Fact r.Prime := ⟨hr⟩
  have d : r^(a-1) ∣ v-1 := eq ▸ pow_padicValNat_dvd (p:=r) (n:=v-1)
  obtain ⟨u,hu⟩ := d
  have nd : ¬r∣u := by
    intro w
    have ne := pow_succ_padicValNat_not_dvd (p:=r) (show v-1≠0 by omega)
    rw [eq,pow_succ,hu] at ne
    exact ne (Nat.mul_dvd_mul_left _ w)
  have : NeZero r := ⟨hr.ne_zero⟩
  have unit := (ZMod.isUnit_iff_coprime u r).mpr (hr.coprime_iff_not_dvd.mpr nd).symm
  let j := ((u:ZMod r)⁻¹*M).val
  have h : u*j ≡ M [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold j
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← mul_assoc,ZMod.mul_inv_of_unit _ unit,one_mul]
  refine ⟨j,?_⟩
  have step := firstOrder (x:=v-1) (r:=r) ha ⟨u,hu⟩ j
  rw [show 1+(v-1)=v by omega,hu,mul_assoc] at step
  apply step.trans
  have lift := (h.mul_left' (r^(a-1))).add_left 1
  rwa [← pow_succ,show a-1+1=a by omega] at lift

private lemma lift : ∀ (N r s a b : ℕ), r.Prime → s.Prime → r≠s → 2<r → 2≤a →
    N=r^a*s^b → (∀ j : ℕ, (1+N/r)%(r^a) ≠ s^j%(r^a)) →
    (∀ k : ℕ, r ∣ s^k-1 → r^a ∣ s^k-1) ∧ r^a ∣ s^(r-1)-1 := by
  intro N r s a b hr hs ne gt ha eq res
  have : Fact r.Prime := ⟨hr⟩
  have cop := (Nat.coprime_primes hr hs).mpr ne
  have go (k : ℕ) (d : r ∣ s^k-1) : r^a ∣ s^k-1 := by
    by_cases hk : k=0
    · simp [hk]
    have big : 1<s^k := one_lt_pow₀ hs.one_lt hk
    by_contra fail
    have low : 1 ≤ padicValNat r (s^k-1) :=
      (padicValNat_dvd_iff_le (by omega : s^k-1≠0)).mp (by rwa [pow_one])
    have high : padicValNat r (s^k-1)<a := by
      by_contra! h
      exact fail ((padicValNat_dvd_iff_le (by omega : s^k-1≠0)).mpr h)
    let e := a-1-padicValNat r (s^k-1)
    have h := padicValNat.pow_sub_pow (hr.odd_of_ne_two (by omega)) big d
      (hr.coprime_iff_not_dvd.mp (cop.pow_right k)) (pow_ne_zero e hr.ne_zero)
    rw [one_pow,padicValNat.prime_pow,show padicValNat r (s^k-1)+e=a-1 by unfold e; omega] at h
    obtain ⟨j,hj⟩ := reach (M:=s^b) hr ha h (one_lt_pow₀ big (pow_ne_zero e hr.ne_zero))
    have div : N/r = r^(a-1)*s^b := by
      apply Nat.div_eq_of_eq_mul_right hr.pos
      rw [eq,← mul_assoc,← pow_succ',show a-1+1=a by omega]
    apply res (k*r^e*j)
    rw [div,pow_mul,pow_mul]
    exact hj.symm
  refine ⟨go,go _ ?_⟩
  have e := Nat.ModEq.pow_totient cop.symm
  rw [Nat.totient_prime hr] at e
  exact (Nat.modEq_iff_dvd' (show 1 ≤ s^(r-1) by exact pow_pos hs.pos _)).mp e.symm


private lemma second {a b q : ℕ} (hq : q.Prime) (big : 5 ≤ q) (ha : 4 ≤ a)
    (tiny : q+1 < 2^(a-1)) :
    ∃ j : ℕ, (1+2^(a-1)*q^b)%(2^a)=q^j%(2^a) := by
  have nd : ¬2∣q := fun h => (show (2:ℕ)≠q by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h)
  have lim (x : ℕ) (hx : 0 < x) (le : x ≤ q+1) : padicValNat 2 x < a-1 := by
    by_contra! h
    exact (le.trans_lt tiny).not_ge (Nat.le_of_dvd hx
      ((padicValNat_dvd_iff_le hx.ne').mpr h))
  have small (x : ℕ) (hx : 0 < x) (d : ¬4∣x) : padicValNat 2 x ≤ 1 := by
    by_contra! h
    exact d ((padicValNat_dvd_iff_le hx.ne').mpr (show 2≤padicValNat 2 x by omega))
  let v := padicValNat 2 (q+1)+padicValNat 2 (q-1)
  have vl : v<a := by
    have l := lim (q-1) (by omega) (by omega)
    have r := lim (q+1) (by omega) (by omega)
    unfold v
    by_cases div : 4 ∣ q+1
    · have h := small (q-1) (by omega) (by omega)
      omega
    · have h := small (q+1) (by omega) div
      omega
  have ev : Even (2^(a-v)) := even_two.pow_of_ne_zero (by omega)
  have e := padicValNat.pow_two_sub_one hq.one_lt nd (by positivity) ev
  rw [padicValNat.prime_pow] at e
  have hv : padicValNat 2 (q^(2^(a-v))-1)=a-1 := by unfold v at *; omega
  obtain ⟨j,hj⟩ := reach (M:=q^b) Nat.prime_two (by omega : 2≤a) hv
    (one_lt_pow₀ hq.one_lt (by positivity))
  exact ⟨2^(a-v)*j,by rw [pow_mul];exact hj.symm⟩

theorem single {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 4≤a) (_hb : 4≤b)
    (casesP : (p=2 ∧ 5≤q ∧ q+1 < 2^(a-1)) ∨ (p=3 ∧ (q=5 ∨ q=7))) :
    ∀ x : ℕ, x.Prime → x∣p^a*q^b →
      ∃ k i j : ℕ, p^a*q^b=k*x^i ∧ (1+p^(a-1)*q^b)%k=x^j%k := by
  intro x hx dvd
  rcases hx.dvd_mul.mp dvd with dp|dq
  · have eq := (Nat.prime_dvd_prime_iff_eq hx hp).mp (hx.dvd_of_dvd_pow dp)
    subst x
    refine ⟨q^b,a,0,mul_comm _ _,?_⟩
    rw [pow_zero]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (q^b) (p^(a-1)))).add_left 1
  · have eq := (Nat.prime_dvd_prime_iff_eq hx hq).mp (hx.dvd_of_dvd_pow dq)
    subst x
    refine ⟨p^a,b,?_⟩
    suffices h : ∃ j : ℕ, (1+p^(a-1)*q^b)%(p^a) = q^j%(p^a) by
      exact ⟨h.choose,rfl,h.choose_spec⟩
    rcases casesP with ⟨rfl,big,tiny⟩|⟨rfl,alt⟩
    · exact second hq big ha tiny
    by_contra! fail
    have div : 3^a*q^b/3=3^(a-1)*q^b := by
      apply Nat.div_eq_of_eq_mul_right (by decide)
      rw [← mul_assoc,← pow_succ',show a-1+1=a by omega]
    have h := (lift _ 3 q a b hp hq (by omega) (by decide) (by omega) rfl
      (fun j => by rw [div];exact fail j)).2
    have he := (pow_dvd_pow 3 (show 2≤a by omega)).trans h
    rcases alt with rfl|rfl <;> norm_num at he

end LinearLift



/-!
Localization of character sums on a cyclic projection.
Joint work of Codex d6d80914 and 4e1cd5b1. Adapts the RatioMultiplier lemmas.
-/

namespace LinearLocal

private def geom (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+(1+L)*geom L n

private lemma eqgeom (L n : ℕ) : (1+L)^n=1+L*geom L n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [pow_succ,ih,geom];ring

private lemma gpos (L n : ℕ) (nz : n≠0) : 0<geom L n := by
  cases n
  · contradiction
  · rw [geom];omega

private lemma valuation {L p n : ℕ} (lp : 0<L) (hp : p.Prime) (d : p∣L)
    (four : p=2 → 4∣L) (nz : n≠0) : padicValNat p (geom L n)=padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  have big : 1<1+L := by omega
  have nd : ¬p∣1+L := fun e => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left d).mp e))
  have top : padicValNat p ((1+L)^n-1)=padicValNat p L+padicValNat p (geom L n) := by
    rw [eqgeom,Nat.add_sub_cancel_left,padicValNat.mul lp.ne' (gpos L n nz).ne']
  by_cases two : p=2
  · subst p
    have e4 := four rfl
    by_cases ev : Even n
    · have h := padicValNat.pow_two_sub_one big nd nz ev
      obtain ⟨x,hx⟩ := e4
      have pv : padicValNat 2 (1+L+1)=1 := by
        rw [show 1+L+1=2*(1+2*x) by omega,padicValNat.mul (by decide) (by omega),
          padicValNat.self,padicValNat.eq_zero_of_not_dvd (by omega : ¬2∣1+2*x)]
        decide
      rw [top,pv,Nat.add_sub_cancel_left] at h
      omega
    · have par (k : ℕ) : geom L k ≡ k [MOD 2] := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have e : 1+L ≡ 1 [MOD 2] := by
            apply (Nat.modEq_iff_dvd' (by omega : 1≤1+L)).mpr _ |>.symm
            rwa [Nat.add_sub_cancel_left]
          rw [geom,add_comm k 1]
          simpa using (e.mul ih).add_left 1
      have n2 : ¬2∣n := by rwa [← even_iff_two_dvd]
      have g2 : ¬2∣geom L n := fun h => n2 (Nat.modEq_zero_iff_dvd.mp
        ((par n).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
      rw [padicValNat.eq_zero_of_not_dvd n2,padicValNat.eq_zero_of_not_dvd g2]
  · have h := padicValNat.pow_sub_pow (hp.odd_of_ne_two two) big
      (by rwa [Nat.add_sub_cancel_left] : p∣1+L-1) nd nz
    rw [one_pow,top,Nat.add_sub_cancel_left] at h
    omega

private lemma sound {L D : ℕ} (lp : 0<L) (dp : 0<D)
    (rad : ∀ p : ℕ, p.Prime → p∣L*D → p∣L)
    (four : 2∣L*D → 4∣L) (n : ℕ) :
    D∣geom L n ↔ D∣n := by
  by_cases z : n=0
  · simp [z,geom]
  rw [← Nat.factorization_le_iff_dvd dp.ne' (gpos L n z).ne',
      ← Nat.factorization_le_iff_dvd dp.ne' z]
  have equal (p : ℕ) : D.factorization p ≤ (geom L n).factorization p ↔
      D.factorization p ≤ n.factorization p := by
    by_cases h : p.Prime
    · by_cases d : p∣D
      · have d' := dvd_mul_of_dvd_right d L
        rw [Nat.factorization_def _ h,Nat.factorization_def _ h,Nat.factorization_def _ h,
          valuation lp h (rad p h d') (fun e => four (e ▸ d')) z]
      · simp [Nat.factorization_eq_zero_of_not_dvd d]
    · simp [Nat.factorization_eq_zero_of_not_prime _ h]
  exact ⟨fun h p => (equal p).mp (h p),fun h p => (equal p).mpr (h p)⟩

private lemma unitFactor {L D : ℕ} (lp : 0<L) (dp : 0<D)
    (rad : ∀ p : ℕ, p.Prime → p∣L*D → p∣L)
    (four : 2∣L*D → 4∣L) :
    ∃ b : ℕ, geom L D=D*b ∧ (L*D).Coprime b := by
  obtain ⟨b,hb⟩ := (sound lp dp rad four D).mpr dvd_rfl
  refine ⟨b,hb,Nat.coprime_of_dvd ?_⟩
  intro p h d div
  have : Fact p.Prime := ⟨h⟩
  have nz : b≠0 := fun e => (gpos L D dp.ne').ne' (by rw [hb,e,mul_zero])
  have t := valuation lp h (rad p h d) (fun e => four (e ▸ d)) dp.ne'
  rw [hb,padicValNat.mul dp.ne' nz] at t
  have w := (padicValNat_dvd_iff_le nz).mp (show p^1 ∣ b by rwa [pow_one])
  omega

private lemma reach {L D : ℕ} (lp : 0<L) (dp : 0<D)
    (rad : ∀ p : ℕ, p.Prime → p∣L*D → p∣L)
    (four : 2∣L*D → 4∣L) (j : ℕ) : ∃ n : ℕ, geom L n ≡ j [MOD D] := by
  have : NeZero D := ⟨dp.ne'⟩
  let f (i : ZMod D) := (geom L i.val : ZMod D)
  have cp : (L*D).Coprime (1+L) := by
    apply Nat.coprime_of_dvd
    intro p hp h n
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left (rad p hp h)).mp n))
  have step {a b : ℕ} (e : geom L a ≡ geom L b [MOD D]) (lt : a≤b) : D∣b-a := by
    have same := (Nat.ModEq.mul_left' L e).add_left 1
    rw [← eqgeom,← eqgeom] at same
    have link : (1+L)^(b-a) ≡ 1 [MOD L*D] := by
      apply Nat.ModEq.cancel_left_of_coprime (cp.pow_right a)
      rw [← pow_add,Nat.add_sub_of_le lt,mul_one]
      exact same.symm
    rw [eqgeom] at link
    exact (sound lp dp rad four _).mp (Nat.dvd_of_mul_dvd_mul_left lp (by
      have u := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp link.symm
      rwa [Nat.add_sub_cancel_left] at u))
  have inj : Function.Injective f := by
    intro a b eq
    have e := (ZMod.natCast_eq_natCast_iff (geom L a.val) (geom L b.val) D).mp eq
    apply ZMod.val_injective D
    rcases le_total a.val b.val with h|h
    · have v := Nat.eq_zero_of_dvd_of_lt (step e h) (by have := b.val_lt;omega)
      omega
    · have v := Nat.eq_zero_of_dvd_of_lt (step e.symm h) (by have := a.val_lt;omega)
      omega
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj (j:ZMod D)
  exact ⟨i.val,(ZMod.natCast_eq_natCast_iff _ _ D).mp hi⟩

theorem power25 (M a b : ℕ) (ha : 4≤a) (hb : 4≤b) (eq : M=2^a*3^b) :
    ∀ p : ℕ, p.Prime → p∣M → ∃ k i j : ℕ, M=k*p^i ∧ 25%k=p^j%k := by
  intro p h d
  rw [eq,h.dvd_mul] at d
  rcases d with d|d
  · have t := (Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 2)).mp (h.dvd_of_dvd_pow d)
    subst p
    have e : 3^b=3*3^(b-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤b)]
    obtain ⟨n,hn⟩ := reach (by decide : 0<3) (by positivity : 0<3^(b-1)) (by
      intro q hq dq
      rw [← e] at dq
      exact hq.dvd_of_dvd_pow dq) (by
      intro h
      rw [← e] at h
      exact absurd (Nat.prime_two.dvd_of_dvd_pow h) (by decide)) 8
    refine ⟨3^b,a,2*n,by rw [eq,mul_comm],?_⟩
    rw [pow_mul,show 2^2=1+3 by decide,eqgeom,e]
    exact ((hn.mul_left' 3).add_left 1).symm
  · have t := (Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 3)).mp (h.dvd_of_dvd_pow d)
    subst p
    have e : 2^a=8*2^(a-3) := by rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega : 3≤a)]
    obtain ⟨n,hn⟩ := reach (by decide : 0<8) (by positivity : 0<2^(a-3)) (by
      intro q hq dq
      rw [← e] at dq
      exact (hq.dvd_of_dvd_pow dq).trans (by decide : 2∣8)) (fun _ => by decide) 3
    refine ⟨2^a,b,2*n,eq,?_⟩
    rw [pow_mul,show 3^2=1+8 by decide,eqgeom,e]
    exact ((hn.mul_left' 8).add_left 1).symm

variable {R : Type} [CommRing R] [IsDomain R]
variable {N : ℕ} [NeZero N] {z : R}

omit [IsDomain R] in
private lemma steps (σ : R →+* R) {L : ℕ} {A t : R} (e : σ A=A*t)
    (et : σ t=t^(1+L)) (n : ℕ) : (⇑σ)^[n] A=A*t^(geom L n) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,map_mul,e,map_pow,et,← pow_mul,
      geom,pow_add,pow_one,mul_assoc]

omit [IsDomain R] in
private lemma stepPow (σ : R →+* R) (n k : ℕ) (A : R) :
    (⇑σ)^[n] (A^k)=((⇑σ)^[n] A)^k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_pow,Function.iterate_succ_apply']

private lemma phase {L D : ℕ} (lp : 0<L) (dp : 0<D) (en : N=L*D)
    (rad : ∀ p : ℕ, p.Prime → p∣N → p∣L) (four : 2∣N → 4∣L)
    (hz : IsPrimitiveRoot z N) (σ : R →+* R) (act : σ z=z^(1+L))
    {A t : R} (nz : A≠0) (e : σ A=A*t) (rt : t^(2*N)=1)
    (back : (⇑σ)^[D] A=A) : ∃ k : ℕ, t=(z^L)^k := by
  obtain ⟨b,hb,co⟩ := unitFactor lp dp (by rwa [← en]) (by rwa [← en])
  rw [← en] at co
  have move {v : R} (r : v^N=1) : σ v=v^(1+L) := by
    obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one r
    rw [← hk,map_pow,act,← pow_mul,mul_comm,pow_mul]
  have drop (n : ℕ) (tn : (t^n)^N=1) : (t^n)^D=1 := by
    have it := steps σ (A:=A^n) (by rw [map_pow,e,mul_pow]) (move tn) D
    rw [stepPow,back,hb,pow_mul] at it
    have small : ((t^n)^D)^b=1 := mul_left_cancel₀ (pow_ne_zero n nz) (it.symm.trans (mul_one _).symm)
    have large : ((t^n)^D)^N=1 := by rw [← pow_mul,mul_comm,pow_mul,tn,one_pow]
    have div := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr large) (orderOf_dvd_iff_pow_eq_one.mpr small)
    rw [co.gcd_eq_one] at div
    simpa using orderOf_dvd_iff_pow_eq_one.mp div
  have nn : t^N=1 := by
    by_cases ev : 2∣L
    · have h := drop 2 (by rw [← pow_mul,rt])
      rw [← pow_mul] at h
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr h).trans (by rw [en];exact Nat.mul_dvd_mul ev dvd_rfl))
    · have od : Odd D := Nat.not_even_iff_odd.mp (by
        intro h
        have d := rad 2 Nat.prime_two (by rw [en]; exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _)
        contradiction)
      have ee : (t^N)^2=1 := by rw [← pow_mul,mul_comm,rt]
      rcases sq_eq_one_iff.mp ee with h|h
      · exact h
      have fix : σ (t^N)=(t^N)^(1+0) := by rw [h,map_neg,map_one,pow_one]
      have it := steps σ (A:=A^N) (by rw [map_pow,e,mul_pow]) fix D
      have gg (n : ℕ) : geom 0 n=n := by
        induction n with
        | zero => rfl
        | succ n ih => rw [geom,ih];omega
      rw [stepPow,back,gg] at it
      have t1 : (t^N)^D=1 := mul_left_cancel₀ (pow_ne_zero N nz) (it.symm.trans (mul_one _).symm)
      rw [h,od.neg_one_pow] at t1
      exact h.trans t1
  have td : t^D=1 := by simpa using drop 1 (by rwa [pow_one])
  have : NeZero D := ⟨dp.ne'⟩
  have h := hz.pow (NeZero.pos N) en
  obtain ⟨k,_,hk⟩ := h.eq_pow_of_pow_eq_one td
  exact ⟨k,hk.symm⟩


open Polynomial NumberField IsCyclotomicExtension
open scoped NumberField
omit [IsDomain R] in
private lemma transport {K : Type} [Field K] [CharZero K] (ι : R →+* K)
    (inj : Function.Injective ι) (hz : IsPrimitiveRoot z N)
    (gen : Algebra.adjoin ℤ {z}=⊤) {w : R} (hw : IsPrimitiveRoot w N) :
    ∃ σ : R →+* R, σ z=w := by
  let f := (aeval z : ℤ[X] →ₐ[ℤ] R).toRingHom
  let g := (aeval w : ℤ[X] →ₐ[ℤ] R).toRingHom
  have sur : Function.Surjective f := by
    rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at gen
    exact gen
  have le : RingHom.ker f ≤ RingHom.ker g := by
    intro P h
    change aeval z P = 0 at h
    change aeval w P = 0
    have pos := NeZero.pos N
    have e (x : R) : ι (aeval x P)=aeval (ι x) P := by
      clear h
      induction P using Polynomial.induction_on' with
      | add A B hA hB => rw [map_add,map_add,map_add,hA,hB]
      | monomial n r => simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,
          eq_intCast,map_intCast]
    apply inj
    rw [e,map_zero]
    have h' : aeval (ι z) P=0 := by rw [← e,h,map_zero]
    have rz := hz.map_of_injective inj
    have rw' := hw.map_of_injective inj
    apply aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd (rz.isIntegral pos) h')
    rw [← cyclotomic_eq_minpoly rz pos,cyclotomic_eq_minpoly rw' pos]
    exact minpoly.aeval _ _
  let G : {g : ℤ[X] →+* R // RingHom.ker f ≤ RingHom.ker g} := ⟨g,le⟩
  refine ⟨RingHom.liftOfSurjective f sur G,?_⟩
  have h := DFunLike.congr_fun (RingHom.liftOfSurjective_comp f sur G) X
  change RingHom.liftOfSurjective f sur G (aeval z (X : ℤ[X]))=aeval w X at h
  rwa [aeval_X,aeval_X] at h

omit [IsDomain R] in
private lemma preserves (σ : R →+* R) (gen : Algebra.adjoin ℤ {z}=⊤)
    (P : Ideal R) [P.IsPrime] {p : ℕ} (hp : p.Prime) (m : (p:R) ∈ P)
    (e : ℕ) (hz : Ideal.Quotient.mk P (σ z) = (Ideal.Quotient.mk P z)^(p^e)) :
    Ideal.map σ P ≤ P := by
  let f := Ideal.Quotient.mk P
  have c : (p : R ⧸ P) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr m
  have : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr c
  have : Fact p.Prime := ⟨hp⟩
  let g := iterateFrobenius (R ⧸ P) p e
  have h (x : R) : f (σ x) = g (f x) := by
    have mx : x ∈ Algebra.adjoin ℤ {z} := by rw [gen]; trivial
    induction mx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x=z := Set.mem_singleton_iff.mp hx
      exact hz
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,map_mul,map_mul,map_mul,ha,hb]
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change σ x ∈ P
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [h,show f x=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

omit [IsDomain R] in
private lemma divide [IsDedekindDomain R] (σ : R →+* R) (A : R)
    (h : ∀ P : Ideal R, P.IsPrime → A ∈ P → Ideal.map σ P ≤ P) :
    A ∣ σ A := by
  have go (I : Ideal R) : A ∈ I → Ideal.map σ I ≤ I := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ I hi => rw [Ideal.isUnit_iff.mp hi]; simp
    | h₃ I P _ hp ih =>
      intro e
      rw [Ideal.map_mul]
      have hP : P*I ≤ P := Ideal.mul_le_left
      have hI : P*I ≤ I := Ideal.mul_le_right
      exact Ideal.mul_mono (h P (Ideal.isPrime_of_prime hp) (hP e)) (ih (hI e))
  have hA := go (Ideal.span {A}) (Ideal.subset_span (Set.mem_singleton A))
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton] at hA
  exact hA

omit [IsDomain R] in
private lemma in_prime {P : Ideal R} [P.IsPrime] {p : ℕ} (hp : p.Prime)
    (m : (p:R) ∈ P) (k n : ℕ) (hz : z^(k*p^n)=1) :
    (Ideal.Quotient.mk P z)^k=1 := by
  let f := Ideal.Quotient.mk P
  have c : (p : R ⧸ P) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr m
  have : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr c
  have : Fact p.Prime := ⟨hp⟩
  apply sub_eq_zero.mp
  by_contra neq
  apply pow_ne_zero (p^n) neq
  rw [sub_pow_char_pow,← pow_mul,← map_pow,hz,map_one,one_pow,sub_self]

omit [IsDomain R] in
private lemma modpow {x : R} {n a b : ℕ} (h : x^n=1) (eq : a%n=b%n) :
    x^a=x^b := by
  have f (m : ℕ) : x^(m%n)=x^m := by
    calc
      _ = x^(m%n) * (x^n)^(m/n) := by rw [h,one_pow,mul_one]
      _ = x^m := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [← f a,← f b,eq]

omit [IsDomain R] in
private lemma below (P : Ideal R) (pp : P.IsPrime) (n : ℕ) (nz : n≠0) (m : (n:R)∈P) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p:R)∈P := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ne : n≠1 := by
      intro e
      rw [e,Nat.cast_one] at m
      exact pp.ne_top (P.eq_top_iff_one.mpr m)
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd ne
    rw [hk,Nat.cast_mul] at m
    rcases pp.mem_or_mem m with a|a
    · exact ⟨p,hp,⟨k,hk⟩,a⟩
    · have nk : k≠0 := by intro e; rw [e,mul_zero] at hk; contradiction
      have lt : k<n := by rw [hk]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
      obtain ⟨q,hq,d,b⟩ := ih k lt nk a
      exact ⟨q,hq,dvd_trans d ⟨p,hk.trans (mul_comm _ _)⟩,b⟩

omit [IsDomain R] in
omit [NeZero N] in
private lemma stable [IsDedekindDomain R] {L C : ℕ} (cp : 0<C)
    (ex : ∀ p : ℕ, p.Prime → p∣C →
      ∃ k a j : ℕ, N=k*p^a ∧ (1+L)%k=p^j%k)
    (hz : IsPrimitiveRoot z N) (gen : Algebra.adjoin ℤ {z}=⊤)
    (σ : R →+* R) (act : σ z=z^(1+L))
    (A : R) (av : A ∣ (C:R)) : A ∣ σ A := by
  apply divide
  intro P pp m
  have n : (C:R) ∈ P := by obtain ⟨k,e⟩ := av; rw [e]; exact P.mul_mem_right k m
  obtain ⟨p,hp,dv,x⟩ := below P pp C cp.ne' n
  obtain ⟨k,a,j,eq,hj⟩ := ex p hp dv
  have v := in_prime (z:=z) hp x k a (by rw [← eq,hz.pow_eq_one])
  apply preserves σ gen P hp x j
  rw [act,map_pow]
  exact modpow v hj

variable {B : ℕ}

private noncomputable def mask (S : Finset (ZMod B)) (w : R) :=
  ∑ x ∈ S, w^x.val

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma root : IsPrimitiveRoot (chi N 1 1) N := by
  rw [chi_eq_exp_of_intCast _ _ (1:ℤ) (by simp)]
  simpa using Complex.isPrimitiveRoot_exp N (NeZero.ne N)

private lemma power (y : ZMod N) (n : ℕ) :
    chi N y 1 ^ n = chi N ((n:ZMod N)*y) 1 := by
  rw [← chi_nsmul_left,nsmul_eq_mul]

private lemma sum_eq (S : Finset (ZMod B)) (y : ZMod N) :
    mask S (chi N y 1)=∑ s ∈ S, chi N y (s.val:ZMod N) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← chi_nsmul_right,nsmul_eq_mul,mul_one]

private lemma energy {S : Finset (ZMod B)} {C : ℕ}
    (un : ∀ u : (ZMod N)ˣ, ‖∑ x ∈ S, chi N ↑u (x.val:ZMod N)‖^2=(C:ℝ))
    {v : ℂ} (hv : IsPrimitiveRoot v N) : ‖mask S v‖^2=(C:ℝ) := by
  have r := root (N:=N)
  obtain ⟨i,_,hi⟩ := r.eq_pow_of_pow_eq_one hv.pow_eq_one
  have cop := (r.pow_iff_coprime (NeZero.pos N) i).mp (hi.symm ▸ hv)
  rw [power,mul_one] at hi
  rw [← hi,sum_eq]
  exact un (ZMod.unitOfCoprime i cop)

omit [IsDomain R] in
private lemma mapped {R' : Type} [CommRing R'] (φ : R →+* R')
    (S : Finset (ZMod B)) (v : R) : φ (mask S v)=mask S (φ v) := by
  simp only [mask,map_sum,map_pow]

private lemma back {v : ℂ} (hv : IsPrimitiveRoot v N) (S : Finset (ZMod B)) :
    mask S (v^(N-1))=star (mask S v) := by
  have e : v^(N-1) = star v := by
    have h : v^(N-1)*v=1 := by rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos N),hv.pow_eq_one]
    apply mul_right_cancel₀ (hv.isUnit (NeZero.ne N)).ne_zero
    rw [h,mul_comm (star v),Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hv.norm'_eq_one (NeZero.ne N),one_pow,Complex.ofReal_one]
  simp only [mask,star_sum,star_pow,e]

omit [IsDomain R] in
private lemma divides {C : ℕ} {S : Finset (ZMod B)}
    (un : ∀ u : (ZMod N)ˣ, ‖∑ x ∈ S, chi N ↑u (x.val:ZMod N)‖^2=(C:ℝ))
    (hz : IsPrimitiveRoot z N)
    (ι : R →+* ℂ) (inj : Function.Injective ι) :
    mask S z ∣ (C:R) := by
  refine ⟨mask S (z^(N-1)), ?_⟩
  apply inj
  rw [map_mul,mapped,mapped,map_pow,back (hz.map_of_injective inj),map_natCast,
      Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      energy un (hz.map_of_injective inj),Complex.ofReal_natCast]

private lemma torsion {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] {v t : 𝓞 K} {m C : ℕ}
    (hv : IsPrimitiveRoot v N) (hm : m.Coprime N)
    {S : Finset (ZMod B)} (cp : 0<C)
    (un : ∀ u : (ZMod N)ˣ, ‖∑ x ∈ S, chi N ↑u (x.val:ZMod N)‖^2=(C:ℝ))
    (e : mask S (v^m)=mask S v*t) : t^(2*N)=1 := by
  let f := algebraMap (𝓞 K) K
  have E (φ : K →+* ℂ) : ‖φ (f t)‖=1 := by
    let ψ := φ.comp f
    have inj : Function.Injective ψ := φ.injective.comp RingOfIntegers.coe_injective
    have h := energy un (hv.map_of_injective inj)
    have h' := energy un ((hv.pow_of_coprime _ hm).map_of_injective inj)
    rw [← mapped,e,map_mul,norm_mul,mul_pow, mapped,h] at h'
    change ‖ψ t‖=1
    have sp : 0 < (C:ℝ) := by exact_mod_cast cp
    have u := mul_left_cancel₀ sp.ne' (h'.trans (mul_one _).symm)
    nlinarith [norm_nonneg (ψ t)]
  have w := Embeddings.pow_eq_one_of_norm_eq_one K ℂ t.isIntegral_coe E
  obtain ⟨n,hn,hn'⟩ := w
  have fin : IsOfFinOrder (f t) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hn'⟩
  have h := (IsPrimitiveRoot.orderOf (f t)).dvd_of_isCyclotomicExtension N
    fin.orderOf_pos.ne'
  apply RingOfIntegers.coe_injective
  rw [map_pow,map_one]
  exact orderOf_dvd_iff_pow_eq_one.mp h


private lemma phases {L D : ℕ} (lp : 0<L) (dp : 0<D) (en : N=L*D)
    (rad : ∀ p : ℕ, p.Prime → p∣N → p∣L) (four : 2∣N → 4∣L)
    (hz : IsPrimitiveRoot z N) (σ : R →+* R) (act : σ z=z^(1+L))
    {S : Finset (ZMod B)} {t : R} (nz : mask S z≠0)
    (e : σ (mask S z)=mask S z*t) (rt : t^(2*N)=1) :
    ∃ k : ℕ, ∀ j : ℕ, mask S (z^(1+L*j))=mask S z*(z^(L*j))^k := by
  have it (n : ℕ) : (⇑σ)^[n] (mask S z)=mask S (z^((1+L)^n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,mapped,map_pow,act,← pow_mul,pow_succ' (1+L) n]
  have back : (⇑σ)^[D] (mask S z)=mask S z := by
    obtain ⟨b,hb,_⟩ := unitFactor lp dp (by rwa [← en]) (by rwa [← en])
    rw [it,eqgeom,hb,← mul_assoc,← en,pow_add,pow_one,pow_mul,hz.pow_eq_one,one_pow,mul_one]
  obtain ⟨k,hk⟩ := phase lp dp en rad four hz σ act nz e rt back
  have mv : σ t=t^(1+L) := by
    rw [hk,map_pow,map_pow,act,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    ring_nf
  refine ⟨k,fun j => ?_⟩
  obtain ⟨n,hn⟩ := reach lp dp (by rwa [← en]) (by rwa [← en]) j
  have same : z^(L*geom L n)=z^(L*j) :=
    modpow hz.pow_eq_one (by rw [en];exact hn.mul_left' _)
  have st := steps σ e mv n
  rw [it,eqgeom,pow_add,same,hk,← pow_mul,mul_comm k,pow_mul (z^L),← pow_mul z L,same] at st
  rwa [pow_add]


omit [IsDomain R] in
private lemma recover (hz : IsPrimitiveRoot z N)
    (gen : Algebra.adjoin ℤ {z}=⊤) (ι : R →+* ℂ) (inj : Function.Injective ι)
    {S : Finset (ZMod B)} {h k : ℕ} (e : mask S (z^(1+h))=mask S z*(z^h)^k)
    (u : (ZMod N)ˣ) :
    (∑ s ∈ S, chi N (↑u*(1 + (h:ZMod N))) (s.val:ZMod N)) =
      chi N (↑u*(h:ZMod N)) k * ∑ s ∈ S, chi N ↑u (s.val:ZMod N) := by
  have hv : IsPrimitiveRoot (chi N u 1) N := by
    have v := (root (N:=N)).pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
    rwa [power,mul_one,ZMod.natCast_zmod_val] at v
  have r := hz.map_of_injective inj
  obtain ⟨i,_,hi⟩ := r.eq_pow_of_pow_eq_one hv.pow_eq_one
  have cop := (r.pow_iff_coprime (NeZero.pos N) i).mp (hi.symm ▸ hv)
  obtain ⟨σ,hs⟩ := transport ι inj hz gen (hz.pow_of_coprime i cop)
  let ψ := ι.comp σ
  have ev : ψ z=chi N u 1 := by
    change ι (σ z)=_
    rw [hs,map_pow,hi]
  have z' := congrArg ψ e
  rw [map_mul,mapped,mapped,map_pow,map_pow,map_pow,ev,power,power,
    Nat.cast_add,Nat.cast_one,mul_comm (1+(h:ZMod N)),mul_comm (h:ZMod N),
    sum_eq,sum_eq,mul_comm (∑ s ∈ S, chi N (↑u) (s.val:ZMod N)),← chi_nsmul_right,nsmul_eq_mul,mul_one] at z'
  exact z'

private lemma inField (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {N} ℚ K] {L D C : ℕ}
    (cp : 0<C) (lp : 0<L) (dp : 0<D) (en : N=L*D)
    (rad : ∀ p : ℕ, p.Prime → p∣N → p∣L) (four : 2∣N → 4∣L)
    (ex : ∀ p : ℕ, p.Prime → p∣C → ∃ k a j : ℕ, N=k*p^a ∧ (1+L)%k=p^j%k)
    (S : Finset (ZMod B)) (un : ∀ u : (ZMod N)ˣ, ‖∑ x ∈ S, chi N ↑u (x.val:ZMod N)‖^2=(C:ℝ)) :
    ∃ k : ℕ, ∀ j : ℕ, ∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u*(1 + ((L*j:ℕ) : ZMod N))) (s.val:ZMod N)) =
      chi N (↑u*((L*j:ℕ) : ZMod N)) k * ∑ s ∈ S, chi N ↑u (s.val:ZMod N) := by
  have : IsCyclotomicExtension {N} ℤ (𝓞 K) := IsCyclotomicExtension.ringOfIntegers
  let z := zeta N ℤ (𝓞 K)
  have hz : IsPrimitiveRoot z N := zeta_spec N ℤ (𝓞 K)
  have gen := adjoin_primitive_root_eq_top (A:=ℤ) hz
  let φ : K →+* ℂ := Classical.choice inferInstance
  let ι := φ.comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective ι := φ.injective.comp RingOfIntegers.coe_injective
  have co : (1+L).Coprime N := by
    apply Nat.coprime_of_dvd
    intro p hp n h
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left (rad p hp h)).mp n))
  obtain ⟨σ,act⟩ := transport ι inj hz gen (hz.pow_of_coprime _ co)
  have av := divides un hz ι inj
  obtain ⟨t,et⟩ := stable cp ex hz gen σ act (mask S z) av
  have mt : mask S (z^(1+L))=mask S z*t := by rw [← act,← mapped,et]
  have rt := torsion hz co cp un mt
  have nz : mask S z ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at av
    exact (Nat.cast_ne_zero.mpr cp.ne') av
  obtain ⟨k,hk⟩ := phases lp dp en rad four hz σ act nz et rt
  exact ⟨k,fun j => recover hz gen ι inj (hk j)⟩

private lemma chi_mul_eq_chi_one {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma chi_eq_one_iff {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = 1 ↔ y * x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact chi_one_ne_one hne (by rw [← chi_mul_eq_chi_one]; exact h)
  · intro h
    rw [chi_mul_eq_chi_one, h, chi_zero_right]

private lemma chi_natCast_mul_left {N : ℕ} [NeZero N] (k : ℕ) (y x : ZMod N) :
    chi N ((k : ZMod N) * y) x = (chi N y x) ^ k := by
  rw [← nsmul_eq_mul, chi_nsmul_left]
private lemma pick {L D i : ℕ} (lp : 0<L) (en : N=L*D)
    (u : (ZMod N)ˣ) (hi : i<D) (t : ℕ) :
    ∑ j ∈ Finset.range D, (chi N (↑u*L) ((t:ZMod N)-i))^j =
      if t%D=i then (D:ℂ) else 0 := by
  let w := chi N (↑u*L) ((t:ZMod N)-i)
  have he : w=1 ↔ t%D=i := by
    rw [chi_eq_one_iff,mul_assoc,u.isUnit.mul_right_eq_zero,mul_sub,sub_eq_zero,
      ← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    change (L*t)%N=(L*i)%N ↔ _
    rw [en,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt hi]
    exact mul_right_inj' lp.ne'
  have pw : w^D=1 := by
    rw [← chi_natCast_mul_left,mul_left_comm,← Nat.cast_mul,mul_comm D,← en,
      ZMod.natCast_self,mul_zero,chi_zero_left]
  change ∑ j ∈ Finset.range D, w^j = _
  split_ifs with h
  · simp [he.mpr h]
  · rw [geom_sum_eq (mt he.mp h),pw,sub_self,zero_div]

theorem solve :
    ∀ (N M L D C : ℕ) [NeZero N] [NeZero M], 0<C → M=L*D → 0<L → 0<D →
    (∀ p : ℕ, p.Prime → p∣M → p∣L) → (2∣M → 4∣L) →
    (∀ p : ℕ, p.Prime → p∣C → ∃ k a j : ℕ, M=k*p^a ∧ (1+L)%k=p^j%k) →
    ∀ S : Finset (ZMod N),
    (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) →
    ∃ c : ℕ, c<D ∧ ∀ u : (ZMod M)ˣ, ∀ i : ℕ, i≠c →
      (∑ x ∈ S with x.val%D=i, chi M ↑u (x.val:ZMod M))=0 := by
  intro N M L D C _ _ cp en lp dp rad four ex S un
  have : NeZero (M:ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne M)⟩
  have : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  obtain ⟨k,hk⟩ := inField (CyclotomicField M ℚ) cp lp dp en rad four ex S un
  refine ⟨k%D,Nat.mod_lt _ dp,?_⟩
  intro u i ne
  by_cases hi : i<D
  · let w := fun a : ℕ => chi M (↑u*L) ((a:ZMod M)-i)
    have step (j : ℕ) :
        ∑ x ∈ S, chi M ↑u (x.val:ZMod M) * (w x.val)^j =
        w k^j * ∑ x ∈ S, chi M ↑u (x.val:ZMod M) := by
      have hh := hk j u
      rw [mul_add,mul_one,Nat.cast_mul,mul_comm (L:ZMod M),mul_left_comm (↑u:ZMod M),
        chi_natCast_mul_left] at hh
      simp only [chi_add_left,chi_natCast_mul_left] at hh
      simp only [w,sub_eq_add_neg,chi_add_right,mul_pow,← mul_assoc,← Finset.sum_mul,hh]
      ring
    have e := Finset.sum_congr (rfl : Finset.range D=Finset.range D) (fun j _ => step j)
    rw [Finset.sum_comm,← Finset.sum_mul] at e
    simp only [← Finset.mul_sum,w,pick lp en u hi,if_neg (Ne.symm ne),zero_mul] at e
    apply mul_right_cancel₀ (show (D:ℂ) ≠ 0 by exact_mod_cast dp.ne')
    rw [zero_mul,Finset.sum_filter,Finset.sum_mul]
    simpa only [mul_ite,ite_mul,mul_zero,zero_mul] using e
  · have a : (S.filter fun x => x.val%D=i)=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x _
      exact ne_of_lt (lt_of_lt_of_le (Nat.mod_lt _ dp) (le_of_not_gt hi))
    rw [a,Finset.sum_empty]

end LinearLocal



/-!
Transfer vanishing on whole residue classes from a projection to the ambient cyclic group.
Proof by Codex d6d80914 using the wave identity from TwoPrimes.
-/

namespace LinearLocal

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma wave {N M : ℕ} [NeZero N] [NeZero M] (d : M ∣ N) (t : ZMod M) (y : ZMod N) :
    chi N ((N / M * t.val : ℕ) : ZMod N) y = chi M t (ZMod.castHom d (ZMod M) y) := by
  let f := ZMod.castHom d (ZMod M)
  have link : (y.val : ZMod M) = f y := by rw [← map_natCast f, ZMod.natCast_zmod_val]
  have z : ((↑(y.val * t.val : ℕ) : ℤ) : ZMod M) = f y * t := by
    rw [Int.cast_natCast, Nat.cast_mul, link, ZMod.natCast_zmod_val]
  let L : ℕ := N / M
  rw [chi_eq_exp_of_intCast _ _ ((↑(y.val * (L * t.val)) : ℤ))
    (by simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, L]),
    chi_eq_exp_of_intCast t _ _ z]
  have pn := NeZero.pos N
  have pm := NeZero.pos M
  have e : (N : ℂ) = ↑(N / M : ℕ) * (M : ℂ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  have div : 0 < N / M := Nat.div_pos (Nat.le_of_dvd pn d) pm
  push_cast
  congr 1
  rw [e]
  unfold L
  have nz : ((N / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr div.ne'
  field_simp

private lemma leftToRight {N : ℕ} [NeZero N] (y x : ZMod N) :
    chi N y x = chi N 1 (y * x) := by
  have h1 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = x * y := by
    simp [Nat.cast_mul]
  have h2 : (((x.val * y.val : ℕ) : ℤ) : ZMod N) = (y * x) * 1 := by
    simp [Nat.cast_mul, mul_comm]
  rw [chi_eq_exp_of_intCast y x _ h1, chi_eq_exp_of_intCast 1 (y * x) _ h2]

private lemma fragment {N M r : ℕ} [NeZero N] [NeZero M] (eq : N=M*r) (co : M.Coprime r)
    (y : ZMod N) (hy : y.val.Coprime M) :
    ∃ u : (ZMod M)ˣ, ∃ Y : ZMod N, ∀ b : ℕ, ∀ x : ZMod N, x.val%r=b →
      chi N y x=chi N Y b*chi M ↑u (x.val:ZMod M) := by
  let d : M∣N := ⟨r,eq⟩
  let f := ZMod.castHom d (ZMod M)
  have link (x : ZMod N) : (x.val : ZMod M)=f x := by
    rw [← map_natCast f,ZMod.natCast_zmod_val]
  let a := ZMod.unitOfCoprime r co.symm
  let v := ZMod.unitOfCoprime y.val hy
  let u := a⁻¹*v
  let t : ZMod M := u
  let z : ZMod N := ((N/M*t.val:ℕ):ZMod N)
  let Y := y-z
  have sy : y=Y+z := (sub_add_cancel ..).symm
  have eqr : N/M=r := by rw [eq,Nat.mul_div_cancel_left _ (NeZero.pos M)]
  have yz : (Y.val : ZMod M)=0 := by
    unfold Y z
    rw [link,map_sub,← link,map_natCast,eqr,Nat.cast_mul,ZMod.natCast_zmod_val]
    change (v:ZMod M)-(a:ZMod M)*↑(a⁻¹*v)=0
    rw [← Units.val_mul,mul_inv_cancel_left,sub_self]
  have rz : Y*(r:ZMod N)=0 := by
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp yz
    calc
      Y*(r:ZMod N) = ((Y.val*r:ℕ):ZMod N) := by simp
      _ = 0 := by
        rw [ZMod.natCast_eq_zero_iff,hk,eq,mul_right_comm]
        exact dvd_mul_right _ _
  refine ⟨u,Y,?_⟩
  intro b x hx
  have hxb : x=(b:ZMod N)+r*((x.val/r:ℕ):ZMod N) := by
    rw [← hx,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  have cp : chi N Y x=chi N Y b := by
    rw [leftToRight,leftToRight Y ↑b]
    congr 1
    rw [hxb,mul_add,← mul_assoc,rz,zero_mul,add_zero]
  rw [sy,chi_add_left,cp,link]
  exact congrArg (chi N Y b * ·) (wave d t x)

theorem transfer :
    ∀ (N M D C r : ℕ) [NeZero N] [NeZero M], N=M*r → M.Coprime r → D∣M →
    ∀ S : Finset (ZMod N),
    (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) →
    (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) →
    ∀ c : ℕ, c<D →
    (∀ u : (ZMod M)ˣ, ∀ i : ℕ, i≠c →
      (∑ x ∈ S with x.val%D=i, chi M ↑u (x.val:ZMod M))=0) →
    ∀ E : Finset (ZMod N), E⊆S →
    (∀ i : ℕ, (∃ x ∈ S, x.val%D=i) →
      (∀ x∈S, x.val%D=i → x∈E) ∨ (i≠c ∧ ∃ b : ℕ, ∀ x∈S, x.val%D=i → x∉E ∧ x.val%r=b)) →
    ∀ y : ZMod N, y.val.Coprime M → (∑ x ∈ E, chi N y x)=(∑ x ∈ S, chi N y x) := by
  intro N M D C r _ _ eq co _ S _ _ c hc drop E sub ax y hy
  obtain ⟨u,Y,parts⟩ := fragment eq co y hy
  have pos : 0<D := by omega
  let f := fun x : ZMod N => x.val%D
  have mem : ∀ x ∈ S \ E, f x ∈ range D :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ pos)
  have ex : ∑ x ∈ S \ E, chi N y x=0 := by
    rw [← sum_fiberwise_of_maps_to mem]
    refine sum_eq_zero fun i _ => ?_
    by_cases empty : ((S \ E).filter fun x => f x=i).Nonempty
    · obtain ⟨z,hz⟩ := empty
      obtain ⟨sz,zi⟩ := mem_filter.mp hz
      obtain ⟨zs,ze⟩ := mem_sdiff.mp sz
      obtain ⟨ne,b,hb⟩ := (ax i ⟨z,zs,zi⟩).resolve_left (fun h => ze (h z zs zi))
      have cls : ((S \ E).filter fun x => f x=i) = S.filter fun x => x.val%D=i := by
        ext x
        simp only [mem_filter,mem_sdiff,f]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hb x h.1 h.2).1⟩,h.2⟩⟩
      rw [cls]
      calc
        _ = ∑ x ∈ S with x.val%D=i, chi N Y b*chi M ↑u (x.val:ZMod M) := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨xs,xi⟩ := mem_filter.mp hx
          exact parts b x (hb x xs xi).2
        _ = 0 := by rw [← mul_sum,drop u i ne,mul_zero]
    · rw [not_nonempty_iff_eq_empty.mp empty,sum_empty]
  exact (by simpa only [ex,zero_add] using
    (sum_sdiff sub (f:=fun x => chi N y x)))

end LinearLocal



namespace LinearConclusion
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma projected {N M D c : ℕ} [NeZero N] [NeZero M]
    {S E : Finset (ZMod N)} (sub : E⊆S) (hc : c<D)
    (drop : ∀ u : (ZMod M)ˣ, ∀ i : ℕ, i≠c →
      (∑ x ∈ S with x.val%D=i, chi M ↑u (x.val:ZMod M))=0)
    (whole : ∀ z∈S, z∉E → z.val%D≠c ∧ ∀ x∈S, x.val%D=z.val%D → x∉E)
    (u : (ZMod M)ˣ) :
    (∑ x ∈ E, chi M ↑u (x.val:ZMod M))=(∑ x ∈ S, chi M ↑u (x.val:ZMod M)) := by
  let f := fun x : ZMod N => x.val%D
  have mem : ∀ x ∈ S \ E, f x ∈ range D :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  have ex : ∑ x ∈ S \ E, chi M ↑u (x.val:ZMod M)=0 := by
    rw [← sum_fiberwise_of_maps_to mem]
    refine sum_eq_zero fun i _ => ?_
    by_cases empty : ((S \ E).filter fun x => f x=i).Nonempty
    · obtain ⟨z,hz⟩ := empty
      obtain ⟨sz,zi⟩ := mem_filter.mp hz
      obtain ⟨zs,ze⟩ := mem_sdiff.mp sz
      obtain ⟨ne,off⟩ := whole z zs ze
      subst i
      have cls : ((S \ E).filter fun x => f x=f z) = S.filter fun x => x.val%D=z.val%D := by
        ext x
        simp only [mem_filter,mem_sdiff,f]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,off x h.1 h.2⟩,h.2⟩⟩
      rw [cls,drop u _ ne]
    · rw [not_nonempty_iff_eq_empty.mp empty,sum_empty]
  simpa only [ex,zero_add] using sum_sdiff sub (f:=fun x => chi M ↑u (x.val:ZMod M))

private lemma choose_modulus {M p q a b : ℕ} [NeZero M]
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (ha : 4≤a) (hb : 4≤b)
    (em : M=p^a*q^b) (casesP : p=2 ∨ p=3 ∧ (q=5 ∨ q=7))
    (two : p=2 → 5≤q → q+1 < 2^(a-1)) :
    ∃ L D : ℕ, M=L*D ∧ 0<L ∧ 0<D ∧
      (∀ x : ℕ, x.Prime → x∣M → x∣L) ∧ (2∣M → 4∣L) ∧
      (∀ x : ℕ, x.Prime → x∣M → ∃ k i j : ℕ, M=k*x^i ∧ (1+L)%k=x^j%k) ∧
      ((D=p ∧ 5≤q) ∨ (p=2 ∧ q=3 ∧ M=24*D)) := by
  have rad : ∀ x : ℕ, x.Prime → x∣M → x=p ∨ x=q := by
    intro x hx d
    rw [em,hx.dvd_mul] at d
    exact d.imp (fun h => (Nat.prime_dvd_prime_iff_eq hx hp).mp (hx.dvd_of_dvd_pow h))
      (fun h => (Nat.prime_dvd_prime_iff_eq hx hq).mp (hx.dvd_of_dvd_pow h))
  have pp := hp.two_le
  by_cases small : q=3
  · have eq : p=2 := by omega
    subst p q
    have d : 24∣M := by
      rw [em]
      exact Nat.mul_dvd_mul (pow_dvd_pow 2 (show 3 ≤ a by omega))
        (dvd_pow_self 3 (by omega : b≠0))
    obtain ⟨D,h⟩ := d
    have mp := NeZero.pos M
    refine ⟨24,D,h,by decide,by omega,?_,fun _ => by decide,
      LinearLocal.power25 M a b ha hb em,Or.inr ⟨rfl,rfl,h⟩⟩
    intro x hx dx
    rcases rad x hx dx with rfl|rfl <;> decide
  have big : 5 ≤ q := by
    by_contra! h
    obtain rfl : q=4 := by omega
    norm_num at hq
  let L := p^(a-1)*q^b
  have en : M=L*p := by
    unfold L
    rw [mul_right_comm,←pow_succ,Nat.sub_add_cancel (by omega),em]
  have lp : 0 < L := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  refine ⟨L,p,en,lp,hp.pos,?_,?_,?_,Or.inl ⟨rfl,big⟩⟩
  · intro x hx dx
    rcases rad x hx dx with rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  · intro d
    have eq : p=2 := by have := rad 2 Nat.prime_two d; omega
    subst p
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2≤a-1 by omega)) _
  · rw [em]
    exact LinearLift.single hp hq ha hb (casesP.imp_left (fun h => ⟨h,big,two h big⟩))




theorem solve :
    ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    (∃ C e : ℕ, 1≤e ∧ (e=1 ∨ (e=2 ∧ p=2 ∧ q=3)) ∧ C*M=e*S.card^3 ∧
      (q-1)*M≤q*S.card^2 ∧ (q-1)*S.card^2≤q*M ∧
      2*M.totient≤S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧
      (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      nu S 1=0 ∧
      (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) ∧
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) ∧
      M.totient≤((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card) →
    ∃ (C : ℕ) (E : Finset (ZMod N)), S.card^3 ≤ C*M ∧ (q-1)*M ≤ q*S.card^2 ∧
      (q-1)*S.card^2 ≤ q*M ∧ 2*M.totient ≤ S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧ E⊆S ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ E, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      ((∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y) ∨
        (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ E, chi N y x‖^2=(C:ℝ))) ∧
      (5≤q → E.card^2+M.totient ≤ S.card^2 ∧ (p=2 → M.totient ≤ 2*E.card*(S.card-E.card))) ∧
      (q=3 → 2*M.totient ≤ (S.card-E.card)^2 ∨
        ∃ D c : ℕ, M=24*D ∧ 0<D ∧ (∀ x∈E, x.val%D=c) ∧ (∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y)) := by
  intro N M R p q r a b k _ _ hp hq hr pq pr qr ha hb hk er em en S T hd ps _pt card nd inv _dv wit
  obtain ⟨C,e,ep,alt,ce,lo,hi,low,casesP,ambient,proj,zero,supp,same,mass⟩ := wit
  have pos := hd.1.card_pos
  have cp : 0 < C := by
    have h : 0 < C*M := by rw [ce]; positivity
    by_contra! h0
    rw [show C=0 by omega,zero_mul] at h
    exact (lt_irrefl _ h)
  have size : S.card^3 ≤ C*M := by
    rw [ce]
    exact Nat.le_mul_of_pos_left _ ep
  have pres : ∀ x : ℕ, x.Prime → x∣C → x∣M := by
    intro x hx xd
    have d : x∣e*S.card^3 := by rw [←ce];exact dvd_mul_of_dvd_left xd _
    rcases hx.dvd_mul.mp d with dl|ds
    · rcases alt with one|⟨two,t,_⟩
      · exact (hx.not_dvd_one (one ▸ dl)).elim
      · rw [two] at dl
        have h := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp dl
        rw [h,em,t]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · have h := hx.dvd_of_dvd_pow ds
      have n : x∣M*R := by rw [←en,←card];exact dvd_mul_of_dvd_left h _
      exact (hx.dvd_mul.mp n).resolve_right (fun v => by
        rw [er] at v
        exact nd (((Nat.prime_dvd_prime_iff_eq hx hr).mp (hx.dvd_of_dvd_pow v)) ▸ h))
  have two : p=2 → 5≤q → q+1 < 2^(a-1) := by
    intro eq big
    subst p
    have one : e=1 := alt.resolve_right (by omega)
    rw [one,one_mul] at ce
    exact Unsplit.Arms.small_q hq hr pr qr ha hb big em (by rwa [←er]) hk S T hd ps card nd
      (inv S (by simp)) lo hi ce zero mass
  obtain ⟨L,D,ed,lp,dp,rad,four,power,which⟩ :=
    choose_modulus hp hq pq ha hb em casesP two
  obtain ⟨c,cd,drop⟩ := LinearLocal.solve N M L D C cp ed lp dp rad four
    (fun x hx d => power x hx (pres x hx d)) S proj
  have pick : D=p ∨ (p=2 ∧ q=3 ∧ M=24*D) := which.imp_left And.left
  obtain ⟨E,sub,incl,cells,qbounds⟩ :=
    Unsplit.geometry N M R p q r a b k hp hq hr pq pr qr ha hb hk er em en S ps
      (inv S (by simp)) supp same D c pick cd
  have whole : ∀ z∈S, z∉E → z.val%D≠c ∧ ∀ x∈S, x.val%D=z.val%D → x∉E := by
    intro z hz ne
    have diff : z.val%D≠c := fun e => ne (incl z hz e)
    refine ⟨diff,?_⟩
    rcases cells with ⟨coset,_⟩|fiber
    · exact fun x _ h hx => diff (h.symm.trans (coset x hx))
    · obtain ⟨_,u,f⟩ := (fiber (z.val%D) ⟨z,hz,rfl⟩).resolve_left (fun g => ne (g z hz rfl))
      exact fun x hx h => (f x hx h).1
  refine ⟨C,E,size,lo,hi,low,casesP,sub,?_,?_,?_,?_⟩
  · intro u
    rw [projected sub cd drop whole,proj]
  · rcases cells with ⟨_,inj⟩|fiber
    · exact Or.inl inj
    · right
      have co : M.Coprime R := by
        rw [em,er]
        exact ((((Nat.coprime_primes hp hr).mpr pr).pow_left a).mul_left
          (((Nat.coprime_primes hq hr).mpr qr).pow_left b)).pow_right k
      have dm : D ∣ M := by rw [ed];exact dvd_mul_left _ _
      intro y hy
      rw [LinearLocal.transfer N M D C R en co dm S proj ambient c cd drop E sub fiber y hy,
        ambient y hy]
  · intro big
    have dp' := (which.resolve_right (fun h => (by omega))).1
    obtain ⟨e1,e2⟩ := qbounds.1 dp'
    exact ⟨(Nat.add_le_add_left mass _).trans e1, fun h => mass.trans (e2 h)⟩
  · intro small
    obtain ⟨t,_,e⟩ := which.resolve_left (by omega)
    rcases qbounds.2 t small e with cen|inj
    · exact Or.inl ((Nat.mul_le_mul_left 2 mass).trans cen)
    · exact Or.inr ⟨D,c,e,dp,inj⟩

end LinearConclusion



namespace Unsplit
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

theorem exclude :
    ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    (∃ C e : ℕ, 1≤e ∧ (e=1 ∨ (e=2 ∧ p=2 ∧ q=3)) ∧ C*M=e*S.card^3 ∧
      (q-1)*M≤q*S.card^2 ∧ (q-1)*S.card^2≤q*M ∧
      2*M.totient≤S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧
      (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      nu S 1=0 ∧
      (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) ∧
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) ∧
      M.totient≤((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card) → False := by
  intro N M R p q r a b k _ _ hp hq hr pq pr qr ha hb hk er em en S T hd ps pt card nd inv dv wit
  have locate : UnsplitEnergy.Target :=
    UnsplitEnergy.main LinearAntipodal.solve ⟨LinearLocal.filtered,LinearLocal.projected⟩
      LinearConclusion.solve
  obtain ⟨C,E,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    locate N M R p q r a b k hp hq hr pq pr qr ha hb hk er em en S T hd ps pt card nd inv dv wit
  exact LinearEnd.solve M p q a b S.card C E hp hq pq ha hb em hd.1.card_pos
    h1 h2 h3 h4 h5 h6 h7 h8 h9

end Unsplit

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := Unsplit.exclude
