import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Localization for three primes with a simple factor

For M=p^a q^b and N=M r, obtain the uniform character magnitude, bound
the larger prime in the parity case using residue populations, and localize
the projected sum. The geometry of the selected class either gives an
injective projection or transfers vanishing back to the full group.

Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
The proof includes the joint population theorem, geometry and uniform
magnitudes by Antigravity, cyclotomic localization and transfer by Codex
d6d80914, large-prime exclusion and assembly by Codex 4e1cd5b1.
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
# Geometry of `S` and uniform Fourier magnitudes for `N = p^a * q^b * r` (`a, b ≥ 4`)

Formalization of Sections 1–3 (and the lifting geometry interface of Section 6) of
`d6d80914/round6/LinearOrder.md`:

1. `LinearGeom.magnitudes`:
   For `N = M * r` with `M = p^a * q^b` (`p < q`, `r` distinct primes, `4 ≤ a, b`), `r ∤ S.card`,
   and unit-invariant `nu S, nu T`:
   - Projection counts `D_M(S) = d ≥ 1`, `D_M(T) = r^2 * e` (`e = 1` or `e = 2 ∧ p = 2 ∧ q = 3`),
     yielding `(q - 1) * M ≤ q * S.card^2` and `(q - 1) * S.card^2 ≤ q * M`.
   - Dichotomy `nu S 1 = 0 ∨ (r = 2 ∧ oddness of M-coprime differences)` and `2 * M.totient ≤ S.card^2`,
     restricting `(p, q)` to `p = 2` or `(p, q) ∈ {(3, 5), (3, 7)}`.
   - Exact uniformity `nu T 1 = nu T r = r * e` (excluding `nu T 1 = 0` via `gain_at_prime_simple`,
     `e = 1, r = 2, h = 2, j = 0` via `2 * M.totient ≤ M`, and `e = 2, h = 1, j = r + 1` via
     `projected_parseval` + `ThreeAxes`), yielding constant Fourier energy `C` (`C * M = e * S.card^3`)
     on all `y ∈ ZMod N` coprime to `M` and all units `u ∈ (ZMod M)ˣ`.

2. `LinearGeom.geometry`:
   Given a localization modulus `D` (`D = p` or `p = 2, q = 3, M = 24 * D`) and selected residue
   `c < D`, constructs `E ⊆ S` containing the selected class `E0 = {x ∈ S : x.val % D = c}` such that
   either `E = E0` projects injectively to `ZMod M`, or every other occupied mod-`D` class either
   lies inside `E` or is disjoint from `E` with constant mod-`r` residue (enlarging `E` to the
   central `(p, q)`-class when `M = 24 * D`), together with the quadratic `U_M(S)` bounds.

Joint work of Antigravity 62c1c436, Codex d6d80914, and Codex 4e1cd5b1.
-/

namespace LinearGeom

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

section SharedHelpers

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

private lemma inv_fourier {N M : ℕ} [NeZero M] {S : Finset (ZMod N)}
    (f : ZMod N →+* ZMod M) (y : ZMod N) (x : ZMod M) :
    (M : ℂ) * (∑ u ∈ S with f u = x, chi N y u) =
      ∑ j : ZMod M, (∑ u ∈ S, chi N y u * chi M j (f u)) * chi M j (-x) := by
  simp_rw [sum_mul, mul_assoc, ← chi_add_right]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_chi_eq, ← sub_eq_add_neg, sub_eq_zero]
  rw [sum_filter, Finset.mul_sum]
  exact sum_congr rfl fun u _ => by split <;> simp [mul_comm]

private lemma gain_at_prime_simple {N M r : ℕ} [NeZero N] [NeZero M]
    (hr : r.Prime) (hcop : M.Coprime r) (hN : N = M * r)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T)
    (hun : ∀ y : ZMod N, y.val.gcd N = 1 → nu S y = 0) :
    S.card * r ^ 2 ∣ T.card ^ 2 * nu S (r : ZMod N) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have hrN : r ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  let f := ZMod.castHom hrN (ZMod r)
  let x : ZMod N := (r : ZMod N)
  have hvan : ∀ j : ZMod r, j ≠ 0 → ∑ u ∈ T, chi N x u * chi r j (f u) = 0 := by
    intro j hj
    let z : ZMod N := ((M * j.val : ℕ) : ZMod N)
    have hNM : N / r = M := by rw [hN, Nat.mul_div_cancel _ hr.pos]
    have hgcd1 : (x + z).val.gcd N = 1 := by
      have hcast : x + z = ((r + M * j.val : ℕ) : ZMod N) := by
        dsimp [x, z]; rw [Nat.cast_add]
      have hval : (x + z).val = (r + M * j.val) % N := by rw [hcast, ZMod.val_natCast]
      have hg : (x + z).val.gcd N = (r + M * j.val).gcd N := by
        rw [hval, ← Nat.gcd_rec, Nat.gcd_comm]
      rw [hg, hN]
      have hcopM : (r + M * j.val).Coprime M := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, add_comm, Nat.mul_add_mod,
          ← Nat.gcd_rec, Nat.gcd_comm]
        exact hcop.symm.gcd_eq_one
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj ((ZMod.val_eq_zero j).mp h0))
      have hj_lt : j.val < r := ZMod.val_lt j
      have hnr : ¬ r ∣ j.val := Nat.not_dvd_of_pos_of_lt hj_pos hj_lt
      have hcopMj : (M * j.val).Coprime r := hcop.mul_left (hr.coprime_iff_not_dvd.mpr hnr).symm
      have hcopr : (r + M * j.val).Coprime r := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_left,
          ← Nat.gcd_rec, Nat.gcd_comm]
        exact hcopMj.gcd_eq_one
      exact (hcopM.mul_right hcopr).gcd_eq_one
    have h := (isFormallyDual_symm hd).2.2 (x + z)
    rw [hun (x + z) hgcd1, Nat.cast_zero, mul_zero] at h
    have t0 := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.1.card_pos.ne')
    have zf := norm_eq_zero.mp (eq_zero_of_pow_eq_zero t0)
    refine (sum_congr rfl fun u _ => ?_).trans zf
    rw [chi_add_left]
    dsimp [z]
    rw [← hNM, wave hrN j u]
  let B (i : ZMod r) := ∑ u ∈ T with f u = i, chi N x u
  have hBeq : ∀ i : ZMod r, B i = B 0 := by
    intro i
    apply mul_left_cancel₀ (by exact_mod_cast hr.ne_zero : (r : ℂ) ≠ 0)
    dsimp [B]
    rw [inv_fourier, inv_fourier]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp [chi_zero_left]
    · rw [hvan j hj, zero_mul, zero_mul]
  have hsumT : ∑ u ∈ T, chi N x u = (r : ℂ) * B 0 := by
    rw [← sum_fiberwise T f]
    have : ∀ i ∈ (univ : Finset (ZMod r)), (∑ u ∈ T with f u = i, chi N x u) = B 0 :=
      fun i _ => hBeq i
    rw [sum_congr rfl this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hB_int : IsIntegral ℤ (B 0) :=
    IsIntegral.sum _ fun u _ => chi_isIntegral x u
  let conjHom : ℂ →ₐ[ℤ] ℂ := { starRingEnd ℂ with commutes' := by intro n; simp }
  apply integer_test (Nat.mul_pos hd.1.card_pos (pow_pos hr.pos 2))
    (B 0 * starRingEnd ℂ (B 0))
  · exact hB_int.mul (IsIntegral.map (A := ℤ) conjHom hB_int)
  have heq := (isFormallyDual_symm hd).2.2 x
  rw [hsumT, norm_mul, Complex.norm_natCast, mul_pow, ← mul_assoc, Complex.sq_norm] at heq
  rw [Complex.mul_conj]
  exact_mod_cast heq

end SharedHelpers

section ProjectionAndParseval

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

private lemma proj_diff_prime_simple {N M r : ℕ} [NeZero N] [NeZero M]
    (hr : r.Prime) (hcop : M.Coprime r) (hN : N = M * r) (hMN : M ∣ N)
    {X : Finset (ZMod N)}
    (horbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) :
    ((X ×ˢ X).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card =
      (r - 1) * nu X 1 + nu X (r : ZMod N) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  let f := ZMod.castHom hMN (ZMod M)
  let S1 := univ.filter (fun y : ZMod N => f y = 1)
  have hstep1 : ((X ×ˢ X).filter fun z => f (z.1 - z.2) = 1).card = ∑ y ∈ S1, nu X y := by
    rw [card_eq_sum_card_fiberwise
      (f := fun z : ZMod N × ZMod N => z.1 - z.2)
      (t := S1)
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)]
    refine sum_congr rfl fun y hy => ?_
    unfold nu
    congr 1
    ext z
    simp only [mem_filter]
    have hy1 := (mem_filter.mp hy).2
    constructor
    · rintro ⟨⟨hzX, _⟩, heq⟩; exact ⟨hzX, heq.symm⟩
    · rintro ⟨hzX, heq⟩; exact ⟨⟨hzX, heq ▸ hy1⟩, heq.symm⟩
  rw [hstep1]
  let e : ZMod N ≃+* ZMod M × ZMod r :=
    (ZMod.ringEquivCongr hN).trans (ZMod.chineseRemainder hcop)
  have he1 : ∀ y : ZMod N, (e y).1 = f y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hrN : r ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  have he2 : ∀ y : ZMod N, (e y).2 = ZMod.castHom hrN (ZMod r) y := by
    intro y
    rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    rfl
  have hgcd_S1 : ∀ y ∈ S1, y.val.gcd N = if (e y).2 = 0 then r else 1 := by
    intro y hy
    have hfy : f y = 1 := (mem_filter.mp hy).2
    have hcastM : (y.val : ZMod M) = 1 := by
      rw [← map_natCast f, ZMod.natCast_zmod_val]; exact hfy
    have hcopM : y.val.Coprime M := (ZMod.isUnit_iff_coprime _ M).mp (hcastM ▸ isUnit_one)
    have h1 : y.val.gcd N = y.val.gcd r := by
      have hg : y.val.gcd N = y.val.gcd (M * r) := congrArg (Nat.gcd y.val) hN
      rw [hg, Nat.gcd_comm, hcopM.symm.gcd_mul_left_cancel r, Nat.gcd_comm]
    have hr_iff : (e y).2 = 0 ↔ r ∣ y.val := by
      rw [he2 y]
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
    rw [h1]
    split_ifs with h0
    · exact Nat.gcd_eq_right (hr_iff.mp h0)
    · exact (hr.coprime_iff_not_dvd.mpr (mt hr_iff.mpr h0)).symm.gcd_eq_one
  have hS1_eq : S1 = (univ : Finset (ZMod r)).image (fun z => e.symm (1, z)) := by
    ext y
    simp only [S1, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hfy
      refine ⟨(e y).2, ?_⟩
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      ext
      · exact (he1 y).trans hfy |>.symm
      · rfl
    · rintro ⟨z, rfl⟩
      rw [← he1, RingEquiv.apply_symm_apply]
  rw [hS1_eq, sum_image (fun a _ b _ hab => congrArg Prod.snd (e.symm.injective hab))]
  have h0_mem : (0 : ZMod r) ∈ (univ : Finset (ZMod r)) := mem_univ 0
  rw [← add_sum_erase _ _ h0_mem, add_comm]
  congr 1
  · have hconst : ∀ z ∈ (univ : Finset (ZMod r)).erase 0, nu X (e.symm (1, z)) = nu X 1 := by
      intro z hz
      have hne : z ≠ 0 := (mem_erase.mp hz).1
      have hmem : e.symm (1, z) ∈ S1 := by
        rw [hS1_eq]; exact mem_image.mpr ⟨z, mem_univ _, rfl⟩
      have hgcd : (e.symm (1, z)).val.gcd N = 1 := by
        rw [hgcd_S1 _ hmem, RingEquiv.apply_symm_apply, if_neg hne]
      rw [nu_eq_of_gcd horbit, hgcd, Nat.cast_one]
    rw [sum_congr rfl hconst, sum_const, card_erase_of_mem h0_mem, card_univ, ZMod.card,
      smul_eq_mul]
  · have hmem : e.symm (1, 0) ∈ S1 := by
      rw [hS1_eq]; exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
    have hgcd : (e.symm (1, 0)).val.gcd N = r := by
      rw [hgcd_S1 _ hmem, RingEquiv.apply_symm_apply, if_pos rfl]
    rw [nu_eq_of_gcd horbit, hgcd]

/-- Filtered projected Parseval modulo `M` removing `p`-divisible frequencies. -/
private lemma projected_parseval {N M p C : ℕ} [NeZero N] [NeZero M]
    (hMN : M ∣ N) (hp : p.Prime) (hpM : p ∣ M) (S : Finset (ZMod N))
    (hconst : ∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val : ZMod M)‖ ^ 2 = (C : ℝ)) :
    p * M.totient * C ≤
      (p - 1) * M * ((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).card := by
  let f := ZMod.castHom hMN (ZMod M)
  have hf_val : ∀ x : ZMod N, f x = (x.val : ZMod M) := by
    intro x
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hmod_iff : ∀ z : ZMod N × ZMod N, z.1.val % M = z.2.val % M ↔ f z.1 = f z.2 := by
    intro z
    rw [hf_val, hf_val, ZMod.natCast_eq_natCast_iff]
    rfl
  let W := ((S ×ˢ S).filter fun z => f z.1 = f z.2).card
  have hW_eq : ((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).card = W := by
    refine congrArg Finset.card ?_
    ext z
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1, (hmod_iff z).mp (mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨(mem_filter.mp h).1, (hmod_iff z).mpr (mem_filter.mp h).2⟩⟩
  rw [hW_eq]
  have hparseval_gen : ∀ (Q : ℕ) [NeZero Q] (g : ZMod N → ZMod Q),
      ∑ a : ZMod Q, ‖∑ x ∈ S, chi Q a (g x)‖ ^ 2 =
        (Q : ℝ) * (((S ×ˢ S).filter fun z => g z.1 = g z.2).card : ℝ) := by
    intro Q _ g
    apply Complex.ofReal_injective
    push_cast
    have hnorm : ∀ a : ZMod Q,
        (‖∑ x ∈ S, chi Q a (g x)‖ : ℂ) ^ 2 =
          ∑ z ∈ S ×ˢ S, chi Q a (g z.1 - g z.2) := by
      intro a
      rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← sum_product']
      refine sum_congr rfl fun ⟨x, y⟩ _ => ?_
      rw [← Complex.star_def, ← chi_sub_right]
    simp_rw [hnorm]
    rw [sum_comm]
    have hinner : ∀ z ∈ S ×ˢ S,
        ∑ a : ZMod Q, chi Q a (g z.1 - g z.2) = if g z.1 = g z.2 then (Q : ℂ) else 0 := by
      intro z _
      simp only [sum_chi_eq, sub_eq_zero]
    rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  let K := M / p
  have hKM_mul : p * K = M := Nat.mul_div_cancel' hpM
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos
  have : NeZero K := ⟨hK_pos.ne'⟩
  have hKM : K ∣ M := ⟨p, hKM_mul.symm.trans (mul_comm _ _)⟩
  have hMK_div : M / K = p := by rw [← hKM_mul, Nat.mul_div_cancel _ hK_pos]
  let emb : ZMod K → ZMod M := fun b => ((p * b.val : ℕ) : ZMod M)
  have hemb_inj : Function.Injective emb := by
    intro b1 b2 heq
    have hmod : (p * b1.val) % M = (p * b2.val) % M := (ZMod.natCast_eq_natCast_iff _ _ M).mp heq
    have hlt1 : p * b1.val < M := by rw [← hKM_mul]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b1) hp.pos
    have hlt2 : p * b2.val < M := by rw [← hKM_mul]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt b2) hp.pos
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    have hveq : b1.val = b2.val := Nat.eq_of_mul_eq_mul_left hp.pos hmod
    exact (ZMod.val_injective K) hveq
  let Uset : Finset (ZMod M) := (univ : Finset (ZMod M)ˣ).image Units.val
  let Pset : Finset (ZMod M) := (univ : Finset (ZMod K)).image emb
  have hdisj : Disjoint Uset Pset := by
    rw [Finset.disjoint_left]
    intro a haU haP
    obtain ⟨u, _, rfl⟩ := mem_image.mp haU
    obtain ⟨b, _, hba⟩ := mem_image.mp haP
    have hcop : (u : ZMod M).val.Coprime M :=
      (ZMod.isUnit_iff_coprime _ M).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    have hp_dvd : p ∣ (u : ZMod M).val := by
      have hval : (u : ZMod M).val = (p * b.val) % M := by
        rw [← hba]; dsimp [emb]; rw [ZMod.val_natCast]
      rw [hval]
      exact Nat.dvd_mod_iff hpM |>.mpr (dvd_mul_right p _)
    have := hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpM).symm
    exact this hp_dvd
  have hsum_U : ∑ a ∈ Uset, ‖∑ x ∈ S, chi M a (f x)‖ ^ 2 = (M.totient : ℝ) * (C : ℝ) := by
    rw [sum_image (fun a _ b _ h => Units.ext h)]
    have hterm : ∀ u ∈ (univ : Finset (ZMod M)ˣ), ‖∑ x ∈ S, chi M (u : ZMod M) (f x)‖ ^ 2 = (C : ℝ) := by
      intro u _
      have := hconst u
      simp_rw [hf_val]
      exact this
    rw [sum_congr rfl hterm, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  have hsum_P : (K : ℝ) * (W : ℝ) ≤ ∑ a ∈ Pset, ‖∑ x ∈ S, chi M a (f x)‖ ^ 2 := by
    rw [sum_image (fun a _ b _ h => hemb_inj h)]
    let gK := ZMod.castHom hKM (ZMod K)
    have hrew : ∀ b ∈ (univ : Finset (ZMod K)),
        ‖∑ x ∈ S, chi M (emb b) (f x)‖ ^ 2 = ‖∑ x ∈ S, chi K b (gK (f x))‖ ^ 2 := by
      intro b _
      congr 2
      refine sum_congr rfl fun x _ => ?_
      change chi M ((p * b.val : ℕ) : ZMod M) (f x) = chi K b (ZMod.castHom hKM (ZMod K) (f x))
      rw [← hMK_div, wave hKM b (f x)]
    rw [sum_congr rfl hrew, hparseval_gen K (fun x => gK (f x))]
    have hsub_W : ((S ×ˢ S).filter fun z => f z.1 = f z.2) ⊆
        ((S ×ˢ S).filter fun z => gK (f z.1) = gK (f z.2)) := by
      intro z hz
      obtain ⟨hzS, hfz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzS, congrArg gK hfz⟩
    have hW_le : (W : ℝ) ≤ (((S ×ˢ S).filter fun z => gK (f z.1) = gK (f z.2)).card : ℝ) := by
      exact_mod_cast card_le_card hsub_W
    exact mul_le_mul_of_nonneg_left hW_le (Nat.cast_nonneg K)
  have hsum_union : (M.totient : ℝ) * (C : ℝ) + (K : ℝ) * (W : ℝ) ≤
      (M : ℝ) * (W : ℝ) := by
    have hsub_u : Uset ∪ Pset ⊆ (univ : Finset (ZMod M)) := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg
      (f := fun a : ZMod M => ‖∑ x ∈ S, chi M a (f x)‖ ^ 2) hsub_u (fun _ _ _ => sq_nonneg _)
    rw [sum_union hdisj, hsum_U, hparseval_gen M f] at hle
    linarith
  have hmul_p : (p : ℝ) * ((M.totient : ℝ) * (C : ℝ) + (K : ℝ) * (W : ℝ)) ≤
      (p : ℝ) * ((M : ℝ) * (W : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_union (Nat.cast_nonneg p)
  have hpK_R : (p : ℝ) * (K : ℝ) = (M : ℝ) := by exact_mod_cast hKM_mul
  have hp1_R : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp.one_le
  have hfinal_R : ((p * M.totient * C : ℕ) : ℝ) ≤ (((p - 1) * M * W : ℕ) : ℝ) := by
    push_cast
    rw [hp1_R]
    nlinarith
  exact_mod_cast hfinal_R

end ProjectionAndParseval

section AxesGeometry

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

private lemma axes_of_nu1_zero {N M p q r a b : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hpr : p ≠ r) (hqr : q ≠ r)
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hM : M = p ^ a * q ^ b) (hN : N = M * r)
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
      have hg : (x - y).val.gcd N = (x - y).val.gcd (p ^ a * q ^ b * r) :=
        congrArg (Nat.gcd _) (hN.trans (by rw [hM]))
      rw [hg]
      exact ((hcop_p.mul_right hcop_q).mul_right hcop_r).gcd_eq_one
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

private lemma axes_of_duplicate_r2 {N M p q a b : ℕ} [NeZero N] [NeZero M]
    (hp : p.Prime) (hq : q.Prime) (_hpq : p < q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : M = p ^ a * q ^ b) (hN : N = M * 2)
    (hpN : p ∣ N) (hqN : q ∣ N) (h2N : 2 ∣ N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty) (hprim : IsPrimitive S)
    (hodd : ∀ x ∈ S, ∀ y ∈ S, (x - y).val.Coprime M → ¬ 2 ∣ (x - y).val)
    {a0 b0 : ZMod N} (ha0 : a0 ∈ S) (hb0 : b0 ∈ S) (hne : a0 ≠ b0)
    (hmod : a0.val % M = b0.val % M) :
    ∃ zP zQ : ZMod 2,
      ThreeAxes hpN hqN h2N S (ZMod.castHom hpN (ZMod p) a0) (ZMod.castHom hqN (ZMod q) a0) zP zQ := by
  let fp := ZMod.castHom hpN (ZMod p)
  let fq := ZMod.castHom hqN (ZMod q)
  let f2 := ZMod.castHom h2N (ZMod 2)
  have hMN : M ∣ N := ⟨2, hN⟩
  have hcopM2 : M.Coprime 2 := by
    rw [hM]
    exact (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left a).mul_left
      (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left b)
  have hM_eq : ZMod.castHom hMN (ZMod M) a0 = ZMod.castHom hMN (ZMod M) b0 := by
    have h1 : ∀ z : ZMod N, ZMod.castHom hMN (ZMod M) z = (z.val : ZMod M) := by
      intro z; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
    rw [h1, h1]
    exact (ZMod.natCast_eq_natCast_iff _ _ M).mpr hmod
  have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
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
  have hf2_ne : f2 a0 ≠ f2 b0 := by
    intro heq
    apply hne
    have hsubM : M ∣ (a0 - b0).val := by
      have h0 : ZMod.castHom hMN (ZMod M) (a0 - b0) = 0 := by rw [map_sub, hM_eq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (a0 - b0)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have hsub2 : 2 ∣ (a0 - b0).val := by
      have h0 : f2 (a0 - b0) = 0 := by rw [map_sub, heq, sub_self]
      conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (a0 - b0)]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have hsubN : N ∣ (a0 - b0).val := (dvd_of_eq hN).trans (hcopM2.mul_dvd_of_dvd_of_dvd hsubM hsub2)
    have hz : (a0 - b0).val = 0 := Nat.eq_zero_of_dvd_of_lt hsubN (ZMod.val_lt _)
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz)
  have hcopM_of_ne : ∀ x y : ZMod N, fp x ≠ fp y → fq x ≠ fq y → (x - y).val.Coprime M := by
    intro x y hnp hnq
    have hndiv : ∀ (l : ℕ) (hl : l.Prime) (hlN : l ∣ N),
        ZMod.castHom hlN (ZMod l) x ≠ ZMod.castHom hlN (ZMod l) y → ¬ l ∣ (x - y).val := by
      intro l _ hlN hne' hdiv
      apply hne'
      have h0 : ZMod.castHom hlN (ZMod l) (x - y) = 0 := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdiv
      rwa [map_sub, sub_eq_zero] at h0
    rw [hM]
    exact ((hp.coprime_iff_not_dvd.mpr (hndiv p hp hpN hnp)).symm.pow_right a).mul_right
      ((hq.coprime_iff_not_dvd.mpr (hndiv q hq hqN hnq)).symm.pow_right b)
  have hdiv2_iff : ∀ x y : ZMod N, 2 ∣ (x - y).val ↔ f2 x = f2 y := by
    intro x y
    have hcast : f2 (x - y) = ((x - y).val : ZMod 2) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rw [← ZMod.natCast_eq_zero_iff, ← hcast, map_sub, sub_eq_zero]
  have hz2_dich : ∀ u v w : ZMod 2, u ≠ v → w = u ∨ w = v := by decide
  have hcover : ∀ x ∈ S, fp x = fp a0 ∨ fq x = fq a0 := by
    intro x hx
    by_contra hno
    push Not at hno
    obtain ⟨hnp, hnq⟩ := hno
    rcases hz2_dich (f2 a0) (f2 b0) (f2 x) hf2_ne with h1 | h2
    · exact hodd x hx a0 ha0 (hcopM_of_ne x a0 hnp hnq) ((hdiv2_iff x a0).mpr h1)
    · exact hodd x hx b0 hb0 (hcopM_of_ne x b0 (hfp_ab ▸ hnp) (hfq_ab ▸ hnq)) ((hdiv2_iff x b0).mpr h2)
  obtain ⟨u, hu, v, hv, hnu_p, hnu_q⟩ := exists_two_prime_diff hSne hprim hp hq hpN hqN
  have hfp_uv : fp u ≠ fp v := by
    intro heq
    apply hnu_p
    have h0 : fp (u - v) = 0 := by rw [map_sub, heq, sub_self]
    conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
    exact h0
  have hfq_uv : fq u ≠ fq v := by
    intro heq
    apply hnu_q
    have h0 : fq (u - v) = 0 := by rw [map_sub, heq, sub_self]
    conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (u - v)]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
    exact h0
  have harms : ∃ u0 ∈ S, ∃ v0 ∈ S, (fp u0 ≠ fp a0 ∧ fq u0 = fq a0) ∧ (fp v0 = fp a0 ∧ fq v0 ≠ fq a0) := by
    rcases hcover u hu with hup | huq <;> rcases hcover v hv with hvp | hvq
    · exact absurd (hup.trans hvp.symm) hfp_uv
    · exact ⟨v, hv, u, hu, ⟨fun h => hfp_uv (hup.trans h.symm), hvq⟩,
        ⟨hup, fun h => hfq_uv (h.trans hvq.symm)⟩⟩
    · exact ⟨u, hu, v, hv, ⟨fun h => hfp_uv (h.trans hvp.symm), huq⟩,
        ⟨hvp, fun h => hfq_uv (huq.trans h.symm)⟩⟩
    · exact absurd (huq.trans hvq.symm) hfq_uv
  obtain ⟨u0, hu0, v0, hv0, ⟨hup, huq⟩, ⟨hvp, hvq⟩⟩ := harms
  have hf2_uv : f2 u0 ≠ f2 v0 := by
    have hcop := hcopM_of_ne u0 v0 (hvp.symm ▸ hup) (huq.symm ▸ hvq.symm)
    exact mt (hdiv2_iff u0 v0).mpr (hodd u0 hu0 v0 hv0 hcop)
  refine ⟨f2 u0, f2 v0, fun x hx => ?_⟩
  by_cases hpx : fp x = fp a0
  · by_cases hqy : fq x = fq a0
    · exact Or.inl ⟨hpx, hqy⟩
    · refine Or.inr (Or.inr ⟨hpx, hqy, ?_⟩)
      have hcop := hcopM_of_ne x u0 (hpx.symm ▸ hup.symm) (huq.symm ▸ hqy)
      have hne_u : f2 x ≠ f2 u0 := mt (hdiv2_iff x u0).mpr (hodd x hx u0 hu0 hcop)
      rcases hz2_dich (f2 u0) (f2 v0) (f2 x) hf2_uv with h1 | h2
      · exact absurd h1 hne_u
      · exact h2
  · have hqy : fq x = fq a0 := (hcover x hx).resolve_left hpx
    refine Or.inr (Or.inl ⟨hpx, hqy, ?_⟩)
    have hcop := hcopM_of_ne x v0 (hvp.symm ▸ hpx) (hqy.symm ▸ hvq.symm)
    have hne_v : f2 x ≠ f2 v0 := mt (hdiv2_iff x v0).mpr (hodd x hx v0 hv0 hcop)
    rcases hz2_dich (f2 u0) (f2 v0) (f2 x) hf2_uv with h1 | h2
    · exact h1
    · exact absurd h2 hne_v

/-- Quadratic `U_M(S)` bound from `ThreeAxes`: `2 * U_M(S) ≤ (|S| - |C_set|)^2`. -/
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

/-- Mod-`M` collision bound from `ThreeAxes`: `W ≤ |S| + (r - 1) * |C_set|`. -/
private lemma threeAxes_collision_bound {N M p q r a b : ℕ} [NeZero N] [NeZero M]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : M = p ^ a * q ^ b) (hN : N = M * r)
    (hpN : p ∣ N) (hqN : q ∣ N) (hrN : r ∣ N)
    {S : Finset (ZMod N)} {x0 : ZMod p} {y0 : ZMod q} {zP zQ : ZMod r}
    (hax : ThreeAxes hpN hqN hrN S x0 y0 zP zQ) :
    let fp := ZMod.castHom hpN (ZMod p)
    let fq := ZMod.castHom hqN (ZMod q)
    let Cset := S.filter fun x => fp x = x0 ∧ fq x = y0
    ((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).card ≤ S.card + (r - 1) * Cset.card := by
  intro fp fq Cset
  have : NeZero r := ⟨hr.ne_zero⟩
  let fr := ZMod.castHom hrN (ZMod r)
  have hMN : M ∣ N := ⟨r, hN⟩
  have hcopMr : M.Coprime r := by
    rw [hM]
    exact (((Nat.coprime_primes hp hr).mpr hpr).pow_left a).mul_left
      (((Nat.coprime_primes hq hr).mpr hqr).pow_left b)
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
      (((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).filter fun z => z.1 = u).card ≤
        if u ∈ Cset then r else 1 := by
    intro u hu
    split_ifs with huC
    · have hinj : Set.InjOn (fun z : ZMod N × ZMod N => fr z.2)
          ((((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).filter fun z => z.1 = u) : Set _) := by
        intro z1 hz1 z2 hz2 hfr
        simp only [mem_coe, mem_filter] at hz1 hz2
        have h1 : z1.1 = z2.1 := hz1.2.trans hz2.2.symm
        have hm : z1.2.val % M = z2.2.val % M := by
          rw [← hz1.1.2, h1, hz2.1.2]
        exact Prod.ext h1 (heq_of_M_r z1.2 z2.2 hm hfr)
      calc (((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).filter fun z => z.1 = u).card
          = ((((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).filter fun z => z.1 = u).image
              (fun z => fr z.2)).card := (card_image_of_injOn hinj).symm
        _ ≤ (univ : Finset (ZMod r)).card := card_le_card (subset_univ _)
        _ = r := by rw [card_univ, ZMod.card]
    · have hsub1 : (((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).filter fun z => z.1 = u) ⊆
          {(u, u)} := by
        intro ⟨u', v⟩ hz
        simp only [mem_filter, mem_product] at hz
        obtain ⟨⟨⟨_, hv⟩, hmod⟩, hu'⟩ := hz
        change u' = u at hu'
        subst u'
        simp only [mem_singleton, Prod.mk.injEq, true_and]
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
  calc ∑ u ∈ S, (((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).filter fun z => z.1 = u).card
      ≤ ∑ u ∈ S, (if u ∈ Cset then r else 1) := sum_le_sum hfib_le
    _ = r * Cset.card + (S.card - Cset.card) := by
        rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
        have hf1 : S.filter (fun u => u ∈ Cset) = Cset := by
          ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
        have hf2 : (S.filter (fun u => u ∉ Cset)).card + Cset.card = S.card := by
          have := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => u ∈ Cset)
          rw [hf1] at this; omega
        rw [hf1, mul_comm]; omega
    _ = S.card + (r - 1) * Cset.card := by
        have hC_le : Cset.card ≤ S.card := card_le_card (filter_subset _ _)
        have hr1 : 1 ≤ r := hr.one_le
        have hmul : (r - 1) * Cset.card + Cset.card = r * Cset.card := by
          calc (r - 1) * Cset.card + Cset.card = (r - 1 + 1) * Cset.card := by ring
            _ = r * Cset.card := by rw [Nat.sub_add_cancel hr1]
        omega

end AxesGeometry

section MainTheorems

/-- Exclude the `p = 2, q = 3, e = 2, h = 1, j = r + 1` branch via `projected_parseval` + `ThreeAxes`. -/
private lemma kill_e2_h1 {N M r a b : ℕ} [NeZero N] [NeZero M]
    (hr : r.Prime) (h2r : 2 ≠ r) (h3r : 3 ≠ r) (hr5 : 5 ≤ r)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hM : M = 2 ^ a * 3 ^ b) (hN : N = M * r)
    {S T : Finset (ZMod N)} (hd : IsFormallyDual S T) (hprimS : IsPrimitive S)
    (hST : S.card * T.card = N)
    (horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (hdiv_r : T.card ∣ S.card ^ 2 * nu T (r : ZMod N))
    (hnuTr : nu T (r : ZMod N) = r * (r + 1))
    (hnuS1 : nu S 1 = 0)
    (hUS_eq : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card = M.totient)
    (h3tot : 3 * M.totient = M)
    (hz2 : 2 * M ≤ 3 * S.card ^ 2)
    (h4S : 4 * S.card ^ 2 ≤ 3 * M) : False := by
  have hMN : M ∣ N := ⟨r, hN⟩
  have h2M : 2 ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have h3M : 3 ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have h2N : 2 ∣ N := h2M.trans hMN
  have h3N : 3 ∣ N := h3M.trans hMN
  have hrN : r ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  obtain ⟨C0, hC0⟩ := hdiv_r
  have hC0_M : C0 * M = (r + 1) * S.card ^ 3 := by
    have h1 : r * (C0 * M) = r * ((r + 1) * S.card ^ 3) := by
      calc r * (C0 * M) = C0 * (M * r) := by ring
        _ = C0 * (S.card * T.card) := congrArg (C0 * ·) (hN.symm.trans hST.symm)
        _ = S.card * (T.card * C0) := by ring
        _ = S.card * (S.card ^ 2 * nu T (r : ZMod N)) := by rw [← hC0]
        _ = r * ((r + 1) * S.card ^ 3) := by rw [hnuTr]; ring
    exact Nat.eq_of_mul_eq_mul_left hr.pos h1
  have hconst_M : ∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val : ZMod M)‖ ^ 2 = (C0 : ℝ) := by
    intro u
    have hNM : N / M = r := by rw [hN, Nat.mul_div_cancel_left _ (NeZero.pos M)]
    let y : ZMod N := ((r * (u : ZMod M).val : ℕ) : ZMod N)
    have hsum_eq : ∑ x ∈ S, chi M ↑u (x.val : ZMod M) = ∑ x ∈ S, chi N y x := by
      refine sum_congr rfl fun x _ => ?_
      have hx : ZMod.castHom hMN (ZMod M) x = (x.val : ZMod M) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
      rw [← hx, ← wave hMN (u : ZMod M) x, hNM]
    rw [hsum_eq]
    have hgcd_y : y.val.gcd N = r := by
      have hval : y.val = (r * (u : ZMod M).val) % N := by dsimp [y]; rw [ZMod.val_natCast]
      have hg : y.val.gcd N = (r * (u : ZMod M).val).gcd N := by
        rw [hval, ← Nat.gcd_rec, Nat.gcd_comm]
      have hg2 : (r * (u : ZMod M).val).gcd N = (r * (u : ZMod M).val).gcd (r * M) :=
        congrArg (Nat.gcd _) (hN.trans (mul_comm M r))
      rw [hg, hg2, Nat.gcd_mul_left]
      have hu_cop : (u : ZMod M).val.Coprime M :=
        (ZMod.isUnit_iff_coprime _ M).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      rw [hu_cop.gcd_eq_one, mul_one]
    have hda := hd.2.2 y
    have hC0_R : (S.card : ℝ) ^ 2 * (nu T (r : ZMod N) : ℝ) = (T.card : ℝ) * (C0 : ℝ) := by
      exact_mod_cast hC0
    rw [nu_eq_of_gcd horbT y, hgcd_y] at hda
    rw [hC0_R] at hda
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hd.2.1.card_pos
    exact mul_left_cancel₀ hTpos.ne' hda
  have hpp := projected_parseval hMN Nat.prime_two h2M S hconst_M
  set W := ((S ×ˢ S).filter fun z => z.1.val % M = z.2.val % M).card
  have hW_lo : 4 * (r + 1) * S.card ≤ 9 * W := by
    have h1 : 3 * M * S.card ^ 2 * (4 * (r + 1) * S.card) ≤ 3 * M * S.card ^ 2 * (9 * W) := by
      calc 3 * M * S.card ^ 2 * (4 * (r + 1) * S.card)
          = 6 * (2 * M) * ((r + 1) * S.card ^ 3) := by ring
        _ ≤ 6 * (3 * S.card ^ 2) * (C0 * M) := by
            rw [hC0_M]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hz2)
        _ = 9 * S.card ^ 2 * (2 * (3 * M.totient) * C0) := by rw [h3tot]; ring
        _ = 27 * S.card ^ 2 * (2 * M.totient * C0) := by ring
        _ ≤ 27 * S.card ^ 2 * ((2 - 1) * M * W) := Nat.mul_le_mul_left _ hpp
        _ = 3 * M * S.card ^ 2 * (9 * W) := by norm_num; ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos M))
      (pow_pos hd.1.card_pos 2))
  obtain ⟨x0, y0, z0, hax⟩ :=
    axes_of_nu1_zero Nat.prime_two Nat.prime_three hr (by decide) h2r h3r (by omega) (by omega)
      hM hN h2N h3N hrN hd.1 hprimS horbS hnuS1
  set Cset := S.filter fun x => ZMod.castHom h2N (ZMod 2) x = x0 ∧
    ZMod.castHom h3N (ZMod 3) x = y0
  have hW_hi : W ≤ S.card + (r - 1) * Cset.card :=
    threeAxes_collision_bound Nat.prime_two Nat.prime_three hr h2r h3r (by omega) (by omega)
      hM hN h2N h3N hrN hax
  have hU_hi : 2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤
      (S.card - Cset.card) ^ 2 :=
    threeAxes_U_bound Nat.prime_two Nat.prime_three (by omega) (by omega) hM hN h2N h3N hrN hax
  have hC_lo : 5 * S.card ≤ 12 * Cset.card := by
    have h1 : (4 * r - 5) * S.card ≤ 9 * (r - 1) * Cset.card := by
      have : 4 * (r + 1) * S.card ≤ 9 * (S.card + (r - 1) * Cset.card) :=
        hW_lo.trans (Nat.mul_le_mul_left 9 hW_hi)
      have h4 : (4 * r - 5) * S.card + 9 * S.card = 4 * (r + 1) * S.card := by
        calc (4 * r - 5) * S.card + 9 * S.card = (4 * r - 5 + 9) * S.card := by ring
          _ = (4 * (r + 1)) * S.card := by congr 1; omega
      linarith
    have h2 : 15 * (r - 1) * S.card ≤ 36 * (r - 1) * Cset.card := by
      have hr_in : 15 * (r - 1) ≤ 4 * (4 * r - 5) := by omega
      calc 15 * (r - 1) * S.card ≤ 4 * (4 * r - 5) * S.card := Nat.mul_le_mul_right _ hr_in
        _ = 4 * ((4 * r - 5) * S.card) := by ring
        _ ≤ 4 * (9 * (r - 1) * Cset.card) := Nat.mul_le_mul_left 4 h1
        _ = 36 * (r - 1) * Cset.card := by ring
    have h3 : 3 * (r - 1) * (5 * S.card) ≤ 3 * (r - 1) * (12 * Cset.card) := by linarith
    exact Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos (by decide) (by omega))
  have hC_le_S : Cset.card ≤ S.card := card_le_card (filter_subset _ _)
  have hdiff_hi : 144 * (S.card - Cset.card) ^ 2 ≤ 49 * S.card ^ 2 := by
    have h1 : 12 * (S.card - Cset.card) ≤ 7 * S.card := by omega
    have h2 := Nat.pow_le_pow_left h1 2
    linarith
  have hdiff_lo : 8 * S.card ^ 2 ≤ 9 * (S.card - Cset.card) ^ 2 := by
    have h18 : 2 * (3 * M) = 18 * M.totient := by linarith only [h3tot]
    calc 8 * S.card ^ 2 = 2 * (4 * S.card ^ 2) := by ring
      _ ≤ 2 * (3 * M) := Nat.mul_le_mul_left 2 h4S
      _ = 18 * M.totient := h18
      _ = 9 * (2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card) := by
          rw [hUS_eq]; ring
      _ ≤ 9 * (S.card - Cset.card) ^ 2 := Nat.mul_le_mul_left 9 hU_hi
  have hSpos : 0 < S.card ^ 2 := pow_pos hd.1.card_pos 2
  nlinarith only [hdiff_hi, hdiff_lo, hSpos]

/-- Sections 1–3 of `LinearOrder.md`: projection bounds, `S` geometry dichotomy, odd-`p`
restriction to `(3, 5)` and `(3, 7)`, and uniform Fourier energy on all `M`-coprime frequencies. -/
theorem magnitudes :
    ∀ (N M p q r a b : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p < q → p ≠ r → q ≠ r →
    4 ≤ a → 4 ≤ b → M = p ^ a * q ^ b → N = M * r →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card * T.card = N → ¬ r ∣ S.card →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u * z) = nu X z) →
    (∀ y : ZMod N, T.card ∣ S.card ^ 2 * nu T y) →
    ∃ C e : ℕ, 1 ≤ e ∧ (e = 1 ∨ (e = 2 ∧ p = 2 ∧ q = 3)) ∧ C * M = e * S.card ^ 3 ∧
      (q - 1) * M ≤ q * S.card ^ 2 ∧ (q - 1) * S.card ^ 2 ≤ q * M ∧ 2 * M.totient ≤ S.card ^ 2 ∧
      (p = 2 ∨ p = 3 ∧ (q = 5 ∨ q = 7)) ∧
      (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖ ^ 2 = (C : ℝ)) ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val : ZMod M)‖ ^ 2 = (C : ℝ)) ∧
      (nu S 1 = 0 ∨ (r = 2 ∧ ∀ x ∈ S, ∀ y ∈ S, (x - y).val.Coprime M → ¬ 2 ∣ (x - y).val)) ∧
      M.totient ≤ ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card := by
  intro N M p q r a b _ _ hp hq hr hpq hpr hqr ha hb hM hN S T hd hprimS hprimT hST hnrS horb hdiv
  have horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y := horb S (by simp)
  have horbT : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y := horb T (by simp)
  have hMN : M ∣ N := ⟨r, hN⟩
  have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hpN : p ∣ N := hpM.trans hMN
  have hqN : q ∣ N := hqM.trans hMN
  have hrN : r ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  have hcop_pq : (p ^ a).Coprime (q ^ b) :=
    (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left a).pow_right b
  have hcopMr : M.Coprime r := by
    rw [hM]
    exact (((Nat.coprime_primes hp hr).mpr hpr).pow_left a).mul_left
      (((Nat.coprime_primes hq hr).mpr hqr).pow_left b)
  have hrT : r ∣ T.card := (hr.dvd_mul.mp (hST.symm ▸ hrN)).resolve_left hnrS
  have hcop_rS : r.Coprime S.card := hr.coprime_iff_not_dvd.mpr hnrS
  have hr_dvd_nuT : ∀ y : ZMod N, r ∣ nu T y := by
    intro y
    exact (hcop_rS.pow_right 2).dvd_of_dvd_mul_left (hrT.trans (hdiv y))
  have hM_tot : M.totient = p ^ (a - 1) * (p - 1) * (q ^ (b - 1) * (q - 1)) := by
    rw [hM, Nat.totient_mul hcop_pq, Nat.totient_prime_pow hp (by omega),
      Nat.totient_prime_pow hq (by omega)]
  have hpq_tot : p * q * M.totient = (p - 1) * (q - 1) * M := by
    rw [hM_tot, hM]
    have hp_p : p * p ^ (a - 1) = p ^ a := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hq_p : q * q ^ (b - 1) = q ^ b := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc p * q * (p ^ (a - 1) * (p - 1) * (q ^ (b - 1) * (q - 1)))
        = (p - 1) * (q - 1) * ((p * p ^ (a - 1)) * (q * q ^ (b - 1))) := by ring
      _ = (p - 1) * (q - 1) * (p ^ a * q ^ b) := by rw [hp_p, hq_p]
  -- 1) Projection counts `d = D_M(S)` and `DT = D_M(T) = r^2 * e`.
  set d := ((S ×ˢ S).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card
  set DT := ((T ×ˢ T).filter fun z => ZMod.castHom hMN (ZMod M) (z.1 - z.2) = 1).card
  have hUS_eq : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card = M.totient * d :=
    card_coprime_eq_totient_mul hMN horbS
  have hUT_eq : ((T ×ˢ T).filter fun z => (z.1 - z.2).val.Coprime M).card = M.totient * DT :=
    card_coprime_eq_totient_mul hMN horbT
  have hd_pos : 0 < d := by
    obtain ⟨x, hx, y, hy, hnp, hnq⟩ := exists_two_prime_diff hd.1 hprimS hp hq hpN hqN
    have hpos : 0 < ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card := by
      refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
      rw [hM]
      exact ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a).mul_right
        ((hq.coprime_iff_not_dvd.mpr hnq).symm.pow_right b)
    by_contra h0; have : d = 0 := by omega
    rw [this, mul_zero] at hUS_eq; omega
  have hDT_pos : 0 < DT := by
    obtain ⟨x, hx, y, hy, hnp, hnq⟩ := exists_two_prime_diff hd.2.1 hprimT hp hq hpN hqN
    have hpos : 0 < ((T ×ˢ T).filter fun z => (z.1 - z.2).val.Coprime M).card := by
      refine card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
      rw [hM]
      exact ((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a).mul_right
        ((hq.coprime_iff_not_dvd.mpr hnq).symm.pow_right b)
    by_contra h0; have : DT = 0 := by omega
    rw [this, mul_zero] at hUT_eq; omega
  have hr2_dvd_DT : r ^ 2 ∣ DT := by
    have hdvd := card_sq_dvd_proj_diff hMN (isFormallyDual_symm hd)
    change T.card ^ 2 ∣ M * S.card * DT at hdvd
    have hr2T : r ^ 2 ∣ T.card ^ 2 := pow_dvd_pow_of_dvd hrT 2
    have hcop_r2 : (r ^ 2).Coprime (M * S.card) :=
      (hcopMr.symm.pow_left 2).mul_right (hcop_rS.pow_left 2)
    exact hcop_r2.dvd_of_dvd_mul_left (hr2T.trans hdvd)
  obtain ⟨e, he_eq⟩ := hr2_dvd_DT
  have he_pos : 1 ≤ e := by
    by_contra h0; have : e = 0 := by omega
    rw [this, mul_zero] at he_eq; omega
  have hUS_le_p : p * (M.totient * d) ≤ (p - 1) * S.card ^ 2 := by
    rw [← hUS_eq]
    have hsub : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
        ((S ×ˢ S).filter fun z => ¬ p ∣ (z.1 - z.2).val) := by
      intro z hz
      obtain ⟨hzS, hcopz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzS, hp.coprime_iff_not_dvd.mp (hcopz.coprime_dvd_right hpM).symm⟩
    exact (Nat.mul_le_mul_left p (card_le_card hsub)).trans (cauchy_schwarz_mod S hp hpN)
  have hUT_le_p : p * (M.totient * DT) ≤ (p - 1) * T.card ^ 2 := by
    rw [← hUT_eq]
    have hsub : ((T ×ˢ T).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
        ((T ×ˢ T).filter fun z => ¬ p ∣ (z.1 - z.2).val) := by
      intro z hz
      obtain ⟨hzT, hcopz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzT, hp.coprime_iff_not_dvd.mp (hcopz.coprime_dvd_right hpM).symm⟩
    exact (Nat.mul_le_mul_left p (card_le_card hsub)).trans (cauchy_schwarz_mod T hp hpN)
  have hzd : (q - 1) * M * d ≤ q * S.card ^ 2 := by
    have h1 : (p - 1) * ((q - 1) * M * d) ≤ (p - 1) * (q * S.card ^ 2) := by
      calc (p - 1) * ((q - 1) * M * d) = (p * q * M.totient) * d := by rw [hpq_tot]; ring
        _ = q * (p * (M.totient * d)) := by ring
        _ ≤ q * ((p - 1) * S.card ^ 2) := Nat.mul_le_mul_left q hUS_le_p
        _ = (p - 1) * (q * S.card ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.sub_pos_of_lt hp.one_lt)
  have hze : (q - 1) * e * S.card ^ 2 ≤ q * M := by
    have hST2 : S.card ^ 2 * T.card ^ 2 = M ^ 2 * r ^ 2 := by
      calc S.card ^ 2 * T.card ^ 2 = (S.card * T.card) ^ 2 := by ring
        _ = (M * r) ^ 2 := congrArg (· ^ 2) (hST.trans hN)
        _ = M ^ 2 * r ^ 2 := by ring
    have h1 : (p - 1) * M * r ^ 2 * ((q - 1) * e * S.card ^ 2) ≤
        (p - 1) * M * r ^ 2 * (q * M) := by
      calc (p - 1) * M * r ^ 2 * ((q - 1) * e * S.card ^ 2)
          = (p * q * M.totient) * (r ^ 2 * e) * S.card ^ 2 := by rw [hpq_tot]; ring
        _ = q * S.card ^ 2 * (p * (M.totient * DT)) := by rw [he_eq]; ring
        _ ≤ q * S.card ^ 2 * ((p - 1) * T.card ^ 2) := Nat.mul_le_mul_left _ hUT_le_p
        _ = (p - 1) * q * (S.card ^ 2 * T.card ^ 2) := by ring
        _ = (p - 1) * M * r ^ 2 * (q * M) := by rw [hST2]; ring
    exact Nat.le_of_mul_le_mul_left h1
      (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (NeZero.pos M)) (pow_pos hr.pos 2))
  have hzX_lo : (q - 1) * M ≤ q * S.card ^ 2 :=
    (Nat.le_mul_of_pos_right _ hd_pos).trans hzd
  have hzX_hi : (q - 1) * S.card ^ 2 ≤ q * M := by
    calc (q - 1) * S.card ^ 2 ≤ (q - 1) * e * S.card ^ 2 := by
          have : (q - 1) * S.card ^ 2 * 1 ≤ (q - 1) * S.card ^ 2 * e := Nat.mul_le_mul_left _ he_pos
          linarith
      _ ≤ q * M := hze
  have hde_bound : (q - 1) ^ 2 * (d * e) ≤ q ^ 2 := by
    have h1 : M * S.card ^ 2 * ((q - 1) ^ 2 * (d * e)) ≤ M * S.card ^ 2 * q ^ 2 := by
      calc M * S.card ^ 2 * ((q - 1) ^ 2 * (d * e))
          = ((q - 1) * M * d) * ((q - 1) * e * S.card ^ 2) := by ring
        _ ≤ (q * S.card ^ 2) * (q * M) := Nat.mul_le_mul hzd hze
        _ = M * S.card ^ 2 * q ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (NeZero.pos M) (pow_pos hd.1.card_pos 2))
  have hde_cases : (d = 1 ∧ e = 1) ∨ (p = 2 ∧ q = 3 ∧ d * e ≤ 2) := by
    by_cases hq5 : 5 ≤ q
    · left
      have hlt : q ^ 2 < (q - 1) ^ 2 * 2 := by
        have hqm : q - 1 + 1 = q := by omega
        nlinarith only [hq5, hqm]
      have hde1 : d * e ≤ 1 := by
        by_contra hge
        have h2 : (q - 1) ^ 2 * 2 ≤ (q - 1) ^ 2 * (d * e) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hd1 : d = 1 := by
        by_contra hne
        have : 2 * 1 ≤ d * e := Nat.mul_le_mul (by omega) he_pos
        omega
      have he1 : e = 1 := by rw [hd1, one_mul] at hde1; omega
      exact ⟨hd1, he1⟩
    · right
      have hq_ne4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      have hp2 : p = 2 := by have := hp.two_le; have := hq.two_le; omega
      have hq3 : q = 3 := by have := hp.two_le; have := hq.two_le; omega
      rw [hq3] at hde_bound
      norm_num at hde_bound
      exact ⟨hp2, hq3, by omega⟩
  have he_alt : e = 1 ∨ (e = 2 ∧ p = 2 ∧ q = 3) := by
    rcases hde_cases with ⟨_, he1⟩ | ⟨hp2, hq3, hde2⟩
    · exact Or.inl he1
    · have : e ≤ 2 := by
        calc e = 1 * e := (one_mul e).symm
          _ ≤ d * e := Nat.mul_le_mul_right e hd_pos
          _ ≤ 2 := hde2
      have : e = 1 ∨ e = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hp2, hq3⟩
  -- 2) Dichotomy for `S` (`nu S 1 = 0` or `r = 2` with odd `M`-coprime differences) and `2 * M.totient ≤ S.card^2`.
  have hDS_exp := proj_diff_prime_simple hr hcopMr hN hMN horbS
  change d = (r - 1) * nu S 1 + nu S (r : ZMod N) at hDS_exp
  have hS_dich : nu S 1 = 0 ∨
      (r = 2 ∧ ∀ x ∈ S, ∀ y ∈ S, (x - y).val.Coprime M → ¬ 2 ∣ (x - y).val) := by
    by_cases hr2 : r = 2
    · subst hr2
      have hd1 : d = 1 := by
        rcases hde_cases with ⟨hd1, _⟩ | ⟨hp2, _, _⟩
        · exact hd1
        · exact absurd hp2 hpr
      rw [hd1] at hDS_exp
      norm_num at hDS_exp
      by_cases hnu1 : nu S 1 = 0
      · exact Or.inl hnu1
      · right
        have hnu2 : nu S (2 : ZMod N) = 0 := by omega
        refine ⟨rfl, fun x hx y hy hcop h2div => ?_⟩
        have hgcd2 : (x - y).val.gcd N = 2 := by
          have hg : (x - y).val.gcd N = (x - y).val.gcd (M * 2) := congrArg (Nat.gcd _) hN
          rw [hg, Nat.gcd_comm, hcop.symm.gcd_mul_left_cancel 2, Nat.gcd_comm]
          exact Nat.gcd_eq_right h2div
        have hpos : 0 < nu S (x - y) := by
          unfold nu
          exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩
        rw [nu_eq_of_gcd horbS (x - y), hgcd2] at hpos
        simp only [Nat.cast_ofNat] at hpos
        rw [hnu2] at hpos
        omega
    · left
      have hr3 : 3 ≤ r := by have := hr.two_le; omega
      rcases hde_cases with ⟨hd1, _⟩ | ⟨hp2, hq3, hde2⟩
      · rw [hd1] at hDS_exp
        by_contra hne
        have : 2 * 1 ≤ (r - 1) * nu S 1 := Nat.mul_le_mul (by omega) (by omega)
        omega
      · have hr5 : 5 ≤ r := by
          by_contra hlt
          have : r = 4 := by omega
          rw [this] at hr
          exact absurd hr (by decide)
        have hd2 : d ≤ 2 := by
          calc d = d * 1 := (mul_one d).symm
            _ ≤ d * e := Nat.mul_le_mul_left d he_pos
            _ ≤ 2 := hde2
        by_contra hne
        have : 4 * 1 ≤ (r - 1) * nu S 1 := Nat.mul_le_mul (by omega) (by omega)
        omega
  have h2US_le : 2 * ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card ≤ S.card ^ 2 := by
    rcases hS_dich with hnu1 | ⟨hr2, hodd⟩
    · obtain ⟨x0, y0, z0, hax⟩ :=
        axes_of_nu1_zero hp hq hr hpq hpr hqr (by omega) (by omega) hM hN hpN hqN hrN hd.1 hprimS horbS hnu1
      have hU := threeAxes_U_bound hp hq (by omega) (by omega) hM hN hpN hqN hrN hax
      have hsq : (S.card - (S.filter fun x => ZMod.castHom hpN (ZMod p) x = x0 ∧
          ZMod.castHom hqN (ZMod q) x = y0).card) ^ 2 ≤ S.card ^ 2 :=
        Nat.pow_le_pow_left (Nat.sub_le _ _) 2
      exact hU.trans hsq
    · subst hr2
      have hsub : ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
          ((S ×ˢ S).filter fun z => ¬ 2 ∣ (z.1 - z.2).val) := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hxyS, hcop⟩ := mem_filter.mp hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hxyS
        exact mem_filter.mpr ⟨hxyS, hodd x hx y hy hcop⟩
      have hcs := cauchy_schwarz_mod S Nat.prime_two hrN
      have hcs' : 2 * ((S ×ˢ S).filter fun z => ¬ 2 ∣ (z.1 - z.2).val).card ≤ S.card ^ 2 := by simpa using hcs
      exact (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans hcs'
  have hUS_ge_tot : M.totient ≤ ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card := by
    rw [hUS_eq]; exact Nat.le_mul_of_pos_right _ hd_pos
  have h2tot_le : 2 * M.totient ≤ S.card ^ 2 :=
    (Nat.mul_le_mul_left 2 hUS_ge_tot).trans h2US_le
  -- 3) Restrict `(p, q)` to `p = 2` or `(p, q) ∈ {(3, 5), (3, 7)}`.
  have hpq_restr : p = 2 ∨ p = 3 ∧ (q = 5 ∨ q = 7) := by
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hineq : 2 * (p - 1) * (q - 1) ^ 2 ≤ p * q ^ 2 := by
        have h1 : M * (2 * (p - 1) * (q - 1) ^ 2) ≤ M * (p * q ^ 2) := by
          calc M * (2 * (p - 1) * (q - 1) ^ 2)
              = 2 * (q - 1) * ((p - 1) * (q - 1) * M) := by ring
            _ = p * q * (q - 1) * (2 * M.totient) := by rw [← hpq_tot]; ring
            _ ≤ p * q * ((q - 1) * S.card ^ 2) := by
                have := Nat.mul_le_mul_left (p * q * (q - 1)) h2tot_le
                linarith
            _ ≤ p * q * (q * M) := Nat.mul_le_mul_left (p * q) hzX_hi
            _ = M * (p * q ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (NeZero.pos M)
      have hp_eq3 : p = 3 := by
        by_contra hpne3
        have hp5 : 5 ≤ p := by
          by_contra hlt
          have : p = 4 := by omega
          rw [this] at hp
          exact absurd hp (by decide)
        have hq7 : 7 ≤ q := by
          by_contra hlt
          have : q = 6 := by omega
          rw [this] at hq
          exact absurd hq (by decide)
        have h1 : 4 * p ≤ 5 * (p - 1) := by omega
        have h2 : 6 * q ≤ 7 * (q - 1) := by omega
        have h3 : 36 * q ^ 2 ≤ 49 * (q - 1) ^ 2 := by
          have h2sq := Nat.pow_le_pow_left h2 2
          calc 36 * q ^ 2 = (6 * q) ^ 2 := by ring
            _ ≤ (7 * (q - 1)) ^ 2 := h2sq
            _ = 49 * (q - 1) ^ 2 := by ring
        have h4 : 144 * (p * q ^ 2) ≤ 245 * ((p - 1) * (q - 1) ^ 2) := by
          have hmul := Nat.mul_le_mul h1 h3
          linarith only [hmul]
        have hpos : 0 < p * q ^ 2 := Nat.mul_pos hp.pos (pow_pos hq.pos 2)
        linarith only [h4, hineq, hpos]
      subst hp_eq3
      refine ⟨rfl, ?_⟩
      have hqm : q - 1 + 1 = q := by have := hq.two_le; omega
      have hq_lt8 : q < 8 := by
        by_contra hge
        have hq8 : 8 ≤ q := by omega
        nlinarith only [hineq, hqm, hq8]
      have hq_cases : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl
      · exact absurd hq (by decide)
      · exact Or.inl rfl
      · exact absurd hq (by decide)
      · exact Or.inr rfl
  -- 4) Uniformity of `nu T 1` and `nu T r`: prove `nu T 1 = r * e ∧ nu T r = r * e`.
  obtain ⟨h, hh⟩ := hr_dvd_nuT 1
  obtain ⟨j, hj⟩ := hr_dvd_nuT (r : ZMod N)
  have hDT_exp := proj_diff_prime_simple hr hcopMr hN hMN horbT
  change DT = (r - 1) * nu T 1 + nu T (r : ZMod N) at hDT_exp
  have hlin : (r - 1) * h + j = r * e := by
    rw [he_eq, hh, hj] at hDT_exp
    have h1 : r * ((r - 1) * h + j) = r * (r * e) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hr.pos h1
  have hh_pos : 1 ≤ h := by
    by_contra h0
    have hh0 : h = 0 := by omega
    have hnuT1_0 : nu T 1 = 0 := by rw [hh, hh0, mul_zero]
    have hun : ∀ y : ZMod N, y.val.gcd N = 1 → nu T y = 0 := by
      intro y hg; rw [nu_eq_of_gcd horbT y, hg, Nat.cast_one, hnuT1_0]
    have hgain := gain_at_prime_simple hr hcopMr hN (isFormallyDual_symm hd) hun
    have hr3 : r ^ 3 ∣ nu T (r : ZMod N) := by
      have hr3_L : r ^ 3 ∣ T.card * r ^ 2 := by
        obtain ⟨k, hk⟩ := hrT
        exact ⟨k, by rw [hk]; ring⟩
      exact (hcop_rS.pow_left 3 |>.pow_right 2).dvd_of_dvd_mul_left (hr3_L.trans hgain)
    rw [hnuT1_0, mul_zero, zero_add, he_eq] at hDT_exp
    rw [← hDT_exp] at hr3
    have hr_dvd_e : r ∣ e := by
      have h1 : r ^ 2 * r ∣ r ^ 2 * e := by simpa [pow_succ] using hr3
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hr.ne_zero)).mp h1
    have hr_le_e : r ≤ e := Nat.le_of_dvd he_pos hr_dvd_e
    rcases he_alt with rfl | ⟨rfl, hp2, _⟩
    · have := hr.two_le; omega
    · subst hp2; have := hr.two_le; omega
  have hhj_eq : h = e ∧ j = e := by
    rcases he_alt with he1 | ⟨he2, hp2, hq3⟩
    · subst he1
      by_cases hh1 : h = 1
      · exact ⟨hh1, by have := hr.two_le; rw [hh1, mul_one] at hlin; omega⟩
      · exfalso
        have hh2 : 2 ≤ h := by omega
        have hr_eq2 : r = 2 := by
          have : (r - 1) * 2 ≤ (r - 1) * h := Nat.mul_le_mul_left _ hh2
          have := hr.two_le; omega
        subst hr_eq2
        have hj0 : j = 0 := by omega
        have hnuT2_0 : nu T (2 : ZMod N) = 0 := by simpa [hj0] using hj
        have hsubT : ((T ×ˢ T).filter fun z => (z.1 - z.2).val.Coprime M) ⊆
            ((T ×ˢ T).filter fun z => ¬ 2 ∣ (z.1 - z.2).val) := by
          intro ⟨x, y⟩ hxy
          obtain ⟨hxyT, hcop⟩ := mem_filter.mp hxy
          refine mem_filter.mpr ⟨hxyT, fun h2div => ?_⟩
          have hgcd2 : (x - y).val.gcd N = 2 := by
            have hg : (x - y).val.gcd N = (x - y).val.gcd (M * 2) := congrArg (Nat.gcd _) hN
            rw [hg, Nat.gcd_comm, hcop.symm.gcd_mul_left_cancel 2, Nat.gcd_comm]
            exact Nat.gcd_eq_right h2div
          have hpos : 0 < nu T (x - y) := by
            unfold nu
            exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨hxyT, rfl⟩⟩
          rw [nu_eq_of_gcd horbT (x - y), hgcd2] at hpos
          simp only [Nat.cast_ofNat] at hpos
          rw [hnuT2_0] at hpos
          omega
        have h2UT : 2 * (M.totient * 4) ≤ T.card ^ 2 := by
          have hcs := cauchy_schwarz_mod T Nat.prime_two hrN
          have hcs' : 2 * ((T ×ˢ T).filter fun z => ¬ 2 ∣ (z.1 - z.2).val).card ≤ T.card ^ 2 := by simpa using hcs
          have h1 := (Nat.mul_le_mul_left 2 (card_le_card hsubT)).trans hcs'
          rw [hUT_eq, he_eq] at h1
          simpa using h1
        have h2tot_M : 2 * M.totient ≤ M := by
          have hST2 : S.card ^ 2 * T.card ^ 2 = M ^ 2 * 4 := by
            calc S.card ^ 2 * T.card ^ 2 = (S.card * T.card) ^ 2 := by ring
              _ = (M * 2) ^ 2 := congrArg (· ^ 2) (hST.trans hN)
              _ = M ^ 2 * 4 := by ring
          have hsq : (2 * M.totient) ^ 2 * 4 ≤ M ^ 2 * 4 := by
            calc (2 * M.totient) ^ 2 * 4 = (2 * M.totient) * (2 * (M.totient * 4)) := by ring
              _ ≤ S.card ^ 2 * T.card ^ 2 := Nat.mul_le_mul h2tot_le h2UT
              _ = M ^ 2 * 4 := hST2
          have hsq' : (2 * M.totient) ^ 2 ≤ M ^ 2 := Nat.le_of_mul_le_mul_right hsq (by decide)
          nlinarith only [hsq']
        have hpq_le : 2 * (p - 1) * (q - 1) ≤ p * q := by
          have h1 : M * (2 * (p - 1) * (q - 1)) ≤ M * (p * q) := by
            calc M * (2 * (p - 1) * (q - 1)) = 2 * ((p - 1) * (q - 1) * M) := by ring
              _ = 2 * (p * q * M.totient) := by rw [← hpq_tot]
              _ = p * q * (2 * M.totient) := by ring
              _ ≤ p * q * M := Nat.mul_le_mul_left _ h2tot_M
              _ = M * (p * q) := by ring
          exact Nat.le_of_mul_le_mul_left h1 (NeZero.pos M)
        rcases hpq_restr with hp2 | ⟨hp3, hq5 | hq7⟩
        · exact hpr hp2
        · rw [hp3, hq5] at hpq_le; omega
        · rw [hp3, hq7] at hpq_le; omega
    · subst he2 hp2 hq3
      have hr5 : 5 ≤ r := by
        have := hr.two_le
        by_contra hlt
        have : r = 4 := by omega
        rw [this] at hr
        exact absurd hr (by decide)
      have hh_le2 : h ≤ 2 := by
        by_contra hgt
        have : (r - 1) * 3 ≤ (r - 1) * h := Nat.mul_le_mul_left _ (by omega)
        omega
      by_cases hh2 : h = 2
      · exact ⟨hh2, by rw [hh2] at hlin; omega⟩
      · exfalso
        have hh1 : h = 1 := by omega
        have hj_eq : j = r + 1 := by rw [hh1, mul_one] at hlin; omega
        have hd1 : d = 1 := by
          rcases hde_cases with ⟨hd1, _⟩ | ⟨_, _, hde2⟩
          · exact hd1
          · omega
        have hnu1_0 : nu S 1 = 0 := by
          rcases hS_dich with h0 | ⟨hr2, _⟩
          · exact h0
          · omega
        have h3tot : 3 * M.totient = M := by
          have := hpq_tot; norm_num at this; linarith
        exact kill_e2_h1 hr hpr hqr hr5 ha hb hM hN hd hprimS hST horbS horbT (hdiv (r : ZMod N))
          (by rw [hj, hj_eq]) hnu1_0 (by rw [hUS_eq, hd1, mul_one]) h3tot
          (by simpa using hzX_lo) (by simpa using hze)
  -- 5) Assemble uniform Fourier energy `C` on all `M`-coprime frequencies in `ZMod N` and `(ZMod M)ˣ`.
  obtain ⟨C, hC⟩ := hdiv 1
  have hnuT1_eq : nu T 1 = r * e := by rw [hh, hhj_eq.1]
  have hnuTr_eq : nu T (r : ZMod N) = r * e := by rw [hj, hhj_eq.2]
  have hCM : C * M = e * S.card ^ 3 := by
    have h1 : r * (C * M) = r * (e * S.card ^ 3) := by
      calc r * (C * M) = C * (M * r) := by ring
        _ = C * (S.card * T.card) := congrArg (C * ·) (hN.symm.trans hST.symm)
        _ = S.card * (T.card * C) := by ring
        _ = S.card * (S.card ^ 2 * nu T 1) := by rw [← hC]
        _ = r * (e * S.card ^ 3) := by rw [hnuT1_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left hr.pos h1
  have hfour_N : ∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖ ^ 2 = (C : ℝ) := by
    intro y hcop
    have hnu_y : nu T y = nu T 1 := by
      rw [nu_eq_of_gcd horbT y]
      have hg : y.val.gcd N = y.val.gcd r := by
        have hg1 : y.val.gcd N = y.val.gcd (M * r) := congrArg (Nat.gcd _) hN
        rw [hg1, Nat.gcd_comm, hcop.symm.gcd_mul_left_cancel r, Nat.gcd_comm]
      rw [hg]
      by_cases hry : r ∣ y.val
      · rw [Nat.gcd_eq_right hry, hnuTr_eq, hnuT1_eq]
      · rw [(hr.coprime_iff_not_dvd.mpr hry).symm.gcd_eq_one, Nat.cast_one]
    have hda := hd.2.2 y
    have hC_R : (S.card : ℝ) ^ 2 * (nu T 1 : ℝ) = (T.card : ℝ) * (C : ℝ) := by exact_mod_cast hC
    rw [hnu_y] at hda
    rw [hC_R] at hda
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hd.2.1.card_pos
    exact mul_left_cancel₀ hTpos.ne' hda
  have hfour_M : ∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val : ZMod M)‖ ^ 2 = (C : ℝ) := by
    intro u
    have hNM : N / M = r := by rw [hN, Nat.mul_div_cancel_left _ (NeZero.pos M)]
    let y : ZMod N := ((r * (u : ZMod M).val : ℕ) : ZMod N)
    have hsum_eq : ∑ x ∈ S, chi M ↑u (x.val : ZMod M) = ∑ x ∈ S, chi N y x := by
      refine sum_congr rfl fun x _ => ?_
      have hx : ZMod.castHom hMN (ZMod M) x = (x.val : ZMod M) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
      rw [← hx, ← wave hMN (u : ZMod M) x, hNM]
    rw [hsum_eq]
    apply hfour_N y
    have hval : y.val = (r * (u : ZMod M).val) % N := by dsimp [y]; rw [ZMod.val_natCast]
    have hu_cop : (u : ZMod M).val.Coprime M :=
      (ZMod.isUnit_iff_coprime _ M).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    have hcop_prod : (r * (u : ZMod M).val).Coprime M := hcopMr.symm.mul_left hu_cop
    have hmod_M : (r * (u : ZMod M).val) % N % M = (r * (u : ZMod M).val) % M :=
      Nat.mod_mod_of_dvd _ hMN
    rw [Nat.Coprime, hval, Nat.gcd_comm, Nat.gcd_rec, hmod_M, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop_prod
  exact ⟨C, e, he_pos, he_alt, hCM, hzX_lo, hzX_hi, h2tot_le, hpq_restr, hfour_N, hfour_M,
    hS_dich, hUS_ge_tot⟩

/-- Lifting geometry for `LinearOrder.md` (§2 and §6): constructs `E ⊆ S` containing the selected
mod-`D` class with either mod-`M` injectivity of the single class or constant mod-`r` residues on
all excluded occupied classes, together with the quadratic `U_M(S)` bounds. -/
theorem geometry :
    ∀ (N M p q r a b : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p < q → p ≠ r → q ≠ r →
    4 ≤ a → 4 ≤ b → M = p ^ a * q ^ b → N = M * r →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card * T.card = N → ¬ r ∣ S.card →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u * z) = nu X z) →
    (∀ y : ZMod N, T.card ∣ S.card ^ 2 * nu T y) →
    (nu S 1 = 0 ∨ (r = 2 ∧ ∀ x ∈ S, ∀ y ∈ S, (x - y).val.Coprime M → ¬ 2 ∣ (x - y).val)) →
    ∀ D c : ℕ, (D = p ∨ (p = 2 ∧ q = 3 ∧ M = 24 * D)) → c < D →
    ∃ E : Finset (ZMod N), E ⊆ S ∧ (∀ x ∈ S, x.val % D = c → x ∈ E) ∧
      (((∀ x ∈ E, x.val % D = c) ∧ (∀ x ∈ E, ∀ y ∈ E, x.val % M = y.val % M → x = y)) ∨
        (∀ i : ℕ, (∃ x ∈ S, x.val % D = i) →
          (∀ x ∈ S, x.val % D = i → x ∈ E) ∨
          (i ≠ c ∧ ∃ b0 : ℕ, ∀ x ∈ S, x.val % D = i → x ∉ E ∧ x.val % r = b0))) ∧
      (let U := ((S ×ˢ S).filter fun z => (z.1 - z.2).val.Coprime M).card
       (D = p → E.card ^ 2 + U ≤ S.card ^ 2 ∧ (p = 2 → U ≤ 2 * E.card * (S.card - E.card))) ∧
       (p = 2 → q = 3 → M = 24 * D →
         2 * U ≤ (S.card - E.card) ^ 2 ∨
         ((∀ x ∈ E, x.val % D = c) ∧ (∀ x ∈ E, ∀ y ∈ E, x.val % M = y.val % M → x = y)))) := by
  intro N M p q r a b _ _ hp hq hr hpq hpr hqr ha hb hM hN S T hd hprimS _ _ _ horb _ hS_dich D c hD_alt hc
  have horbS : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y := horb S (by simp)
  have hMN : M ∣ N := ⟨r, hN⟩
  have hpM : p ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqM : q ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hpN : p ∣ N := hpM.trans hMN
  have hqN : q ∣ N := hqM.trans hMN
  have hrN : r ∣ N := ⟨M, hN.trans (mul_comm _ _)⟩
  let fp := ZMod.castHom hpN (ZMod p)
  let fq := ZMod.castHom hqN (ZMod q)
  let fr := ZMod.castHom hrN (ZMod r)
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
    have hax_ex : ∃ zP zQ : ZMod r, ThreeAxes hpN hqN hrN S (fp a0) (fq a0) zP zQ := by
      rcases hS_dich with hnu1 | ⟨hr2, hodd⟩
      · obtain ⟨x0, y0, z0, hax⟩ :=
          axes_of_nu1_zero hp hq hr hpq hpr hqr (by omega) (by omega) hM hN hpN hqN hrN hd.1 hprimS horbS hnu1
        have hcopMr : M.Coprime r := by
          rw [hM]
          exact (((Nat.coprime_primes hp hr).mpr hpr).pow_left a).mul_left
            (((Nat.coprime_primes hq hr).mpr hqr).pow_left b)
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
          have hsubr : r ∣ (a0 - b0).val := by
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
        exact ⟨z0, z0, hax⟩
      · subst hr2
        exact axes_of_duplicate_r2 hp hq hpq hpr hqr (by omega) (by omega) hM hN hpN hqN hrN
          hd.1 hprimS hodd ha0S hb0S hne_ab hmod_ab
    obtain ⟨zP, zQ, hax⟩ := hax_ex
    have hfr_val : ∀ x : ZMod N, ∀ z : ZMod r, fr x = z → x.val % r = z.val := by
      intro x z hxz
      have : NeZero r := ⟨hr.ne_zero⟩
      have hcast : (x.val : ZMod r) = z := by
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

end MainTheorems

end LinearGeom


open Finset
namespace LinearGeom

private lemma factorization_paqbr {N a b p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N = p ^ a * q ^ b * r) :
    N.factorization p = a ∧ N.factorization q = b ∧ N.factorization r = 1 := by
  have hfac : ∀ π : ℕ, N.factorization π =
      (if p = π then a else 0) + (if q = π then b else 0) + (if r = π then 1 else 0) := by
    intro π
    rw [hN, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
        hr.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
    simp only [Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
      hr.factorization, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac p]; simp [hpq.symm, hpr.symm]
  · rw [hfac q]; simp [hpq, hqr.symm]
  · rw [hfac r]; simp [hpr, hqr]

private lemma factor_paqbr {N a b p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N = p ^ a * q ^ b * r) (hst : s * t = N) (hs_pos : 0 < s) (ht_pos : 0 < t) :
    ∃ sa sb sr ta tb tr : ℕ,
      sa + ta = a ∧ sb + tb = b ∧ sr + tr = 1 ∧
      s = p ^ sa * q ^ sb * r ^ sr ∧ t = p ^ ta * q ^ tb * r ^ tr := by
  have hfacN := factorization_paqbr hp hq hr hpq hpr hqr hN
  have hsub : ∀ X : ℕ, X ∣ N → X.primeFactors ⊆ ({p, q, r} : Finset ℕ) := by
    intro X hXN π hπ
    rw [Nat.mem_primeFactors] at hπ
    have hπN : π ∣ p ^ a * q ^ b * r := hN ▸ hπ.2.1.trans hXN
    rcases hπ.1.dvd_mul.mp hπN with h1 | h3
    · rcases hπ.1.dvd_mul.mp h1 with h2 | h4
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hp).mp (hπ.1.dvd_of_dvd_pow h2); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hq).mp (hπ.1.dvd_of_dvd_pow h4); simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hr).mp h3; simp [this]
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


private lemma balanced {a b i j q r k s t C : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qr : 2 ≠ r) (ha : 4 ≤ a) (big : 5 ≤ q) (large : 2^(a-1) ≤ q+1)
    (le : i ≤ a) (es : s=2^i*q^j) (et : t=2^(a-i)*q^k*r)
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
            ((Nat.coprime_primes p hr).mpr qr))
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


open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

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


theorem small_q {N M q r a b C : ℕ} [NeZero N] [NeZero M]
    (hq : q.Prime) (hr : r.Prime) (pr : 2 ≠ r) (qr : q ≠ r)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (big : 5 ≤ q) (em : M=2^a*q^b) (en : N=M*r)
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
  have rn : r ∣ N := by rw [en]; exact dvd_mul_left _ _
  obtain ⟨i,j,v,l,k,w,u1,u2,u3,es,et⟩ :=
    factor_paqbr hp hq hr pq pr qr (en.trans (congrArg (·*r) em)) card pos hd.2.1.card_pos
  have vz : v=0 := by
    by_contra n
    exact nd (by rw [es];exact dvd_mul_of_dvd_right (dvd_pow_self _ n) _)
  rw [vz,pow_zero,mul_one] at es
  rw [show w=1 by omega,pow_one,show l=a-i by omega] at et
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

end LinearGeom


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
    ∀ (N M p q r a b : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → M=p^a*q^b → N=M*r →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    ∃ (C : ℕ) (E : Finset (ZMod N)), S.card^3 ≤ C*M ∧ (q-1)*M ≤ q*S.card^2 ∧
      (q-1)*S.card^2 ≤ q*M ∧ 2*M.totient ≤ S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧ E⊆S ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ E, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      ((∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y) ∨
        (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ E, chi N y x‖^2=(C:ℝ))) ∧
      (5≤q → E.card^2+M.totient ≤ S.card^2 ∧ (p=2 → M.totient ≤ 2*E.card*(S.card-E.card))) ∧
      (q=3 → 2*M.totient ≤ (S.card-E.card)^2 ∨
        ∃ D c : ℕ, M=24*D ∧ 0<D ∧ (∀ x∈E, x.val%D=c) ∧ (∀ x∈E, ∀ y∈E, x.val%M=y.val%M → x=y)) := by
  intro N M p q r a b _ _ hp hq hr pq pr qr ha hb em en S T hd ps pt card nd inv dv
  obtain ⟨C,e,ep,alt,ce,lo,hi,low,casesP,ambient,proj,kind,mass⟩ :=
    LinearGeom.magnitudes N M p q r a b hp hq hr pq pr qr ha hb em en S T
      hd ps pt card nd inv dv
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
      have n : x∣M*r := by rw [←en,←card];exact dvd_mul_of_dvd_left h _
      exact (hx.dvd_mul.mp n).resolve_right (fun k =>
        nd (((Nat.prime_dvd_prime_iff_eq hx hr).mp k) ▸ h))
  have two : p=2 → 5≤q → q+1 < 2^(a-1) := by
    intro eq big
    subst p
    have zero := kind.resolve_right (fun h => pr h.1.symm)
    have one : e=1 := alt.resolve_right (by omega)
    rw [one,one_mul] at ce
    exact LinearGeom.small_q hq hr pr qr ha hb big em en S T hd ps card nd
      (inv S (by simp)) lo hi ce zero mass
  obtain ⟨L,D,ed,lp,dp,rad,four,power,which⟩ :=
    choose_modulus hp hq pq ha hb em casesP two
  obtain ⟨c,cd,drop⟩ := LinearLocal.solve N M L D C cp ed lp dp rad four
    (fun x hx d => power x hx (pres x hx d)) S proj
  have pick : D=p ∨ (p=2 ∧ q=3 ∧ M=24*D) := which.imp_left And.left
  obtain ⟨E,sub,incl,cells,qbounds⟩ :=
    LinearGeom.geometry N M p q r a b hp hq hr pq pr qr ha hb em en S T hd ps pt
      card nd inv dv kind D c pick cd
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
      have co : M.Coprime r := by
        rw [em]
        exact (((Nat.coprime_primes hp hr).mpr pr).pow_left a).mul_left
          (((Nat.coprime_primes hq hr).mpr qr).pow_left b)
      have dm : D ∣ M := by rw [ed];exact dvd_mul_left _ _
      intro y hy
      rw [LinearLocal.transfer N M D C r en co dm S proj ambient c cd drop E sub fiber y hy,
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

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := LinearConclusion.solve
