import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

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

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := PrimePowerNorm.norm_dvd
