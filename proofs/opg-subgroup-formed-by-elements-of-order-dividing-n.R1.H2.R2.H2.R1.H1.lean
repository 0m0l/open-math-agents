import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @zepedroc

open Subgroup QuotientGroup
open MulAction
open scoped Nat

namespace HallCoset

/- The orbit argument specializes the indexed-group proof of Brusyanskaya,
   Klyachko and Vasil'ev (arXiv:1806.08870), including its use of Brauer's lemma. -/

variable {G : Type} [Group G]

private theorem pow_difference_mem {U : Subgroup G} {x u : G} (hu : u ∈ U)
    (hconj : ∀ v ∈ U, x⁻¹ * v * x ∈ U) (i : ℕ) :
    (x ^ i)⁻¹ * (x * u) ^ i ∈ U := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' x, pow_succ (x * u), mul_inv_rev]
    convert U.mul_mem (hconj _ ih) hu using 1
    group

/-- The prime-power case of Brauer's lemma for an element killed by `n`. -/
private theorem mul_pow_eq_one {U : Subgroup G} [Finite U] {p a n : ℕ} (hp : p.Prime)
    (hU : Nat.card U = p ^ a) (hn : p ^ a ∣ n) {x u : G} (hx : x ^ n = 1)
    (hu : u ∈ U) (hconj : ∀ v ∈ U, x⁻¹ * v * x ∈ U) : (x * u) ^ n = 1 := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let f (i : Fin (p ^ a + 1)) : U := ⟨_, pow_difference_mem hu hconj i⟩
  have hlt : Fintype.card U < Fintype.card (Fin (p ^ a + 1)) := by
    rw [← Nat.card_eq_fintype_card, hU, Fintype.card_fin]
    omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  -- A repeated value gives a positive period of length at most `|U|`.
  have period (i j : Fin (p ^ a + 1)) (hij : i < j) (he : f i = f j) :
      ∃ l : ℕ, 0 < l ∧ l ≤ p ^ a ∧ x ^ l = (x * u) ^ l := by
    refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    have h := congrArg Subtype.val he
    change (x ^ i.val)⁻¹ * (x * u) ^ i.val = (x ^ j.val)⁻¹ * (x * u) ^ j.val at h
    conv at h => rhs; rw [show j.val = (j.val - i.val) + i.val by omega, pow_add, pow_add, mul_inv_rev]
    have hh := congrArg (fun v => x ^ i.val * v * ((x * u) ^ i.val)⁻¹) h
    have hh' : 1 = (x ^ (j.val - i.val))⁻¹ * (x * u) ^ (j.val - i.val) := by
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left, inv_mul_cancel] using hh
    exact inv_mul_eq_one.mp hh'.symm
  obtain ⟨l, hl, hle, hperiod⟩ := (lt_or_gt_of_ne hne).elim
    (fun h => period i j h heq) (fun h => period j i h heq.symm)
  let m := ordCompl[p] l
  -- The p-part of the period divides n, so the remaining factor is coprime to p.
  have hpd : ordProj[p] l ∣ p ^ a := by
    apply pow_dvd_pow
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp ((Nat.ordProj_le p hl.ne').trans hle)
  have hd : l ∣ n * m := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self l p]
    exact Nat.mul_dvd_mul_right (hpd.trans hn) m
  have hz : (x * u) ^ n ∈ U := by simpa [hx] using pow_difference_mem hu hconj n
  have hz_p : ((x * u) ^ n) ^ (p ^ a) = 1 := by
    have h : (⟨_, hz⟩ : U) ^ Nat.card U = 1 := pow_card_eq_one'
    exact hU ▸ congrArg (fun v : U => (v : G)) h
  have hz_m : ((x * u) ^ n) ^ m = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [← pow_mul, hk, pow_mul, ← hperiod, ← pow_mul, ← hk, pow_mul, hx, one_pow]
  have hc : (p ^ a).Coprime m := (Nat.coprime_ordCompl hp hl.ne').pow_left a
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_p) (orderOf_dvd_of_pow_eq_one hz_m)
  rw [hc.gcd_eq_one] at ho
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)

/-- Record the successive left cosets of the powers of an element. -/
private def tail (H : Subgroup G) (x : G) : ℕ → G ⧸ H := fun i => (x ^ i : G)

private theorem tail_eq_iff (H : Subgroup G) (x z : G) :
    tail H x = tail H z ↔ ∀ i : ℕ, (x ^ i)⁻¹ * z ^ i ∈ H := by
  rw [funext_iff]
  exact forall_congr' fun _ => QuotientGroup.eq

private theorem tail_conj (H : Subgroup G) (h : H) (x : G) :
    tail H (MulAut.conj (h : G) x) = h • tail H x := by
  funext i
  change ((MulAut.conj (h : G) x ^ i : G) : G ⧸ H) = _
  rw [← map_pow, MulAut.conj_apply]
  change QuotientGroup.mk ((h : G) * x ^ i * (h : G)⁻¹) = QuotientGroup.mk ((h : G) * x ^ i)
  exact QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property)

private def tailSubgroup (H : Subgroup G) (x : G) : Subgroup G :=
  (stabilizer H (tail H x)).map H.subtype

private theorem mem_tailSubgroup (H : Subgroup G) (x v : G) :
    v ∈ tailSubgroup H x ↔ ∀ i : ℕ, (x ^ i)⁻¹ * v * x ^ i ∈ H := by
  have st (h : H) : h ∈ stabilizer H (tail H x) ↔
      ∀ i : ℕ, (x ^ i)⁻¹ * (h : G) * x ^ i ∈ H := by
    rw [mem_stabilizer_iff, eq_comm, funext_iff]
    refine forall_congr' fun i => ?_
    change ((x ^ i : G) : G ⧸ H) = ((h : G) * x ^ i : G) ↔ _
    rw [QuotientGroup.eq, mul_assoc]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (st h).mp hh
  · intro hv
    have h : v ∈ H := by simpa using hv 0
    exact ⟨⟨v, h⟩, (st ⟨v, h⟩).mpr hv, rfl⟩

private theorem tailSubgroup_le (H : Subgroup G) (x : G) : tailSubgroup H x ≤ H := by
  intro v hv
  simpa using (mem_tailSubgroup H x v).mp hv 0

private theorem tailSubgroup_conj (H : Subgroup G) (x v : G) (hv : v ∈ tailSubgroup H x) :
    x⁻¹ * v * x ∈ tailSubgroup H x := by
  rw [mem_tailSubgroup] at hv ⊢
  intro i
  convert hv (i + 1) using 1
  rw [pow_succ' x, mul_inv_rev]
  group

private theorem tail_mul_iff (H : Subgroup G) (x u : G) :
    tail H x = tail H (x * u) ↔ u ∈ tailSubgroup H x := by
  rw [tail_eq_iff, mem_tailSubgroup]
  constructor
  · intro h i
    have hm := H.mul_mem (h (i + 1)) (H.inv_mem (h i))
    convert hm using 1
    rw [pow_succ' x, pow_succ' (x * u), mul_inv_rev, mul_inv_rev]
    group
  · intro hu i
    exact tailSubgroup_le H x (pow_difference_mem ((mem_tailSubgroup H x u).mpr hu)
      (tailSubgroup_conj H x) i)

private abbrev Roots (K : Subgroup G) [K.Normal] (n : ℕ) (y : G ⧸ K) :=
  {x : G // x ^ n = 1 ∧ mk' K x = y}

private theorem root_conj {K H : Subgroup G} [K.Normal] (hHK : H ≤ K)
    {n : ℕ} {y : G ⧸ K} (h : H) (x : Roots K n y) :
    MulAut.conj (h : G) x.val ^ n = 1 ∧ mk' K (MulAut.conj (h : G) x.val) = y := by
  have hh : mk' K (h : G) = 1 := (eq_one_iff _).mpr (hHK h.property)
  exact ⟨by rw [← map_pow, x.property.1, map_one],
    by rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hh, x.property.2, one_mul, inv_one,
      mul_one]⟩

private def tails {K H : Subgroup G} [K.Normal] (hHK : H ≤ K)
    (n : ℕ) (y : G ⧸ K) : SubMulAction H (ℕ → G ⧸ H) where
  carrier := Set.range fun x : Roots K n y => tail H x.val
  smul_mem' h _ := by
    rintro ⟨x, rfl⟩
    exact ⟨⟨_, root_conj hHK h x⟩, tail_conj H h x.val⟩

variable [Finite G]

private theorem card_tail_fiber {K H : Subgroup G} [K.Normal] (hHK : H ≤ K)
    {p a n : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ a) (hn : p ^ a ∣ n)
    {y : G ⧸ K} (x : Roots K n y) :
    Nat.card {z : Roots K n y // tail H z.val = tail H x.val} =
      Nat.card (stabilizer H (tail H x.val)) := by
  let U := tailSubgroup H x.val
  let e : stabilizer H (tail H x.val) ≃* U :=
    Subgroup.equivMapOfInjective _ H.subtype Subtype.val_injective
  have hcard : Nat.card U ∣ p ^ a := hH ▸ (Nat.card_congr e.toEquiv).symm ▸
    (stabilizer H (tail H x.val)).card_subgroup_dvd_card
  obtain ⟨b, _, hU⟩ := (Nat.dvd_prime_pow hp).mp hcard
  have htail (u : U) : tail H (x.val * (u : G)) = tail H x.val :=
    ((tail_mul_iff H x.val u.val).mpr u.property).symm
  have hr (u : U) : (x.val * (u : G)) ^ n = 1 ∧ mk' K (x.val * (u : G)) = y := by
    refine ⟨mul_pow_eq_one hp hU (hU ▸ hcard.trans hn) x.property.1 u.property
      (tailSubgroup_conj H x.val), ?_⟩
    have hu : mk' K (u : G) = 1 := (eq_one_iff _).mpr (hHK (tailSubgroup_le H x.val u.property))
    rw [map_mul, hu, mul_one, x.property.2]
  rw [Nat.card_congr e.toEquiv]
  exact Nat.card_congr (Equiv.ofBijective (fun u : U => ⟨⟨_, hr u⟩, htail u⟩ :
    U → {z : Roots K n y // tail H z.val = tail H x.val}) (by
      constructor
      · intro u v h
        apply Subtype.ext
        exact mul_left_cancel (congrArg (fun z => z.val.val) h)
      · intro z
        have hprod : x.val * (x.val⁻¹ * z.val.val) = z.val.val := by simp
        have hm : x.val⁻¹ * z.val.val ∈ U := (tail_mul_iff H _ _).mp (by rw [hprod, z.property])
        refine ⟨⟨_, hm⟩, ?_⟩
        exact Subtype.ext (Subtype.ext hprod))).symm

/-- Each orbit of tails accounts for exactly `|H|` roots in the chosen coset. -/
private theorem subgroup_card_dvd {K H : Subgroup G} [K.Normal] (hHK : H ≤ K)
    {p a n : ℕ} (hp : p.Prime) (hH : Nat.card H = p ^ a) (hn : p ^ a ∣ n)
    (y : G ⧸ K) : Nat.card H ∣ Nat.card (Roots K n y) := by
  classical
  let T := tails hHK n y
  let : MulAction H T := SubMulAction.mulAction T
  let f (x : Roots K n y) : T := ⟨tail H x.val, ⟨x, rfl⟩⟩
  have f_surj : Function.Surjective f := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let : Finite T := Finite.of_surjective f f_surj
  let : Fintype T := Fintype.ofFinite T
  let Ω := orbitRel.Quotient H T
  let : Fintype Ω := Fintype.ofFinite Ω
  have fiber (t : T) : Nat.card {z : Roots K n y // f z = t} = Nat.card (stabilizer H t) := by
    obtain ⟨x, rfl⟩ := f_surj t
    have hf : Nat.card {z : Roots K n y // f z = f x} =
        Nat.card {z : Roots K n y // tail H z.val = tail H x.val} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
    rw [hf, card_tail_fiber hHK hp hH hn x]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun h => ?_
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    exact ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩
  have total : Nat.card (Roots K n y) = ∑ t : T, Nat.card (stabilizer H t) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    exact Finset.sum_congr rfl fun t _ => fiber t
  rw [total, ← Equiv.sum_comp (selfEquivSigmaOrbits' H T).symm]
  rw [Fintype.sum_sigma]
  apply Finset.dvd_sum
  intro o _
  change Nat.card H ∣ ∑ t : (o : Ω).orbit, Nat.card (stabilizer H (t : T))
  have he (t : (o : Ω).orbit) : Nat.card (stabilizer H (t : T)) =
      Nat.card (stabilizer H o.out) := by
    apply Nat.card_congr
    apply MulEquiv.toEquiv
    apply stabilizerEquivStabilizerOfOrbitRel
    exact Quotient.exact ((orbitRel.Quotient.mem_orbit.mp t.property).trans o.out_eq'.symm)
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (Equiv.setCongr (orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq')),
    ← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup H o.out)]

end HallCoset

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1.H1 := by
  classical
  intro G _ _ K _ n y _ hy
  have hd : n.gcd (Nat.card K) ∣ Nat.card (HallCoset.Roots K n y) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpa
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨J, hJ⟩ := Sylow.exists_subgroup_card_pow_prime p (hpa.trans (Nat.gcd_dvd_right ..))
    let H := J.map K.subtype
    have hHK : H ≤ K := by
      rintro _ ⟨j, _, rfl⟩
      exact j.property
    have hH : Nat.card H = p ^ a :=
      (Nat.card_congr (J.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hJ
    rw [← hH]
    exact HallCoset.subgroup_card_dvd hHK hp hH (hpa.trans (Nat.gcd_dvd_left ..)) y
  let : Nonempty (HallCoset.Roots K n y) := ⟨⟨hy.choose, hy.choose_spec⟩⟩
  exact Nat.le_of_dvd (Nat.card_pos (α := HallCoset.Roots K n y)) hd
