import OMAStatements.S_mo_53996
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

open scoped DirectSum

private lemma card_hom_zmod_of_dvd {m N : ℕ} [NeZero m] [NeZero N] (hdvd : m ∣ N) :
    Nat.card (ZMod m →+ ZMod N) = m := by
  have hm_pos : 0 < m := NeZero.pos m
  let q : ℕ := N / m
  have hmq : m * q = N := Nat.mul_div_cancel' hdvd
  let e : (ZMod m →+ ZMod N) ≃ {y : ZMod N // m • y = 0} :=
    { toFun := fun f =>
        ⟨f 1, by
          rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]⟩
      invFun := fun y =>
        { toFun := fun x => x.val • y.1
          map_zero' := by simp
          map_add' := fun a b => by
            have hmod : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
            have hdiv := (Nat.div_add_mod (a.val + b.val) m).symm
            rw [← hmod] at hdiv
            calc (a + b).val • y.1
                = (a + b).val • y.1 + ((a.val + b.val) / m) • (m • y.1) := by
                    rw [y.2, smul_zero, add_zero]
              _ = ((a + b).val + m * ((a.val + b.val) / m)) • y.1 := by
                    rw [← mul_smul, ← add_smul, mul_comm]
              _ = (a.val + b.val) • y.1 := by rw [add_comm, ← hdiv]
              _ = a.val • y.1 + b.val • y.1 := add_smul _ _ _ }
      left_inv := fun f => by
        ext x
        change x.val • f 1 = f x
        rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      right_inv := fun y => by
        ext
        change (1 : ZMod m).val • y.1 = y.1
        rcases eq_or_ne m 1 with rfl | hm1
        · have hy0 : y.1 = 0 := by simpa using y.2
          simp [hy0]
        · have : Fact (1 < m) := ⟨by omega⟩
          rw [ZMod.val_one, one_smul] }
  have hN_pos : 0 < N := NeZero.pos N
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
    · rw [hq0, mul_zero] at hmq; omega
    · exact hq_pos
  let e2 : Fin m ≃ {y : ZMod N // m • y = 0} :=
    { toFun := fun k =>
        ⟨((k.1 * q : ℕ) : ZMod N), by
          rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, mul_comm m k.1, mul_assoc, hmq,
            Nat.cast_mul, ZMod.natCast_self, mul_zero]⟩
      invFun := fun y =>
        ⟨y.1.val / q, by
          have hy_lt : y.1.val < N := ZMod.val_lt y.1
          exact (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [hmq]; exact hy_lt)⟩
      left_inv := fun k => by
        ext
        dsimp only
        have hlt : k.1 * q < N := by
          rw [← hmq]
          exact Nat.mul_lt_mul_of_pos_right k.2 hq_pos
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq_pos]
      right_inv := fun y => by
        ext
        dsimp only
        have hy0 : m * y.1.val % N = 0 := by
          have h1 : ((m * y.1.val : ℕ) : ZMod N) = 0 := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val]
            simpa [nsmul_eq_mul] using y.2
          rwa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at h1
        have hdvd_N : N ∣ m * y.1.val := Nat.dvd_of_mod_eq_zero hy0
        have hdvd_mq : m * q ∣ m * y.1.val := hmq.symm ▸ hdvd_N
        have hdvd_q : q ∣ y.1.val := (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd_mq
        have hmul : y.1.val / q * q = y.1.val := Nat.div_mul_cancel hdvd_q
        rw [hmul, ZMod.natCast_zmod_val] }
  rw [Nat.card_congr e, Nat.card_congr e2.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_hom_zmod_eq (G : Type*) [AddCommGroup G] [Finite G]
    (N : ℕ) [NeZero N] (hexp : ∀ x : G, N • x = 0) :
    Nat.card (G →+ ZMod N) = Nat.card G := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have : Fintype ι := hι
  have : ∀ i : ι, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  have hdvd : ∀ i : ι, n i ∣ N := by
    intro i
    let x : G := e.symm (DirectSum.of (fun j => ZMod (n j)) i 1)
    have hx : N • x = 0 := hexp x
    have h1 : e (N • x) = 0 := by rw [hx, map_zero]
    rw [map_nsmul, e.apply_symm_apply] at h1
    have h2 : (N • DirectSum.of (fun j => ZMod (n j)) i (1 : ZMod (n i))) i = 0 := by
      rw [h1]; rfl
    simp only [DirectSum.smul_apply, DirectSum.of_eq_same, nsmul_eq_mul, mul_one] at h2
    exact (ZMod.natCast_eq_zero_iff N (n i)).mp h2
  let eHom : (G →+ ZMod N) ≃ (∀ i : ι, ZMod (n i) →+ ZMod N) :=
    { toFun := fun f i => f.comp (e.symm.toAddMonoidHom.comp (DirectSum.of (fun j => ZMod (n j)) i))
      invFun := fun g => (DirectSum.toAddMonoid g).comp e.toAddMonoidHom
      left_inv := fun f => by
        ext x
        have h1 : (DirectSum.toAddMonoid (fun i =>
            f.comp (e.symm.toAddMonoidHom.comp (DirectSum.of (fun j => ZMod (n j)) i)))) (e x) =
            f (e.symm (e x)) := by
          have : DirectSum.toAddMonoid (fun i =>
              f.comp (e.symm.toAddMonoidHom.comp (DirectSum.of (fun j => ZMod (n j)) i))) =
              f.comp e.symm.toAddMonoidHom := by
            apply DirectSum.addHom_ext
            intro i y
            simp
          rw [this]
          rfl
        simpa [e.symm_apply_apply] using h1
      right_inv := fun g => by
        funext i
        ext y
        simp }
  have h1 : Nat.card (G →+ ZMod N) = ∏ i : ι, Nat.card (ZMod (n i) →+ ZMod N) := by
    rw [Nat.card_congr eHom, Nat.card_pi]
  have h2 : Nat.card G = ∏ i : ι, n i := by
    rw [Nat.card_congr e.toEquiv]
    let ePi : (⨁ i : ι, ZMod (n i)) ≃ (∀ i : ι, ZMod (n i)) :=
      DFinsupp.equivFunOnFintype
    rw [Nat.card_congr ePi, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [h1, h2]
  exact Finset.prod_congr rfl fun i _ => card_hom_zmod_of_dvd (hdvd i)

theorem OMA.solution : type_of% @OMA.S_mo_53996.main := by
  constructor
  · intro H _ _ N _ hexp B halt hnondeg
    classical
    let isoSet : Set (AddSubgroup H) := {L | ∀ x ∈ L, ∀ y ∈ L, B x y = 0}
    have hiso_ne : isoSet.Nonempty := ⟨⊥, fun x hx y hy => by
      rw [AddSubgroup.mem_bot] at hx hy
      rw [hx, hy, map_zero]⟩
    have hiso_fin : isoSet.Finite := Set.toFinite isoSet
    obtain ⟨L, hL_mem, hL_max⟩ :=
      Finset.exists_max_image hiso_fin.toFinset (fun K => Nat.card K) (by
        obtain ⟨K, hK⟩ := hiso_ne
        exact ⟨K, hiso_fin.mem_toFinset.mpr hK⟩)
    have hL_iso : ∀ x ∈ L, ∀ y ∈ L, B x y = 0 := hiso_fin.mem_toFinset.mp hL_mem
    have hB_skew : ∀ x y : H, B y x = -B x y := by
      intro x y
      have h := halt (x + y)
      simp only [map_add, AddMonoidHom.add_apply, halt, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have hL_perp : ∀ z : H, (∀ y ∈ L, B z y = 0) ↔ z ∈ L := by
      intro z
      constructor
      · intro hz
        let L' : AddSubgroup H := L ⊔ AddSubgroup.zmultiples z
        have hL'_iso : L' ∈ isoSet := by
          intro u hu v hv
          rw [AddSubgroup.mem_sup] at hu hv
          obtain ⟨x, hx, a, ha, rfl⟩ := hu
          obtain ⟨y, hy, b, hb, rfl⟩ := hv
          obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
          obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
          have hxz : B x z = 0 := by rw [hB_skew, hz x hx, neg_zero]
          simp only [map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.smul_apply,
            hL_iso x hx y hy, hxz, hz y hy, halt z, smul_zero, add_zero]
        have hle : L ≤ L' := le_sup_left
        have hcard_le : Nat.card L' ≤ Nat.card L := hL_max L' (hiso_fin.mem_toFinset.mpr hL'_iso)
        have hcard_eq : Fintype.card L = Fintype.card L' := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          refine le_antisymm ?_ hcard_le
          exact Nat.card_le_card_of_injective (AddSubgroup.inclusion hle)
            (AddSubgroup.inclusion_injective hle)
        have hsurj : Function.Surjective (AddSubgroup.inclusion hle) :=
          (Finite.injective_iff_surjective_of_equiv
            (Fintype.equivOfCardEq hcard_eq)).mp (AddSubgroup.inclusion_injective hle)
        have hzL' : z ∈ L' := (le_sup_right : AddSubgroup.zmultiples z ≤ L') (AddSubgroup.mem_zmultiples z)
        obtain ⟨⟨w, hw⟩, hweq⟩ := hsurj ⟨z, hzL'⟩
        have hwz : w = z := congr_arg Subtype.val hweq
        rwa [← hwz]
      · intro hz y hy
        exact hL_iso z hz y hy
    have hB_inj : Function.Injective B := by
      intro x y hxy
      have h0 : B (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hsub : x - y = 0 := hnondeg (x - y) (fun z => by rw [h0]; rfl)
      exact sub_eq_zero.mp hsub
    have : Finite (H →+ ZMod N) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have : Fintype (H →+ ZMod N) := Fintype.ofFinite _
    have hcard_hom : Fintype.card H = Fintype.card (H →+ ZMod N) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (card_hom_zmod_eq H N hexp).symm
    have hB_bij : Function.Bijective B := by
      refine ⟨hB_inj, ?_⟩
      exact (Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq hcard_hom)).mp hB_inj
    let eQuot : L ≃ ((H ⧸ L) →+ ZMod N) :=
      { toFun := fun x =>
          QuotientAddGroup.lift L (B x.1) (fun y hy => hL_iso x.1 x.2 y hy)
        invFun := fun f =>
          let x : H := (hB_bij.2 (f.comp (QuotientAddGroup.mk' L))).choose
          have hx_spec : B x = f.comp (QuotientAddGroup.mk' L) :=
            (hB_bij.2 (f.comp (QuotientAddGroup.mk' L))).choose_spec
          ⟨x, (hL_perp x).mp (fun y hy => by
            rw [hx_spec]
            simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
            have h0 : (y : H ⧸ L) = 0 := (QuotientAddGroup.eq_zero_iff y).mpr hy
            rw [h0, map_zero])⟩
        left_inv := fun x => by
          ext
          apply hB_inj
          have hspec := (hB_bij.2 ((QuotientAddGroup.lift L (B x.1)
            (fun y hy => hL_iso x.1 x.2 y hy)).comp (QuotientAddGroup.mk' L))).choose_spec
          rw [hspec]
          ext y
          rfl
        right_inv := fun f => by
          ext y
          have hspec := (hB_bij.2 (f.comp (QuotientAddGroup.mk' L))).choose_spec
          change B _ y = f (QuotientAddGroup.mk y)
          rw [hspec]
          rfl }
    have hquot_exp : ∀ q : H ⧸ L, N • q = 0 := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        change QuotientAddGroup.mk (N • x) = 0
        rw [hexp x]
        rfl
    have hcard_L : Nat.card L = Nat.card (H ⧸ L) := by
      rw [Nat.card_congr eQuot, card_hom_zmod_eq (H ⧸ L) N hquot_exp]
    have hlag : Fintype.card H = Nat.card L * Nat.card (H ⧸ L) := by
      rw [← Nat.card_eq_fintype_card]
      exact (AddSubgroup.card_mul_index L).symm.trans (by rw [AddSubgroup.index_eq_card])
    rw [hlag, hcard_L]
    exact ⟨Nat.card (H ⧸ L), rfl⟩
  · intro N d hN hd hodd
    let S : Finset ℕ := N.primeFactors.filter (fun p => Odd (N.factorization p))
    let k : ℕ := ∏ p ∈ S, p
    let m : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hk_pos : 1 ≤ k := by
      dsimp only [k]
      exact Finset.one_le_prod' fun p hp => (hS_prime p hp).one_le
    have hm_pos : 1 ≤ m := by
      dsimp only [m]
      exact Finset.one_le_prod' fun p hp =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hS_dvd : ∀ p ∈ S, p = 2 ∨ p ∣ d := by
      intro p hp
      have hp_prime : p.Prime := hS_prime p hp
      have hp_odd : Odd (N.factorization p) := (Finset.mem_filter.mp hp).2
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        by_contra hndvd
        obtain ⟨r, hr⟩ := hodd p hp_prime hp2 hndvd
        have heven : Even (N.factorization p) := by
          have hfac := congr_arg (fun t => t.factorization p) hr
          rw [Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same] at hfac
          have hr_ne : r ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hr
            exact pow_ne_zero _ hp_prime.ne_zero hr
          rw [Nat.factorization_mul hr_ne hr_ne, Finsupp.add_apply] at hfac
          exact ⟨r.factorization p, hfac⟩
        exact (Nat.not_odd_iff_even.mpr heven) hp_odd
    have hk_dvd : k ∣ 2 * d := by
      have herase_dvd : (∏ p ∈ S.erase 2, p) ∣ d := by
        refine Finset.prod_primes_dvd d (fun p hp => (hS_prime p (Finset.mem_of_mem_erase hp)).prime) ?_
        intro p hp
        rcases hS_dvd p (Finset.mem_of_mem_erase hp) with h2 | hdvd
        · exact absurd h2 (Finset.ne_of_mem_erase hp)
        · exact hdvd
      by_cases h2 : 2 ∈ S
      · have hsplit : k = 2 * ∏ p ∈ S.erase 2, p := by
          dsimp only [k]
          exact (Finset.mul_prod_erase S id h2).symm
        rw [hsplit]
        exact mul_dvd_mul_left 2 herase_dvd
      · have heq : S.erase 2 = S := Finset.erase_eq_of_notMem h2
        rw [heq] at herase_dvd
        exact dvd_mul_of_dvd_right herase_dvd 2
    have hN_eq : N = k * m ^ 2 := by
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
      rw [← hprod, Finsupp.prod]
      have hsupp : N.factorization.support = N.primeFactors := rfl
      rw [hsupp]
      dsimp only [k, m, S]
      rw [← Finset.prod_pow]
      have hk_ext : (∏ p ∈ N.primeFactors.filter (fun p => Odd (N.factorization p)), p) =
          ∏ p ∈ N.primeFactors, p ^ (if Odd (N.factorization p) then 1 else 0) := by
        rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => Odd (N.factorization p))]
        have h1 : (∏ p ∈ N.primeFactors.filter (fun p => Odd (N.factorization p)),
            p ^ (if Odd (N.factorization p) then 1 else 0)) =
            ∏ p ∈ N.primeFactors.filter (fun p => Odd (N.factorization p)), p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [if_pos (Finset.mem_filter.mp hp).2, pow_one]
        have h2 : (∏ p ∈ N.primeFactors.filter (fun p => ¬ Odd (N.factorization p)),
            p ^ (if Odd (N.factorization p) then 1 else 0)) = 1 := by
          refine Finset.prod_eq_one fun p hp => ?_
          rw [if_neg (Finset.mem_filter.mp hp).2, pow_zero]
        rw [h1, h2, mul_one]
      rw [hk_ext, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add]
      congr 1
      by_cases hodd_p : Odd (N.factorization p)
      · rw [if_pos hodd_p]
        rcases hodd_p with ⟨t, ht⟩
        omega
      · rw [if_neg hodd_p]
        have hev := Nat.not_odd_iff_even.mp hodd_p
        rcases hev with ⟨t, ht⟩
        omega
    exact ⟨k, m, hk_pos, hm_pos, hk_dvd, hN_eq⟩
