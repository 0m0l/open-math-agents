import OMAStatements.S_mo_304954
import Mathlib

namespace MO304954Part1

open IsLocalRing RingTheory.Sequence

/-- A Noetherian local ring `R` is Cohen-Macaulay of dimension `d` if `IsLocalRing R` and its
maximal ideal contains an `R`-regular sequence of length `d` with `ringKrullDim R = d`. -/
def IsCMLocal (R : Type*) [CommRing R] [IsNoetherianRing R] (d : ℕ) : Prop :=
  ∃ (_ : IsLocalRing R) (rs : List R),
    rs.length = d ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
    IsRegular R rs ∧ ringKrullDim R = (d : WithBot ℕ∞)

lemma span_singleton_le_iff {R : Type*} [CommRing R] {x : R} {I : Ideal R} :
    Ideal.span ({x} : Set R) ≤ I ↔ x ∈ I := by
  simp [Ideal.span_le]

private lemma withBot_enat_nat_inj {a b : ℕ}
    (h : (a : WithBot ℕ∞) = (b : WithBot ℕ∞)) : a = b := by
  have h1 : ((a : ℕ∞) : WithBot ℕ∞) = ((b : ℕ∞) : WithBot ℕ∞) := h
  exact Nat.cast_injective (WithBot.coe_inj.mp h1)

private lemma withBot_enat_nat_le {a b : ℕ}
    (h : (a : WithBot ℕ∞) ≤ (b : WithBot ℕ∞)) : a ≤ b := by
  have h1 : ((a : ℕ∞) : WithBot ℕ∞) ≤ ((b : ℕ∞) : WithBot ℕ∞) := h
  exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp h1)

private lemma withBot_enat_top_not_le (d : ℕ) :
    ¬ (((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞)) := by
  intro h
  have h1 : (⊤ : ℕ∞) ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp h
  exact (ENat.natCast_lt_top d).not_ge h1

private lemma krull_cancel_add_one {a : WithBot ℕ∞} {d : ℕ}
    (h : a + 1 = ((d + 1 : ℕ) : WithBot ℕ∞)) : a = (d : WithBot ℕ∞) := by
  cases a with
  | bot =>
    have : (⊥ : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) := h
    exact absurd this WithBot.bot_ne_coe
  | coe v =>
    cases v with
    | top =>
      have h1 : ((⊤ : ℕ∞) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) := h
      exact absurd h1.le (withBot_enat_top_not_le (d + 1))
    | coe m =>
      have h1 : ((m + 1 : ℕ) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) := h
      exact congrArg Nat.cast (Nat.succ.inj (withBot_enat_nat_inj h1))

private lemma krull_le_of_add_one_le {a : WithBot ℕ∞} {d : ℕ}
    (h : a + 1 ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) : a ≤ (d : WithBot ℕ∞) := by
  cases a with
  | bot => exact bot_le
  | coe v =>
    cases v with
    | top => exact absurd h (withBot_enat_top_not_le (d + 1))
    | coe m =>
      exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (withBot_enat_nat_le h))

lemma isLocalRing_quot {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

lemma mem_maximalIdeal_quot {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I ≤ maximalIdeal R) (r : R) (hr : r ∈ maximalIdeal R) :
    have : IsLocalRing (R ⧸ I) :=
      isLocalRing_quot (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
    Ideal.Quotient.mk I r ∈ maximalIdeal (R ⧸ I) := by
  have : IsLocalRing (R ⧸ I) :=
    isLocalRing_quot (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  rcases hu.exists_left_inv with ⟨y, hy⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨y₀, rfl⟩
  have h1 : 1 - y₀ * r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hy, sub_self]
  have h2 : y₀ * r ∈ maximalIdeal R := Ideal.mul_mem_left _ y₀ hr
  have h3 : (1 : R) ∈ maximalIdeal R := by
    have := add_mem (hI h1) h2; rwa [sub_add_cancel] at this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h3)

noncomputable def quotSMulTopEquivQuot {R : Type*} [CommRing R] (x : R) :
    QuotSMulTop x R ≃ₗ[R] (R ⧸ Ideal.span ({x} : Set R)) :=
  Submodule.quotEquivOfEq _ _ (by
    ext a
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, smul_eq_mul, true_and,
      Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩)

lemma ideal_ofList_cons_map {R : Type*} [CommRing R] (a : R) (as : List R) :
    Ideal.ofList (as.map (Ideal.Quotient.mk (Ideal.span ({a} : Set R)))) =
      (Ideal.ofList (a :: as)).map (Ideal.Quotient.mk (Ideal.span ({a} : Set R))) := by
  let mk := Ideal.Quotient.mk (Ideal.span ({a} : Set R))
  apply le_antisymm
  · rw [Ideal.ofList, Ideal.span_le]
    intro s hs
    rcases List.mem_map.mp hs with ⟨v, hv, rfl⟩
    exact Ideal.mem_map_of_mem mk (Ideal.subset_span (List.mem_cons_of_mem a hv))
  · rw [Ideal.map_le_iff_le_comap, Ideal.ofList, Ideal.span_le]
    intro v hv
    change mk v ∈ Ideal.ofList (as.map mk)
    rcases List.mem_cons.mp hv with rfl | hv'
    · have h0 : mk v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0]; exact Ideal.zero_mem _
    · exact Ideal.subset_span (List.mem_map_of_mem hv')

private lemma ringKrullDim_quot_le_quot {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) := by
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE h)]
  exact ringKrullDim_quotient_le _

lemma ringKrullDim_le_zero_of_subsingleton {S : Type*} [CommRing S]
    (h : Subsingleton (PrimeSpectrum S)) : ringKrullDim S ≤ 0 := by
  change Order.krullDim (PrimeSpectrum S) ≤ 0
  simp only [Order.krullDim, iSup_le_iff]
  intro p
  cases hn : p.length with
  | zero => exact le_rfl
  | succ k =>
    have hlt : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.step ⟨0, by omega⟩
    exact absurd (h.elim _ _) hlt.ne

private lemma isCMLocal_quot {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d : ℕ} {x : R} {rs : List R}
    (hlen : rs.length = d) (hmem : ∀ r ∈ x :: rs, r ∈ maximalIdeal R)
    (hreg : IsRegular R (x :: rs)) (hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    IsCMLocal (R ⧸ Ideal.span ({x} : Set R)) d := by
  let I : Ideal R := Ideal.span ({x} : Set R)
  let S := R ⧸ I
  have hxmem : x ∈ maximalIdeal R := hmem x List.mem_cons_self
  have hIle : I ≤ maximalIdeal R := span_singleton_le_iff.mpr hxmem
  have hloc : IsLocalRing S :=
    isLocalRing_quot (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIle)
  have hmemS : ∀ s ∈ rs.map (algebraMap R S), s ∈ maximalIdeal S := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    exact mem_maximalIdeal_quot hIle r (hmem r (List.mem_cons_of_mem x hr))
  refine ⟨hloc, rs.map (algebraMap R S), by simp [hlen], hmemS, ?_, ?_⟩
  · have hcons := (isRegular_cons_iff R x rs).mp hreg
    have hweak : IsWeaklyRegular S (rs.map (algebraMap R S)) := by
      rw [isWeaklyRegular_map_algebraMap_iff S S rs]
      exact ((LinearEquiv.isRegular_congr (quotSMulTopEquivQuot x) rs).mp hcons.2).toIsWeaklyRegular
    exact (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmemS).mpr hweak
  · have hxreg : IsSMulRegular R x := ((isRegular_cons_iff R x rs).mp hreg).1
    have hkr := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hxmem
    rw [hdim] at hkr
    exact krull_cancel_add_one hkr

private lemma krull_strict_of_prime_lt {R : Type*} [CommRing R] {P Q : Ideal R}
    [P.IsPrime] [Q.IsPrime] (hPQ : P < Q) :
    ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ P) := by
  rcases Set.exists_of_ssubset hPQ with ⟨z, hzQ, hzP⟩
  let z' : R ⧸ P := Ideal.Quotient.mk P z
  have hz'0 : z' ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hz'mem : z' ∈ Q.map (Ideal.Quotient.mk P) := Ideal.mem_map_of_mem _ hzQ
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ.le)]
  have h1 : ringKrullDim ((R ⧸ P) ⧸ Q.map (Ideal.Quotient.mk P)) ≤
      ringKrullDim ((R ⧸ P) ⧸ Ideal.span ({z'} : Set (R ⧸ P))) :=
    ringKrullDim_quot_le_quot (span_singleton_le_iff.mpr hz'mem)
  have h2 : ringKrullDim ((R ⧸ P) ⧸ Ideal.span ({z'} : Set (R ⧸ P))) + 1 ≤ ringKrullDim (R ⧸ P) := by
    let J : Ideal (R ⧸ P) := Ideal.span ({z'} : Set (R ⧸ P))
    change Order.krullDim (PrimeSpectrum ((R ⧸ P) ⧸ J)) + 1 ≤ Order.krullDim (PrimeSpectrum (R ⧸ P))
    by_cases hne : Nonempty (PrimeSpectrum ((R ⧸ P) ⧸ J))
    · have hsup : ∀ p : LTSeries (PrimeSpectrum ((R ⧸ P) ⧸ J)),
          (p.length : ℕ∞) + 1 ≤ ⨆ q : LTSeries (PrimeSpectrum (R ⧸ P)), (q.length : ℕ∞) := by
        intro p
        let liftP : PrimeSpectrum ((R ⧸ P) ⧸ J) → PrimeSpectrum (R ⧸ P) := fun q =>
          ⟨q.asIdeal.comap (Ideal.Quotient.mk J), q.isPrime.comap _⟩
        have hstr : StrictMono liftP := fun a b hab => lt_of_le_of_ne (fun u hu => hab.le hu)
          fun heq => hab.ne (PrimeSpectrum.ext (by
            ext s; rcases Ideal.Quotient.mk_surjective s with ⟨u, rfl⟩
            exact SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal heq) u))
        have hbotlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (R ⧸ P)) < liftP (p 0) :=
          lt_of_le_of_ne bot_le fun heq => hz'0 (by
            have hzmem : z' ∈ (liftP (p 0)).asIdeal := by
              change Ideal.Quotient.mk J z' ∈ (p 0).asIdeal
              have h0 : Ideal.Quotient.mk J z' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
              rw [h0]; exact (p 0).asIdeal.zero_mem
            have hbeq : (⊥ : Ideal (R ⧸ P)) = (liftP (p 0)).asIdeal :=
              congrArg PrimeSpectrum.asIdeal heq
            rw [← hbeq, Ideal.mem_bot] at hzmem; exact hzmem)
        let q : LTSeries (PrimeSpectrum (R ⧸ P)) :=
          (p.map liftP hstr).cons ⟨⊥, Ideal.isPrime_bot⟩ hbotlt
        have hql : (q.length : ℕ∞) = (p.length : ℕ∞) + 1 := by
          have : q.length = p.length + 1 := by change 0 + p.length + 1 = p.length + 1; omega
          rw [this]; push_cast; rfl
        exact hql ▸ le_iSup (fun r : LTSeries (PrimeSpectrum (R ⧸ P)) => (r.length : ℕ∞)) q
      rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
      change (((⨆ p : LTSeries (PrimeSpectrum ((R ⧸ P) ⧸ J)), (p.length : ℕ∞)) + 1 : ℕ∞) :
        WithBot ℕ∞) ≤ _
      refine WithBot.coe_le_coe.mpr ?_
      rw [ENat.iSup_add]
      exact iSup_le hsup
    · have : IsEmpty (PrimeSpectrum ((R ⧸ P) ⧸ J)) := not_nonempty_iff.mp hne
      rw [Order.krullDim_eq_bot]; exact bot_le
  exact (add_le_add h1 (le_rfl : (1 : WithBot ℕ∞) ≤ 1)).trans h2

/-- Every associated prime of a `d`-dimensional Cohen-Macaulay local ring has coheight `d`. -/
private lemma isCMLocal_associatedPrime_dim :
    ∀ (d : ℕ) {R : Type*} [CommRing R] [IsNoetherianRing R],
      IsCMLocal R d → ∀ P ∈ associatedPrimes R R, ringKrullDim (R ⧸ P) = (d : WithBot ℕ∞)
  | 0, R, _, _, ⟨hloc, _, _, _, _, hdim⟩, P, hP => by
    have := hloc
    have : P.IsPrime := hP.isPrime
    refine le_antisymm ((ringKrullDim_quotient_le P).trans (by simpa using hdim.le))
      ringKrullDim_nonneg_of_nontrivial
  | d + 1, R, _, _, ⟨hloc, rs, hlen, hmem, hreg, hdim⟩, P, hP => by
    have := hloc
    cases rs with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : ys.length = d := Nat.succ.inj hlen
      have hy_mem : y ∈ maximalIdeal R := hmem y List.mem_cons_self
      have hy_reg : IsSMulRegular R y := ((isRegular_cons_iff R y ys).mp hreg).1
      have hcmS : IsCMLocal (R ⧸ Ideal.span ({y} : Set R)) d :=
        isCMLocal_quot hlen' hmem hreg hdim
      obtain ⟨hPprime, a, hPeq⟩ := isAssociatedPrime_iff.mp hP
      have hmemP : ∀ r : R, r ∈ P ↔ r * a = 0 := fun r => by
        rw [hPeq, Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul]
      have ha0 : a ≠ 0 := fun h =>
        hPprime.ne_top ((Ideal.eq_top_iff_one _).mpr ((hmemP 1).mpr (by simp [h])))
      have hy_not_P : y ∉ P := by
        rw [hmemP]; intro hya; exact ha0 (hy_reg.right_eq_zero_of_smul hya)
      have hex_b : ∃ b : R, b ∉ Ideal.span ({y} : Set R) ∧ ∀ r : R, r ∈ P ↔ r * b = 0 := by
        have hnotall : ∃ k : ℕ, a ∉ (Ideal.span ({y} : Set R)) ^ k := by
          by_contra hall; push Not at hall
          have hmem_inf : a ∈ ⨅ k : ℕ, (Ideal.span ({y} : Set R)) ^ k :=
            Ideal.mem_iInf.mpr hall
          rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _
            (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
              (span_singleton_le_iff.mpr hy_mem)), Ideal.mem_bot] at hmem_inf
          exact ha0 hmem_inf
        classical
        let k := Nat.find hnotall
        have hk_spec : a ∉ (Ideal.span ({y} : Set R)) ^ k := Nat.find_spec hnotall
        have hk_pos : 0 < k := by
          by_contra hk0
          have hkzero : k = 0 := by omega
          rw [hkzero, pow_zero, Ideal.one_eq_top] at hk_spec
          exact hk_spec Submodule.mem_top
        have hk_prev : a ∈ (Ideal.span ({y} : Set R)) ^ (k - 1) :=
          of_not_not (Nat.find_min hnotall (Nat.sub_lt hk_pos Nat.one_pos))
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hk_prev
        rcases hk_prev with ⟨b, hab⟩
        refine ⟨b, ?_, fun r => ?_⟩
        · rw [Ideal.mem_span_singleton]
          rintro ⟨c, rfl⟩
          apply hk_spec
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          refine ⟨c, ?_⟩
          have hkeq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
          rw [hkeq, pow_succ, mul_assoc, hab]
        · rw [hmemP]
          refine ⟨fun hra => (hy_reg.pow (k - 1)).right_eq_zero_of_smul ?_, fun hrb => ?_⟩
          · calc y ^ (k - 1) * (r * b) = r * (y ^ (k - 1) * b) := by ring
              _ = r * a := by rw [← hab]
              _ = 0 := hra
          · rw [hab]
            calc r * (y ^ (k - 1) * b) = y ^ (k - 1) * (r * b) := by ring
              _ = 0 := by rw [hrb, mul_zero]
      rcases hex_b with ⟨b, hb_not, hPb⟩
      let S := R ⧸ Ideal.span ({y} : Set R)
      let mk : R →+* S := Ideal.Quotient.mk (Ideal.span ({y} : Set R))
      have hbS : mk b ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨Q, hQass, hQle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing S (mk b) hbS
      have hdimQ : ringKrullDim (S ⧸ Q) = (d : WithBot ℕ∞) :=
        isCMLocal_associatedPrime_dim d hcmS Q hQass
      let Q₀ : Ideal R := Q.comap mk
      have : Q.IsPrime := hQass.isPrime
      have : Q₀.IsPrime := Q.comap_isPrime mk
      have hyQ₀ : Ideal.span ({y} : Set R) ≤ Q₀ := fun r hr => by
        change mk r ∈ Q
        have h0 : mk r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
        rw [h0]; exact Q.zero_mem
      have hPQ₀ : P < Q₀ := by
        refine lt_of_le_of_ne (fun r hr => hQle ?_) (fun heq => hy_not_P ?_)
        · rw [hPb] at hr
          rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul, ← map_mul, hr, map_zero]
        · rw [heq]; exact hyQ₀ (Ideal.subset_span rfl)
      have hequiv : (R ⧸ Q₀) ≃+* (S ⧸ Q) :=
        (DoubleQuot.quotQuotEquivQuotOfLE hyQ₀).symm.trans
          (Ideal.quotEquivOfEq (Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective Q))
      have hdimQ₀ : ringKrullDim (R ⧸ Q₀) = (d : WithBot ℕ∞) := by
        rwa [ringKrullDim_eq_of_ringEquiv hequiv]
      have hlt := krull_strict_of_prime_lt hPQ₀
      rw [hdimQ₀] at hlt
      have hge : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
        simpa [Nat.cast_add, Nat.cast_one] using hlt
      exact le_antisymm ((ringKrullDim_quotient_le P).trans hdim.le) hge

private lemma smulRegular_of_mem_nzd {R : Type*} [CommRing R] {x : R}
    (hx : x ∈ nonZeroDivisors R) : IsSMulRegular R x :=
  fun a b h => sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hx (a - b) (by
    change x * a = x * b at h; rw [sub_mul, mul_comm a x, mul_comm b x, h, sub_self]))

private lemma smulRegular_of_cm_dim_lt {R : Type*} [CommRing R] [IsNoetherianRing R]
    {d : ℕ} (hcm : IsCMLocal R (d + 1)) {x : R}
    (hdimx : ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) ≤ (d : WithBot ℕ∞)) :
    IsSMulRegular R x := by
  refine smulRegular_of_mem_nzd ?_
  by_contra hnot
  rw [mem_nonZeroDivisors_iff_left] at hnot; push Not at hnot
  rcases hnot with ⟨a, hax, ha0⟩
  obtain ⟨P, hPass, hPle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R a ha0
  have hxP : x ∈ P := hPle (by
    rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul, hax])
  have hdimP := isCMLocal_associatedPrime_dim (d + 1) hcm P hPass
  have hle := (ringKrullDim_quot_le_quot (span_singleton_le_iff.mpr hxP)).trans hdimx
  rw [hdimP] at hle
  exact (Nat.not_succ_le_self d) (withBot_enat_nat_le hle)

private lemma isCMLocal_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] {d : ℕ} (e : R ≃+* S) (h : IsCMLocal R d) :
    IsCMLocal S d := by
  obtain ⟨hl, rs, hlen, hmem, hreg, hdim⟩ := h
  have := hl
  have : Nontrivial S := e.symm.toEquiv.nontrivial
  have hlS : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hmemS : ∀ s ∈ rs.map e, s ∈ maximalIdeal S := by
    intro s hs; rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]; intro hu
    have huR : IsUnit r := by simpa using hu.map e.symm.toRingHom.toMonoidHom
    exact ((mem_maximalIdeal r).mp (hmem r hr)) huR
  refine ⟨hlS, rs.map e, by simp [hlen], hmemS, ?_, ?_⟩
  · let _ : Algebra R S := e.toRingHom.toAlgebra
    have hw : IsWeaklyRegular S (rs.map (algebraMap R S)) := by
      rw [isWeaklyRegular_map_algebraMap_iff S S rs]
      let leq : R ≃ₗ[R] S :=
        { e with map_smul' := fun r x => map_mul e r x }
      exact ((LinearEquiv.isRegular_congr leq rs).mp hreg).toIsWeaklyRegular
    exact (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmemS).mpr hw
  · rwa [← ringKrullDim_eq_of_ringEquiv e]

private lemma isCMLocal_one_of_quot_tail :
    ∀ (k : ℕ) {T : Type*} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
      (l : List T) (u₀ : T),
      l.length = k → (∀ u ∈ l, u ∈ maximalIdeal T) → u₀ ∈ maximalIdeal T →
      IsRegular T (l ++ [u₀]) → ringKrullDim T = ((k + 1 : ℕ) : WithBot ℕ∞) →
      IsCMLocal (T ⧸ Ideal.ofList l) 1
  | 0, T, _, _, _, l, u₀, hlk, _, hu₀, hru, hdt => by
    cases l with
    | cons _ _ => simp at hlk
    | nil =>
      let e : T ≃+* (T ⧸ Ideal.ofList ([] : List T)) :=
        (RingEquiv.quotientBot T).symm.trans (Ideal.quotEquivOfEq (by simp [Ideal.ofList]))
      refine isCMLocal_of_ringEquiv e ⟨inferInstance, [u₀], rfl, ?_, hru, by simpa using hdt⟩
      intro r hr; simp only [List.mem_singleton] at hr; rwa [hr]
  | k + 1, T, _, _, _, l, u₀, hlk, hml, hu₀, hru, hdt => by
    cases l with
    | nil => simp at hlk
    | cons a as =>
      have hlk' : as.length = k := Nat.succ.inj hlk
      have ham : a ∈ maximalIdeal T := hml a List.mem_cons_self
      have hall_m : ∀ v ∈ a :: (as ++ [u₀]), v ∈ maximalIdeal T := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ham
        · rcases List.mem_append.mp hv' with h1 | h2
          · exact hml v (List.mem_cons_of_mem a h1)
          · simp only [List.mem_singleton] at h2; rwa [h2]
      have hcm' : IsCMLocal (T ⧸ Ideal.span ({a} : Set T)) (k + 1) :=
        isCMLocal_quot (rs := as ++ [u₀]) (by simp [hlk']) hall_m hru
          (by simpa [add_assoc] using hdt)
      let S := T ⧸ Ideal.span ({a} : Set T)
      obtain ⟨hloc', rsS, hlenS, hmem', hreg', hdt'⟩ := hcm'
      have := hloc'
      -- Rebuild `(as ++ [u₀]).map (algebraMap T S)` regularity explicitly
      have hmem_as : ∀ s ∈ as.map (algebraMap T S), s ∈ maximalIdeal S := by
        intro s hs; rcases List.mem_map.mp hs with ⟨v, hv, rfl⟩
        exact mem_maximalIdeal_quot (span_singleton_le_iff.mpr ham) v
          (hml v (List.mem_cons_of_mem a hv))
      have hmem_u₀ : algebraMap T S u₀ ∈ maximalIdeal S :=
        mem_maximalIdeal_quot (span_singleton_le_iff.mpr ham) u₀ hu₀
      have hmem_all : ∀ s ∈ as.map (algebraMap T S) ++ [algebraMap T S u₀],
          s ∈ maximalIdeal S := by
        intro s hs; rcases List.mem_append.mp hs with h1 | h2
        · exact hmem_as s h1
        · simp only [List.mem_singleton] at h2; rwa [h2]
      have hreg_S : IsRegular S (as.map (algebraMap T S) ++ [algebraMap T S u₀]) := by
        refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem_all).mpr ?_
        have hmap : as.map (algebraMap T S) ++ [algebraMap T S u₀] =
            (as ++ [u₀]).map (algebraMap T S) := by simp
        rw [hmap, isWeaklyRegular_map_algebraMap_iff S S (as ++ [u₀])]
        have hc := (isRegular_cons_iff T a (as ++ [u₀])).mp hru
        exact ((LinearEquiv.isRegular_congr (quotSMulTopEquivQuot a) _).mp hc.2).toIsWeaklyRegular
      have hcm1 : IsCMLocal (S ⧸ Ideal.ofList (as.map (algebraMap T S))) 1 :=
        isCMLocal_one_of_quot_tail k (as.map (algebraMap T S)) (algebraMap T S u₀)
          (by simp [hlk']) hmem_as hmem_u₀ hreg_S hdt'
      let eqv : (S ⧸ Ideal.ofList (as.map (algebraMap T S))) ≃+* (T ⧸ Ideal.ofList (a :: as)) :=
        (Ideal.quotEquivOfEq (ideal_ofList_cons_map a as)).trans
          (DoubleQuot.quotQuotEquivQuotOfLE
            (span_singleton_le_iff.mpr (Ideal.subset_span List.mem_cons_self)))
      exact isCMLocal_of_ringEquiv eqv hcm1

private lemma subsingleton_primeSpectrum_of_max_minimal {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hmax : maximalIdeal R ∈ I.minimalPrimes) :
    Subsingleton (PrimeSpectrum (R ⧸ I)) := ⟨fun p q => by
  have hall : ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → Q = maximalIdeal R := fun Q hQp hIQ =>
    have hQm : Q ≤ maximalIdeal R := le_maximalIdeal hQp.ne_top
    le_antisymm hQm (hmax.2 ⟨hQp, hIQ⟩ hQm)
  apply PrimeSpectrum.ext; ext s
  rcases Ideal.Quotient.mk_surjective s with ⟨r, rfl⟩
  have hp := hall (p.asIdeal.comap (Ideal.Quotient.mk I)) (p.isPrime.comap _) fun a ha => by
    change Ideal.Quotient.mk I a ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact p.asIdeal.zero_mem
  have hq := hall (q.asIdeal.comap (Ideal.Quotient.mk I)) (q.isPrime.comap _) fun a ha => by
    change Ideal.Quotient.mk I a ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact q.asIdeal.zero_mem
  change r ∈ p.asIdeal.comap _ ↔ r ∈ q.asIdeal.comap _
  rw [hp, hq]⟩

private lemma isCMLocal_step :
    ∀ (d : ℕ) {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (_hcm : IsCMLocal R (d + 1)) {x : R} (_hx : x ∈ maximalIdeal R)
      (_hdimx : ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) ≤ (d : WithBot ℕ∞)),
      IsSMulRegular R x ∧ IsCMLocal (R ⧸ Ideal.span ({x} : Set R)) d
  | 0, R, _, _, _, hcm, x, hx, hdimx => by
    refine ⟨smulRegular_of_cm_dim_lt hcm hdimx, ?_⟩
    let S := R ⧸ Ideal.span ({x} : Set R)
    have hloc : IsLocalRing S :=
      isLocalRing_quot (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
        (span_singleton_le_iff.mpr hx))
    have : Nontrivial S := hloc.toNontrivial
    refine ⟨hloc, [], rfl, by simp, @IsRegular.nil S S _ _ _ hloc.toNontrivial, ?_⟩
    exact le_antisymm (by simpa using hdimx) ringKrullDim_nonneg_of_nontrivial
  | d + 1, R, _, _, _, hcm, x, hx, hdimx => by
    have hxreg : IsSMulRegular R x := smulRegular_of_cm_dim_lt hcm hdimx
    refine ⟨hxreg, ?_⟩
    obtain ⟨_, rs, hlen, hmem, hreg, hdimR⟩ := hcm
    cases rs with
    | nil => simp at hlen
    | cons r₁ tail =>
      have htail_len : tail.length = d + 1 := Nat.succ.inj hlen
      have hdim_quot_x : ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) =
          ((d + 1 : ℕ) : WithBot ℕ∞) := by
        have hkr := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hx
        rw [hdimR] at hkr
        exact krull_cancel_add_one hkr
      have hperm1 : IsRegular R (tail ++ [r₁]) :=
        IsLocalRing.isRegular_of_perm hreg (List.perm_append_singleton r₁ tail).symm
      let I_x : Ideal R := Ideal.span ({x} : Set R)
      let I_t : Ideal R := Ideal.ofList tail
      have hcm1 : IsCMLocal (R ⧸ I_t) 1 :=
        isCMLocal_one_of_quot_tail (d + 1) tail r₁ htail_len
          (fun u hu => hmem u (List.mem_cons_of_mem r₁ hu))
          (hmem r₁ List.mem_cons_self) hperm1 hdimR
      let bad : Set (Ideal R) := associatedPrimes R R ∪ I_x.minimalPrimes ∪ I_t.minimalPrimes
      have hbad_fin : bad.Finite :=
        ((associatedPrimes.finite R R).union
          (Ideal.finite_minimalPrimes_of_isNoetherianRing R I_x)).union
          (Ideal.finite_minimalPrimes_of_isNoetherianRing R I_t)
      have hbad_prime : ∀ P ∈ bad, P.IsPrime := by
        rintro P ((hP | hP) | hP)
        · exact hP.isPrime
        · exact hP.1.1
        · exact hP.1.1
      have hnot_le : ∀ P ∈ bad, ¬ (maximalIdeal R ≤ P) := by
        intro P hP hle
        have hPeq : P = maximalIdeal R :=
          ((maximalIdeal.isMaximal R).eq_of_le (hbad_prime P hP).ne_top hle).symm
        rcases hP with (hP | hP) | hP
        · have hd := isCMLocal_associatedPrime_dim (d + 2)
            ⟨inferInstance, r₁ :: tail, hlen, hmem, hreg, hdimR⟩ P hP
          rw [hPeq] at hd
          have h0 : ringKrullDim (R ⧸ maximalIdeal R) = (0 : WithBot ℕ∞) := by
            let _ := Ideal.Quotient.field (maximalIdeal R)
            exact @ringKrullDim_eq_zero_of_field (R ⧸ maximalIdeal R) _
          rw [h0] at hd
          exact absurd (withBot_enat_nat_inj hd) (by omega)
        · have h0 := ringKrullDim_le_zero_of_subsingleton
            (subsingleton_primeSpectrum_of_max_minimal (hPeq ▸ hP))
          rw [hdim_quot_x] at h0
          exact absurd (withBot_enat_nat_le (h0 : _ ≤ ((0 : ℕ) : WithBot ℕ∞))) (by omega)
        · have h0 := ringKrullDim_le_zero_of_subsingleton
            (subsingleton_primeSpectrum_of_max_minimal (hPeq ▸ hP))
          obtain ⟨_, _, _, _, _, hd1⟩ := hcm1
          rw [hd1] at h0
          exact absurd (withBot_enat_nat_le (h0 : _ ≤ ((0 : ℕ) : WithBot ℕ∞))) (by omega)
      have hex_w : ∃ w ∈ maximalIdeal R, ∀ P ∈ bad, w ∉ P := by
        by_contra hall; push Not at hall
        have hsub : (maximalIdeal R : Set R) ⊆ ⋃ P ∈ (hbad_fin.toFinset : Set (Ideal R)), (P : Set R) := by
          intro w hw; rcases hall w hw with ⟨P, hP, hwP⟩
          exact Set.mem_biUnion (hbad_fin.mem_toFinset.mpr hP) hwP
        obtain ⟨P, hP, hle⟩ := (Ideal.subset_union_prime (s := hbad_fin.toFinset) (0 : Ideal R)
          (0 : Ideal R) (fun P hP _ _ => hbad_prime P (hbad_fin.mem_toFinset.mp hP))).mp hsub
        exact hnot_le P (hbad_fin.mem_toFinset.mp hP) hle
      rcases hex_w with ⟨w, hw_mem, hw_not⟩
      have hreg_wt : IsRegular R (w :: tail) := by
        let mkIt := Ideal.Quotient.mk I_t
        have hw_It_reg : IsSMulRegular (R ⧸ I_t) (mkIt w) := by
          refine smulRegular_of_mem_nzd ?_
          by_contra hnot
          rw [mem_nonZeroDivisors_iff_left] at hnot; push Not at hnot
          rcases hnot with ⟨a, haw, ha0⟩
          obtain ⟨Q, hQass, hQle⟩ :=
            exists_le_isAssociatedPrime_of_isNoetherianRing (R ⧸ I_t) a ha0
          have hwQ : mkIt w ∈ Q := hQle (by
            rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul, haw])
          have : Q.IsPrime := hQass.isPrime
          let Q₀ : Ideal R := Q.comap mkIt
          have : Q₀.IsPrime := Q.comap_isPrime mkIt
          have hItQ₀ : I_t ≤ Q₀ := fun u hu => by
            change mkIt u ∈ Q
            have h0 : mkIt u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
            rw [h0]; exact Q.zero_mem
          rcases Ideal.exists_minimalPrimes_le hItQ₀ with ⟨M, hMm, hMQ₀⟩
          have : M.IsPrime := hMm.1.1
          have hMQeq : M = Q₀ := by
            by_contra hne
            have hdimQ : ringKrullDim ((R ⧸ I_t) ⧸ Q) = ((1 : ℕ) : WithBot ℕ∞) :=
              isCMLocal_associatedPrime_dim 1 hcm1 Q hQass
            have heqQ : (R ⧸ Q₀) ≃+* ((R ⧸ I_t) ⧸ Q) :=
              (DoubleQuot.quotQuotEquivQuotOfLE hItQ₀).symm.trans
                (Ideal.quotEquivOfEq
                  (Ideal.map_comap_of_surjective mkIt Ideal.Quotient.mk_surjective Q))
            have hdimQ₀ : ringKrullDim (R ⧸ Q₀) = ((1 : ℕ) : WithBot ℕ∞) := by
              rwa [ringKrullDim_eq_of_ringEquiv heqQ]
            have h1 := krull_strict_of_prime_lt (lt_of_le_of_ne hMQ₀ hne)
            rw [hdimQ₀] at h1
            obtain ⟨_, _, _, _, _, hdIt⟩ := hcm1
            have h2 : ringKrullDim (R ⧸ M) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
              (ringKrullDim_quot_le_quot hMm.1.2).trans hdIt.le
            have hbad : ((2 : ℕ) : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := h1.trans h2
            exact absurd (withBot_enat_nat_le hbad) (by omega)
          exact hw_not M (Or.inr hMm) (hMQeq.symm ▸ hwQ)
        have hmem_tw : ∀ u ∈ tail ++ [w], u ∈ maximalIdeal R := by
          intro u hu; rcases List.mem_append.mp hu with h1 | h2
          · exact hmem u (List.mem_cons_of_mem r₁ h1)
          · simp only [List.mem_singleton] at h2; rwa [h2]
        have hreg_tw : IsRegular R (tail ++ [w]) := by
          refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem_tw).mpr ?_
          rw [isWeaklyRegular_append_iff R tail [w]]
          refine ⟨((isWeaklyRegular_append_iff R tail [r₁]).mp hperm1.toIsWeaklyRegular).1,
            (isWeaklyRegular_singleton_iff _ w).mpr ?_⟩
          have heqIt : (R ⧸ Ideal.ofList tail • (⊤ : Submodule R R)) ≃ₗ[R] (R ⧸ I_t) :=
            Submodule.quotEquivOfEq _ _ (by simp [I_t])
          intro a₁ a₂ heq
          apply heqIt.injective
          refine hw_It_reg ?_
          change mkIt w * heqIt a₁ = mkIt w * heqIt a₂
          have heq' : w • a₁ = w • a₂ := heq
          have h1 : w • heqIt a₁ = w • heqIt a₂ := by rw [← map_smul, ← map_smul, heq']
          exact h1
        exact IsLocalRing.isRegular_of_perm hreg_tw (List.perm_append_singleton w tail)
      have hcm_w : IsCMLocal (R ⧸ Ideal.span ({w} : Set R)) (d + 1) :=
        isCMLocal_quot htail_len
          (fun u hu => by rcases List.mem_cons.mp hu with rfl | h1
                          · exact hw_mem
                          · exact hmem u (List.mem_cons_of_mem r₁ h1))
          hreg_wt hdimR
      let S_w := R ⧸ Ideal.span ({w} : Set R)
      have := hcm_w.1
      have hdim_wx :
          ringKrullDim (S_w ⧸ Ideal.span ({algebraMap R S_w x} : Set S_w)) ≤
            (d : WithBot ℕ∞) := by
        let S_x := R ⧸ I_x
        let mkx := Ideal.Quotient.mk I_x
        have : IsLocalRing S_x :=
          isLocalRing_quot (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
            (span_singleton_le_iff.mpr hx))
        -- Directly bound `ringKrullDim (S_x ⧸ (mkx w)) + 1 ≤ ringKrullDim S_x` from `mkx w ∉ minimalPrimes`!
        have hnotmin : ∀ Q ∈ minimalPrimes S_x, mkx w ∉ Q := by
          intro Q hQmin hwQ
          have hQ0min : Q.comap mkx ∈ I_x.minimalPrimes := by
            refine ⟨⟨hQmin.1.1.comap mkx, fun u hu => by
              change mkx u ∈ Q
              have h0 : mkx u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
              rw [h0]; exact Q.zero_mem⟩, ?_⟩
            intro P ⟨hPp, hIxP⟩ hPQ u hu
            have hker : RingHom.ker mkx ≤ P := by rwa [Ideal.mk_ker]
            have hmapP : (P.map mkx).IsPrime :=
              Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
            have hQle : Q ≤ P.map mkx :=
              hQmin.2 ⟨hmapP, bot_le⟩ (Ideal.map_le_iff_le_comap.mpr hPQ)
            have hcomap : (P.map mkx).comap mkx = P := by
              have hker0 : Ideal.comap mkx ⊥ = I_x := Ideal.mk_ker
              rw [Ideal.comap_map_of_surjective mkx Ideal.Quotient.mk_surjective, hker0]
              exact sup_eq_left.mpr hIxP
            rw [← hcomap]; exact hQle hu
          exact hw_not _ (Or.inl (Or.inr hQ0min)) hwQ
        have hkr_wx :
            ringKrullDim (S_x ⧸ Ideal.span ({mkx w} : Set S_x)) + 1 ≤ ringKrullDim S_x := by
          -- Every chain of primes `p_0 < ... < p_m` in `S_x ⧸ (mkx w)` lifts to `P_0 < ... < P_m` in `S_x`
          -- with `mkx w ∈ P_0`, so `P_0` is not minimal, giving `Q < P_0 < ... < P_m` of length `m + 1`!
          let Jw : Ideal S_x := Ideal.span ({mkx w} : Set S_x)
          change Order.krullDim (PrimeSpectrum (S_x ⧸ Jw)) + 1 ≤ Order.krullDim (PrimeSpectrum S_x)
          by_cases hne : Nonempty (PrimeSpectrum (S_x ⧸ Jw))
          · have hsup : ∀ p : LTSeries (PrimeSpectrum (S_x ⧸ Jw)),
                ((p.length : ℕ∞) : WithBot ℕ∞) + 1 ≤ Order.krullDim (PrimeSpectrum S_x) := by
              intro p
              let liftP : PrimeSpectrum (S_x ⧸ Jw) → PrimeSpectrum S_x := fun q =>
                ⟨q.asIdeal.comap (Ideal.Quotient.mk Jw), q.isPrime.comap _⟩
              have hstrict : StrictMono liftP := fun a b hab => lt_of_le_of_ne
                (fun u hu => hab.le hu) fun heq => hab.ne (PrimeSpectrum.ext (by
                  ext s; rcases Ideal.Quotient.mk_surjective s with ⟨u, rfl⟩
                  exact SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal heq) u))
              have hJw0 : Jw ≤ (liftP (p 0)).asIdeal := fun u hu => by
                change Ideal.Quotient.mk Jw u ∈ (p 0).asIdeal
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu]; exact (p 0).asIdeal.zero_mem
              obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ (liftP (p 0)).asIdeal)
              have hQlt : (⟨Q, hQmin.1.1⟩ : PrimeSpectrum S_x) < liftP (p 0) :=
                lt_of_le_of_ne hQle fun heq => hnotmin Q hQmin (by
                  have hqeq : Q = (liftP (p 0)).asIdeal := congrArg PrimeSpectrum.asIdeal heq
                  rw [hqeq]; exact hJw0 (Ideal.subset_span rfl))
              let p' : LTSeries (PrimeSpectrum S_x) := (p.map liftP hstrict).cons ⟨Q, hQmin.1.1⟩ hQlt
              rw [Order.krullDim_eq_iSup_length]
              have hpl : ((p'.length : ℕ∞) : WithBot ℕ∞) = ((p.length : ℕ∞) : WithBot ℕ∞) + 1 := by
                have : p'.length = p.length + 1 := by change 0 + p.length + 1 = p.length + 1; omega
                rw [this]; rfl
              rw [← hpl]
              exact WithBot.coe_le_coe.mpr (le_iSup (fun r : LTSeries (PrimeSpectrum S_x) => (r.length : ℕ∞)) p')
            have hfinS : Order.krullDim (PrimeSpectrum S_x) = ((d + 1 : ℕ) : WithBot ℕ∞) := hdim_quot_x
            rw [Order.krullDim_eq_iSup_length]
            have hbdd : ∀ p : LTSeries (PrimeSpectrum (S_x ⧸ Jw)), (p.length : ℕ∞) ≤ (d : ℕ∞) := by
              intro p
              have hp := hsup p; rw [hfinS] at hp
              exact ENat.natCast_le_natCast.mpr (Nat.le_of_succ_le_succ (withBot_enat_nat_le hp))
            have hle1 : (⨆ p : LTSeries (PrimeSpectrum (S_x ⧸ Jw)), (p.length : ℕ∞)) ≤ (d : ℕ∞) :=
              iSup_le hbdd
            have hrr : ((d : ℕ∞) : WithBot ℕ∞) + 1 = Order.krullDim (PrimeSpectrum S_x) := by
              rw [hfinS]; rfl
            rw [← hrr]; exact add_le_add (WithBot.coe_le_coe.mpr hle1) le_rfl
          · have : IsEmpty (PrimeSpectrum (S_x ⧸ Jw)) := not_nonempty_iff.mp hne
            rw [Order.krullDim_eq_bot]; exact bot_le
        have heq_w : Ideal.span ({algebraMap R S_w x} : Set S_w) =
            (Ideal.ofList [w, x]).map (Ideal.Quotient.mk (Ideal.span ({w} : Set R))) := by
          change Ideal.span ({Ideal.Quotient.mk (Ideal.span ({w} : Set R)) x} : Set _) = _; simpa [Ideal.ofList] using ideal_ofList_cons_map w [x]
        have heq_x : Ideal.span ({mkx w} : Set S_x) = (Ideal.ofList [x, w]).map mkx := by
          simpa [Ideal.ofList] using ideal_ofList_cons_map x [w]
        have hiso1 : (S_w ⧸ Ideal.span ({algebraMap R S_w x} : Set S_w)) ≃+*
            (R ⧸ Ideal.ofList [w, x]) :=
          (Ideal.quotEquivOfEq heq_w).trans
            (DoubleQuot.quotQuotEquivQuotOfLE
              (span_singleton_le_iff.mpr (Ideal.subset_span (by simp))))
        have hiso2 : (S_x ⧸ Ideal.span ({mkx w} : Set S_x)) ≃+*
            (R ⧸ Ideal.ofList [x, w]) :=
          (Ideal.quotEquivOfEq heq_x).trans
            (DoubleQuot.quotQuotEquivQuotOfLE
              (span_singleton_le_iff.mpr (Ideal.subset_span (by simp))))
        have hpair : Ideal.ofList [w, x] = Ideal.ofList [x, w] := by
          apply le_antisymm
          · rw [Ideal.ofList, Ideal.span_le]; intro u hu; simp at hu
            rcases hu with rfl | rfl <;> exact Ideal.subset_span (by simp)
          · rw [Ideal.ofList, Ideal.span_le]; intro u hu; simp at hu
            rcases hu with rfl | rfl <;> exact Ideal.subset_span (by simp)
        rw [ringKrullDim_eq_of_ringEquiv
          (hiso1.trans ((Ideal.quotEquivOfEq hpair).trans hiso2.symm))]
        rw [hdim_quot_x] at hkr_wx
        exact krull_le_of_add_one_le hkr_wx
      have hx_Sw : algebraMap R S_w x ∈ maximalIdeal S_w :=
        mem_maximalIdeal_quot (span_singleton_le_iff.mpr hw_mem) x hx
      obtain ⟨hx_reg_w, hcm_wx⟩ := isCMLocal_step d hcm_w hx_Sw hdim_wx
      obtain ⟨hloc_wx, sbar, hsbar_len, hsbar_mem, hsbar_reg, _⟩ := hcm_wx
      have := hloc_wx
      let S_wx := S_w ⧸ Ideal.span ({algebraMap R S_w x} : Set S_w)
      have hlift : ∀ z : S_wx, z ∈ maximalIdeal S_wx →
          ∃ r : R, r ∈ maximalIdeal R ∧ algebraMap S_w S_wx (algebraMap R S_w r) = z := by
        intro z hz
        rcases Ideal.Quotient.mk_surjective z with ⟨z₁, rfl⟩
        rcases Ideal.Quotient.mk_surjective z₁ with ⟨r, rfl⟩
        refine ⟨r, ?_, rfl⟩
        by_contra hrm
        rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hrm
        exact ((mem_maximalIdeal _).mp hz)
          (hrm.map ((algebraMap S_w S_wx).comp (algebraMap R S_w)).toMonoidHom)
      let s : List R := sbar.attach.map fun ⟨z, hz⟩ =>
        Classical.choose (hlift z (hsbar_mem z hz))
      have hs_len : s.length = d := by simp [s, hsbar_len]
      have hs_mem : ∀ r ∈ s, r ∈ maximalIdeal R := by
        intro r hr; simp only [s, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hr
        rcases hr with ⟨z, hz, rfl⟩
        exact (Classical.choose_spec (hlift z (hsbar_mem z hz))).1
      have hs_map : (s.map (algebraMap R S_w)).map (algebraMap S_w S_wx) = sbar := by
        rw [List.map_map]
        have h1 : s.map (algebraMap S_w S_wx ∘ algebraMap R S_w) = sbar.attach.map Subtype.val := by
          simp only [s, List.map_map, Function.comp_def]
          exact List.map_congr_left fun ⟨z, hz⟩ _ =>
            (Classical.choose_spec (hlift z (hsbar_mem z hz))).2
        rw [h1, List.attach_map_subtype_val]
      have hmem_wxs : ∀ r ∈ w :: x :: s, r ∈ maximalIdeal R := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hw_mem
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hx
          · exact hs_mem r hr
      have hreg_wxs : IsRegular R (w :: x :: s) := by
        refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem_wxs).mpr ?_
        rw [isWeaklyRegular_cons_iff R w (x :: s)]
        refine ⟨((isRegular_cons_iff R w tail).mp hreg_wt).1, ?_⟩
        have hwx : IsWeaklyRegular S_w ((x :: s).map (algebraMap R S_w)) := by
          simp only [List.map_cons]
          rw [isWeaklyRegular_cons_iff S_w (algebraMap R S_w x) (s.map (algebraMap R S_w))]
          refine ⟨hx_reg_w, ?_⟩
          have hsw : IsWeaklyRegular S_wx
              ((s.map (algebraMap R S_w)).map (algebraMap S_w S_wx)) := by
            rw [hs_map]; exact hsbar_reg.toIsWeaklyRegular
          rw [isWeaklyRegular_map_algebraMap_iff S_wx S_wx] at hsw
          exact (LinearEquiv.isWeaklyRegular_congr (quotSMulTopEquivQuot (algebraMap R S_w x)).symm
            (s.map (algebraMap R S_w))).mp hsw
        rw [isWeaklyRegular_map_algebraMap_iff S_w S_w] at hwx
        exact (LinearEquiv.isWeaklyRegular_congr (quotSMulTopEquivQuot w).symm (x :: s)).mp hwx
      have hperm_swap : List.Perm (w :: x :: s) (x :: w :: s) := List.Perm.swap x w s
      have hreg_xws : IsRegular R (x :: w :: s) :=
        IsLocalRing.isRegular_of_perm hreg_wxs hperm_swap
      have hmem_xws : ∀ r ∈ x :: w :: s, r ∈ maximalIdeal R :=
        fun r hr => hmem_wxs r (hperm_swap.symm.subset hr)
      exact isCMLocal_quot (by simp [hs_len]) hmem_xws hreg_xws hdimR

/-- Any system of parameters `hs` of length `n` in an `n`-dimensional CM local ring `R`
(with `ringKrullDim (R ⧸ Ideal.ofList hs) ≤ 0`) is `R`-regular. -/
theorem isCMLocal_isRegular_of_sop :
    ∀ (n : ℕ) {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      IsCMLocal R n → ∀ (hs : List R), hs.length = n →
      (∀ h ∈ hs, h ∈ maximalIdeal R) →
      ringKrullDim (R ⧸ Ideal.ofList hs) ≤ 0 →
      IsRegular R hs
  | 0, R, _, _, _, _, hs, hlen, _, _ => by
    cases hs with
    | nil => exact ⟨IsWeaklyRegular.nil R R, by simp [Ideal.ofList]⟩
    | cons _ _ => simp at hlen
  | n + 1, R, _, _, _, hcm, hs, hlen, hmem, hdim0 => by
    cases hs with
    | nil => simp at hlen
    | cons h tail =>
      have hlen' : tail.length = n := Nat.succ.inj hlen
      have hhm : h ∈ maximalIdeal R := hmem h List.mem_cons_self
      let S := R ⧸ Ideal.span ({h} : Set R)
      have : IsLocalRing S :=
        isLocalRing_quot (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
          (span_singleton_le_iff.mpr hhm))
      have hquot_iso :
          (S ⧸ Ideal.ofList (tail.map (algebraMap R S))) ≃+* (R ⧸ Ideal.ofList (h :: tail)) :=
        (Ideal.quotEquivOfEq (ideal_ofList_cons_map h tail)).trans
          (DoubleQuot.quotQuotEquivQuotOfLE
            (span_singleton_le_iff.mpr (Ideal.subset_span List.mem_cons_self)))
      have hdimS : ringKrullDim S ≤ (n : WithBot ℕ∞) := by
        classical
        let fs : Finset S := (tail.map (algebraMap R S)).toFinset
        have hfs_mem : (fs : Set S) ⊆ maximalIdeal S := by
          intro s hs
          simp only [fs, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hs
          rcases hs with ⟨u, hu, rfl⟩
          exact mem_maximalIdeal_quot (span_singleton_le_iff.mpr hhm) u
            (hmem u (List.mem_cons_of_mem h hu))
        have hfs_span : Ideal.span (fs : Set S) = Ideal.ofList (tail.map (algebraMap R S)) := by
          simp [fs, Ideal.ofList]
        have hkr := ringKrullDim_le_ringKrullDim_quotient_add_card fs (by intro u hu; rw [show Ring.jacobson S = maximalIdeal S from (Ideal.jacobson_bot.symm.trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top))]; exact hfs_mem hu)
        rw [hfs_span, ringKrullDim_eq_of_ringEquiv hquot_iso] at hkr
        have hcard : (fs.card : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
          Nat.cast_le.mpr ((List.toFinset_card_le (tail.map (algebraMap R S))).trans (by simp [hlen']))
        calc ringKrullDim S ≤ ringKrullDim (R ⧸ Ideal.ofList (h :: tail)) + fs.card := hkr
          _ ≤ 0 + (n : WithBot ℕ∞) := add_le_add hdim0 hcard
          _ = (n : WithBot ℕ∞) := zero_add _
      obtain ⟨hhreg, hcmS⟩ := isCMLocal_step n hcm hhm hdimS
      have hmemS : ∀ s ∈ tail.map (algebraMap R S), s ∈ maximalIdeal S := by
        intro s hs; rcases List.mem_map.mp hs with ⟨u, hu, rfl⟩
        exact mem_maximalIdeal_quot (span_singleton_le_iff.mpr hhm) u
          (hmem u (List.mem_cons_of_mem h hu))
      have hdim0S : ringKrullDim (S ⧸ Ideal.ofList (tail.map (algebraMap R S))) ≤ 0 := by
        rwa [ringKrullDim_eq_of_ringEquiv hquot_iso]
      have hreg_tail : IsRegular S (tail.map (algebraMap R S)) :=
        isCMLocal_isRegular_of_sop n hcmS _ (by simp [hlen']) hmemS hdim0S
      refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).mpr ?_
      rw [isWeaklyRegular_cons_iff R h tail]
      refine ⟨hhreg, ?_⟩
      have hw := hreg_tail.toIsWeaklyRegular
      rw [isWeaklyRegular_map_algebraMap_iff S S tail] at hw
      exact (LinearEquiv.isWeaklyRegular_congr (quotSMulTopEquivQuot h).symm tail).mp hw

/-- Miracle Freeness: if `A` is a Noetherian local ring with `maximalIdeal A = Ideal.ofList ws`
and `M` is a finitely generated `A`-module on which `ws` is weakly regular, then `Module.Free A M`. -/
theorem miracle_free :
    ∀ (k : ℕ) {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      (ws : List A) (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M],
      ws.length = k →
      Ideal.ofList ws = maximalIdeal A →
      IsWeaklyRegular M ws →
      Module.Free A M
  | 0, A, _, _, _, ws, M, _, _, _, hlen, hmax, _ => by
    cases ws with
    | cons _ _ => simp at hlen
    | nil =>
      have hbot : maximalIdeal A = ⊥ := by simpa [Ideal.ofList] using hmax.symm
      have hbm : (⊥ : Ideal A).IsMaximal := hbot ▸ maximalIdeal.isMaximal A
      have hisf : IsField A := MulEquiv.isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient ⊥).mp hbm)
        (RingEquiv.quotientBot A).symm.toMulEquiv
      let _ : Field A := hisf.toField
      exact Module.Free.of_divisionRing A M
  | k + 1, A, _, _, _, ws, M, _, _, _, hlen, hmax, hreg => by
    cases ws with
    | nil => simp at hlen
    | cons w tail =>
      have hw_max : w ∈ maximalIdeal A := by
        rw [← hmax]; exact Ideal.subset_span List.mem_cons_self
      have hw_jac : w ∈ (⊥ : Ideal A).jacobson := by
        rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      have hcons := (isWeaklyRegular_cons_iff M w tail).mp hreg
      let A' := A ⧸ Ideal.span ({w} : Set A)
      have : IsLocalRing A' :=
        isLocalRing_quot (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
          (span_singleton_le_iff.mpr hw_max))
      have hmax' : Ideal.ofList (tail.map (algebraMap A A')) = maximalIdeal A' := by
        apply le_antisymm
        · rw [Ideal.ofList, Ideal.span_le]
          intro s hs
          rcases List.mem_map.mp hs with ⟨u, hu, rfl⟩
          refine mem_maximalIdeal_quot (span_singleton_le_iff.mpr hw_max) u ?_
          rw [← hmax]; exact Ideal.subset_span (List.mem_cons_of_mem w hu)
        · intro s hs
          rcases Ideal.Quotient.mk_surjective s with ⟨u, rfl⟩
          have hum : u ∈ maximalIdeal A := by
            by_contra hnu
            rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hnu
            exact ((mem_maximalIdeal _).mp hs) (hnu.map (algebraMap A A').toMonoidHom)
          rw [← hmax] at hum
          exact (ideal_ofList_cons_map w tail).symm ▸ Ideal.mem_map_of_mem _ hum
      have hreg' : IsWeaklyRegular (QuotSMulTop w M) (tail.map (algebraMap A A')) := by
        rw [isWeaklyRegular_map_algebraMap_iff A' (QuotSMulTop w M) tail]
        exact hcons.2
      have : Module.Finite A (QuotSMulTop w M) := inferInstance
      have : Module.Finite A' (QuotSMulTop w M) :=
        Module.Finite.of_restrictScalars_finite A A' (QuotSMulTop w M)
      have : Module.Free A' (QuotSMulTop w M) :=
        miracle_free k (tail.map (algebraMap A A')) (QuotSMulTop w M)
          (by simp [Nat.succ.inj hlen]) hmax' hreg'
      have : Module.FinitePresentation A M :=
        Module.finitePresentation_of_finite A M
      exact (Module.free_quotSMulTop_iff_free A M hw_jac hcons.1).mp inferInstance

/-- For a finite free module `M` over a local ring `A`, `Module.finrank A M` equals
`Module.length (A ⧸ maximalIdeal A) (M ⧸ (maximalIdeal A) • ⊤)`. -/
lemma finrank_free_eq_quot_length (A M : Type*) [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Free A M]
    (k : Type*) [Field k] [Algebra A k]
    (hsurj_k : Function.Surjective (algebraMap A k))
    (hker_k : RingHom.ker (algebraMap A k) = maximalIdeal A)
    (Q : Type*) [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower A k Q]
    (π : M →ₗ[A] Q) (hπ_surj : Function.Surjective π)
    (hπ_ker : LinearMap.ker π = (maximalIdeal A) • (⊤ : Submodule A M)) :
    (Module.finrank A M : ℕ∞) = Module.length k Q := by
  have : StrongRankCondition A := commRing_strongRankCondition A
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := A) (M := M)
  have : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  let Φ : M →ₗ[A] (ι → k) :=
    { toFun := fun m i => algebraMap A k (b.repr m i)
      map_add' := fun x y => by ext i; simp [map_add]
      map_smul' := fun a x => by ext i; simp [Algebra.smul_def] }
  have hsurj : Function.Surjective Φ := fun f => by
    choose a ha using fun i => hsurj_k (f i)
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm a), funext fun i => ?_⟩
    change algebraMap A k (b.repr (b.repr.symm (Finsupp.equivFunOnFinite.symm a)) i) = f i
    rw [LinearEquiv.apply_symm_apply]; exact ha i
  have hker : LinearMap.ker Φ = (maximalIdeal A) • (⊤ : Submodule A M) := by
    ext m; constructor
    · intro hm
      have hmi : ∀ i : ι, b.repr m i ∈ maximalIdeal A := fun i => by
        rw [← hker_k]; exact congrFun hm i
      rw [← b.sum_repr m]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem_smul (hmi i) Submodule.mem_top
    · intro hm
      refine Submodule.smul_induction_on hm (fun a ha x _ => ?_) (fun x y hx hy => ?_)
      · ext i
        change algebraMap A k (b.repr (a • x) i) = 0
        have ha0 : algebraMap A k a = 0 := by rwa [← hker_k] at ha
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, ha0, zero_mul]
      · change Φ (x + y) = 0; change Φ x = 0 at hx; change Φ y = 0 at hy
        rw [map_add, hx, hy, add_zero]
  let eA : Q ≃ₗ[A] (ι → k) :=
    (LinearMap.quotKerEquivOfSurjective π hπ_surj).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hπ_ker.trans hker.symm)).trans
        (LinearMap.quotKerEquivOfSurjective Φ hsurj))
  let ek : Q ≃ₗ[k] (ι → k) :=
    { eA with
      map_smul' := fun c x => by
        rcases hsurj_k c with ⟨a, rfl⟩
        change eA (algebraMap A k a • x) = algebraMap A k a • eA x
        rw [IsScalarTower.algebraMap_smul k a x, eA.map_smul]
        ext i; simp [Algebra.smul_def] }
  rw [Module.finrank_eq_card_basis b, LinearEquiv.length_eq ek, Module.length_eq_rank, rank_fun']
  simp

/-! ### Artinian localization and Jordan-Hölder degree decomposition -/

/-- Every commutative Artinian ring `T` is isomorphic as a `T`-algebra to the finite product
`∏ M : MaximalSpectrum T, Localization.AtPrime M.asIdeal`. -/
noncomputable def artinianEquivPiLocalization (T : Type*) [CommRing T] [IsArtinianRing T] :
    T ≃ₐ[T] (∀ M : MaximalSpectrum T, Localization.AtPrime M.asIdeal) := by
  classical
  have : Finite (MaximalSpectrum T) := inferInstance
  let _ : Fintype (MaximalSpectrum T) := Fintype.ofFinite (MaximalSpectrum T)
  let φ : T →ₐ[T] (∀ M : MaximalSpectrum T, Localization.AtPrime M.asIdeal) :=
    AlgHom.pi fun M => Algebra.ofId T (Localization.AtPrime M.asIdeal)
  refine AlgEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    suffices ∀ z : T, φ z = 0 → z = 0 from sub_eq_zero.mp (this (x - y) (by simp [map_sub, hxy]))
    intro z hz
    let ann : Ideal T := (⊥ : Ideal T).colon {z}
    have htop : ann = ⊤ := by
      by_contra hne
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal ann hne
      have hzM : algebraMap T (Localization.AtPrime M) z = 0 := congrFun hz ⟨M, hMmax⟩
      rw [IsLocalization.map_eq_zero_iff M.primeCompl] at hzM
      rcases hzM with ⟨s, hs⟩
      exact s.2 (hle (by rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul]; exact hs))
    have h1 : (1 : T) ∈ ann := htop ▸ Submodule.mem_top
    rwa [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul, one_mul] at h1
  · -- Nilradical of a Noetherian ring is nilpotent (`(nilradical T)^N = ⊥`)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (nilradical T) ^ N = ⊥ := by
      have hfg : (nilradical T).FG := (IsNoetherian.noetherian (nilradical T))
      rcases Ideal.exists_radical_pow_le_of_fg (⊥ : Ideal T) (by simpa [nilradical] using hfg)
        with ⟨N, hN⟩
      exact ⟨N, le_bot_iff.mp hN⟩
    have hle_nil : (∏ M : MaximalSpectrum T, M.asIdeal) ≤ nilradical T := by
      intro a ha
      change IsNilpotent a
      change a ∈ (⊥ : Ideal T).radical
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      intro P ⟨_, hPp⟩
      have hPm : P.IsMaximal := Ideal.IsPrime.isMaximal' hPp
      exact (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ (⟨P, hPm⟩ : MaximalSpectrum T)))) ha
    have hpow0 : (∏ M : MaximalSpectrum T, M.asIdeal ^ (N + 1)) = ⊥ := by
      have hpp : (∏ M : MaximalSpectrum T, M.asIdeal ^ (N + 1)) =
          (∏ M : MaximalSpectrum T, M.asIdeal) ^ (N + 1) :=
        Finset.prod_pow (Finset.univ : Finset (MaximalSpectrum T)) (N + 1)
          (fun M : MaximalSpectrum T => M.asIdeal)
      rw [eq_bot_iff, hpp, ← hN]
      exact (pow_le_pow_left' hle_nil (N + 1)).trans (Ideal.pow_le_pow_right (Nat.le_succ N))
    have hkill : ∀ (M : MaximalSpectrum T), ∀ u ∈ M.asIdeal ^ (N + 1),
        algebraMap T (Localization.AtPrime M.asIdeal) u = 0 := by
      intro M u hu
      have hnot : ¬ ((∏ M' ∈ Finset.univ.erase M, M'.asIdeal ^ (N + 1)) ≤ M.asIdeal) := by
        intro hle
        obtain ⟨M', hM'mem, hM'le⟩ := (Ideal.IsPrime.prod_le (hp := M.isMaximal.isPrime)).mp hle
        have hM'le' : M'.asIdeal ≤ M.asIdeal := M.isMaximal.isPrime.le_of_pow_le hM'le
        have hMeq : M' = M := MaximalSpectrum.ext (M'.isMaximal.eq_of_le M.isMaximal.ne_top hM'le')
        exact (Finset.mem_erase.mp hM'mem).1 hMeq
      rcases Set.not_subset.mp hnot with ⟨s, hs, hsnot⟩
      rw [IsLocalization.map_eq_zero_iff M.asIdeal.primeCompl]
      refine ⟨⟨s, hsnot⟩, ?_⟩
      have hmul : s * u ∈ ∏ M' : MaximalSpectrum T, M'.asIdeal ^ (N + 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ M), mul_comm]
        exact Ideal.mul_mem_mul hs hu
      rwa [hpow0, Ideal.mem_bot] at hmul
    intro y
    have hlocal : ∀ M : MaximalSpectrum T, ∃ t : T,
        algebraMap T (Localization.AtPrime M.asIdeal) t = y M := by
      intro M
      obtain ⟨⟨a, s⟩, hmk'⟩ := IsLocalization.surj M.asIdeal.primeCompl (y M)
      have hmk : IsLocalization.mk' (Localization.AtPrime M.asIdeal) a s = y M :=
        (IsLocalization.eq_mk'_iff_mul_eq.mpr hmk').symm
      have hcop : Ideal.span ({s.1} : Set T) ⊔ M.asIdeal ^ (N + 1) = ⊤ := by
        by_contra hne
        obtain ⟨Q, hQm, hle⟩ := Ideal.exists_le_maximal _ hne
        have hQp : Q.IsPrime := hQm.isPrime
        have hMeq : M.asIdeal = Q :=
          M.isMaximal.eq_of_le hQm.ne_top (hQp.le_of_pow_le (le_sup_right.trans hle))
        have h1 : s.1 ∈ Q := span_singleton_le_iff.mp (le_sup_left.trans hle); have h2 : s.1 ∈ (M.asIdeal : Set T) := hMeq.symm ▸ h1; exact s.2 h2
      rcases Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop) with ⟨u, hu, v, hv, huv⟩
      rw [Ideal.mem_span_singleton] at hu
      rcases hu with ⟨b, rfl⟩
      refine ⟨a * b, ?_⟩
      rw [← hmk, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
      have h1 : a * b * s.1 = a - a * v := by
        have hsb : s.1 * b = 1 - v := eq_sub_of_add_eq huv
        calc a * b * s.1 = a * (s.1 * b) := by ring
          _ = a * (1 - v) := by rw [hsb]
          _ = a - a * v := by ring
      rw [h1, map_sub, hkill M (a * v) (Ideal.mul_mem_left _ a hv), sub_zero]
    choose t ht using hlocal
    have hcop : Pairwise (Function.onFun IsCoprime fun M : MaximalSpectrum T =>
        M.asIdeal ^ (N + 1)) := by
      intro M₁ M₂ hne
      change IsCoprime (M₁.asIdeal ^ (N + 1)) (M₂.asIdeal ^ (N + 1))
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      obtain ⟨Q, hQm, hle⟩ := Ideal.exists_le_maximal _ hnt
      have hQp : Q.IsPrime := hQm.isPrime
      have h1 : M₁.asIdeal = Q :=
        M₁.isMaximal.eq_of_le hQm.ne_top (hQp.le_of_pow_le (le_sup_left.trans hle))
      have h2 : M₂.asIdeal = Q :=
        M₂.isMaximal.eq_of_le hQm.ne_top (hQp.le_of_pow_le (le_sup_right.trans hle))
      exact hne (MaximalSpectrum.ext (h1.trans h2.symm))
    obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal
      (I := fun M : MaximalSpectrum T => M.asIdeal ^ (N + 1)) hcop t
    refine ⟨x, funext fun M => ?_⟩
    have h0 := hkill M (x - t M) (hx M)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans (ht M)

/-- If `R` is a Noetherian commutative ring that is a finite free module over an integral domain `A`,
then every `P ∈ minimalPrimes R` is disjoint from `algebraMap A R '' (nonZeroDivisors A)`. -/
lemma minimalPrime_disjoint_algebraMap_nzd (A R : Type*) [CommRing A] [IsDomain A]
    [CommRing R] [IsNoetherianRing R] [Algebra A R] [Module.Free A R]
    {P : Ideal R} (hP : P ∈ minimalPrimes R) {a : A} (ha : a ≠ 0) :
    algebraMap A R a ∉ P := by
  intro haP
  have : P.IsPrime := hP.1.1
  -- In `Localization.AtPrime P`, `P` is the unique prime ideal, so `algebraMap R R_P (algebraMap A R a)` is nilpotent!
  have hnil : IsNilpotent (algebraMap R (Localization.AtPrime P) (algebraMap A R a)) := by
    rw [← mem_nilradical, nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro Q ⟨_, hQp⟩
    let Q₀ : Ideal R := Q.comap (algebraMap R (Localization.AtPrime P))
    have hQ₀p : Q₀.IsPrime := hQp.comap _
    have hQ₀le : Q₀ ≤ P := fun r hr => by
      by_contra hrP
      have hu : IsUnit (algebraMap R (Localization.AtPrime P) r) :=
        IsLocalization.map_units (Localization.AtPrime P) (⟨r, hrP⟩ : P.primeCompl)
      exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q hr hu)
    have hPeq : P = Q₀ := le_antisymm (hP.2 ⟨hQ₀p, bot_le⟩ hQ₀le) hQ₀le
    have : algebraMap A R a ∈ Q₀ := hPeq ▸ haP
    exact this
  rcases hnil with ⟨k, hk⟩
  rw [← map_pow, IsLocalization.map_eq_zero_iff P.primeCompl] at hk
  rcases hk with ⟨s, hs⟩
  have hsmul : (a ^ k) • (s.1 : R) = 0 := by
    rw [Algebra.smul_def, map_pow, mul_comm]; exact hs
  -- Since `R` is free over domain `A`, `R` is `A`-torsion-free!
  have hak : a ^ k ≠ 0 := pow_ne_zero k ha
  let b := Module.Free.chooseBasis A R
  have hs0 : (s.1 : R) = 0 := b.repr.injective (by
    ext i
    have hi : a ^ k * b.repr s.1 i = 0 := by
      have := congrArg (fun x => b.repr x i) hsmul
      simpa using this
    simpa using (mul_eq_zero.mp hi).resolve_left hak)
  exact s.2 (hs0 ▸ P.zero_mem)

/-- Induced `Algebra (FractionRing A) (FractionRing (R ⧸ P))` when `algebraMap A R a ∉ P` for `a ≠ 0`. -/
noncomputable def residueFieldAlgOfDisjoint (A R : Type*) [CommRing A] [IsDomain A]
    [CommRing R] [Algebra A R] (P : Ideal R) [P.IsPrime]
    (hdisj : ∀ a : A, a ≠ 0 → algebraMap A R a ∉ P) :
    RingHom (FractionRing A) (FractionRing (R ⧸ P)) :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp
    ((Ideal.Quotient.mk P).comp (algebraMap A R))) fun y => by
    have hy0 : (y : A) ≠ 0 := nonZeroDivisors.ne_zero y.2
    have hq0 : Ideal.Quotient.mk P (algebraMap A R y.1) ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hdisj y.1 hy0
    have hnz : Ideal.Quotient.mk P (algebraMap A R y.1) ∈ nonZeroDivisors (R ⧸ P) :=
      mem_nonZeroDivisors_of_ne_zero hq0
    exact isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))) (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))) hnz)

/-- Induced ring hom `FractionRing A →+* Localization.AtPrime P` when `P` avoids `A \ {0}`. -/
noncomputable def locAtPrimeHomOfDisjoint (A R : Type*) [CommRing A] [IsDomain A]
    [CommRing R] [Algebra A R] (P : Ideal R) [P.IsPrime]
    (hdisj : ∀ a : A, a ≠ 0 → algebraMap A R a ∉ P) :
    FractionRing A →+* Localization.AtPrime P :=
  IsLocalization.lift (M := nonZeroDivisors A)
    (g := (algebraMap R (Localization.AtPrime P)).comp (algebraMap A R)) fun y =>
    IsLocalization.map_units (Localization.AtPrime P)
      (⟨algebraMap A R y.1, hdisj y.1 (nonZeroDivisors.ne_zero y.2)⟩ : P.primeCompl)

/-- **Master Jordan-Hölder Degree Formula** for a finite free Noetherian algebra `R` over a domain `A`:
`Module.finrank A R = ∑ P ∈ (minimalPrimes R), length_{R_P}(R_P) * [Frac(R/P) : Frac(A)]` in `ℕ∞`,
with every `[Frac(R/P) : Frac(A)]` positive and finite!
Over a field `K` and a commutative local `K`-algebra `B`, with `ResidueField B` given the
induced `K`-algebra structure, `Module.length K B = Module.length B B * Module.length K (ResidueField B)`. -/
lemma localRing_length_over_field (K B : Type*) [Field K] [CommRing B] [IsLocalRing B]
    [Algebra K B] :
    letI : Algebra K (ResidueField B) := ((IsLocalRing.residue B).comp (algebraMap K B)).toAlgebra
    Module.length K B = Module.length B B * Module.length K (ResidueField B) := by
  let _ : Algebra K (ResidueField B) := ((IsLocalRing.residue B).comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B (ResidueField B) := IsScalarTower.of_algebraMap_eq' rfl
  have hrs := IsLocalRing.length_restrictScalars (A := K) (B := B) (M := B)
  have hkK : Module.length (ResidueField K) (ResidueField B) = Module.length K (ResidueField B) := by
    let eK : K ≃+* ResidueField K := RingEquiv.ofBijective (IsLocalRing.residue K)
      ⟨RingHom.injective _, Ideal.Quotient.mk_surjective⟩
    let oiso : Submodule (ResidueField K) (ResidueField B) ≃o Submodule K (ResidueField B) :=
      { toFun := fun N =>
          { N.toAddSubmonoid with smul_mem' := fun c x hx => N.smul_mem (eK c) hx }
        invFun := fun N =>
          { N.toAddSubmonoid with
            smul_mem' := fun c x hx => by
              rcases eK.surjective c with ⟨a, rfl⟩
              exact N.smul_mem a hx }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    unfold Module.length; congr 1; exact Order.krullDim_eq_of_orderIso oiso
  rwa [hkK] at hrs

theorem finrank_eq_sum_minimalPrimes (A R : Type*) [CommRing A] [IsDomain A]
    [CommRing R] [IsNoetherianRing R] [Algebra A R] [Module.Finite A R] [Module.Free A R] :
    let hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    ∃ d : Ideal R → ℕ,
      (∀ P (hP : P ∈ minimalPrimes R),
        haveI : P.IsPrime := hP.1.1
        letI : Algebra (FractionRing A) (FractionRing (R ⧸ P)) :=
          (residueFieldAlgOfDisjoint A R P
            (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha)).toAlgebra
        0 < d P ∧ FiniteDimensional (FractionRing A) (FractionRing (R ⧸ P)) ∧
        d P = Module.finrank (FractionRing A) (FractionRing (R ⧸ P))) ∧
      (Module.finrank A R : ℕ∞) =
        ∑ P ∈ hfin.toFinset.attach,
          (haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).1.1
           Module.length (Localization.AtPrime P.1) (Localization.AtPrime P.1) * (d P.1 : ℕ∞)) := by
  classical
  intro hfin
  let K := FractionRing A
  -- Base-change `T := K ⊗[A] R` = localization of `R` at `S' = algebraMapSubmonoid R (nonZeroDivisors A)`!
  let S' : Submonoid R := Algebra.algebraMapSubmonoid R (nonZeroDivisors A)
  let T := Localization S'
  let fAT : A →+* T := (algebraMap R T).comp (algebraMap A R)
  let fKT : K →+* T := IsLocalization.lift (M := nonZeroDivisors A) (g := fAT) fun y =>
    IsLocalization.map_units T (⟨algebraMap A R y.1, ⟨y.1, y.2, rfl⟩⟩ : S')
  let _ : Algebra K T := fKT.toAlgebra
  have : IsScalarTower A K T := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap R T (algebraMap A R a) = fKT (algebraMap A K a)
    exact (IsLocalization.lift_eq (S := K) (M := nonZeroDivisors A) (g := fAT) _ a).symm
  -- Show `finrank K T = finrank A R` by lifting the finite `A`-basis of `R` to a `K`-basis of `T`!

  have : StrongRankCondition A := commRing_strongRankCondition A
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := A) (M := R)
  have : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  have hbT_li : LinearIndependent K (fun i : ι => algebraMap R T (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Clear denominators of `c : ι → K`: find `s ∈ nonZeroDivisors A` and `a : ι → A` with `c i = mk' K (a i) s`
    obtain ⟨s, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) c
    have hsum : algebraMap R T (∑ i : ι, (Classical.choose (ha i)) • b i) = 0 := by
      have hsc : algebraMap A K s.1 • (∑ i : ι, c i • algebraMap R T (b i)) = 0 := by
        rw [hc, smul_zero]
      rw [Finset.smul_sum] at hsc
      rw [map_sum, ← hsc]
      refine Finset.sum_congr rfl fun i _ => ?_
      let ai : A := Classical.choose (ha i)
      have hspec' : algebraMap A K s.1 * c i = algebraMap A K ai := by
        rw [← Algebra.smul_def]; exact (Classical.choose_spec (ha i)).symm
      have hsc_i : algebraMap A K s.1 • (c i • algebraMap R T (b i)) =
          (algebraMap A K s.1 * c i) • algebraMap R T (b i) := smul_smul _ _ _
      change algebraMap R T (ai • b i) = _
      rw [hsc_i, hspec', Algebra.smul_def, map_mul, Algebra.smul_def]; congr 1
      exact (IsLocalization.lift_eq (S := K) (M := nonZeroDivisors A) (g := fAT) _ ai).symm
    rw [IsLocalization.map_eq_zero_iff S'] at hsum
    rcases hsum with ⟨⟨_, t, ht, rfl⟩, hmul⟩
    have hsmul : ∑ i : ι, (t * Classical.choose (ha i)) • b i = 0 := by
      have : t • (∑ i : ι, Classical.choose (ha i) • b i) = 0 := by
        rw [Algebra.smul_def]; exact hmul
      rw [Finset.smul_sum] at this
      simpa only [smul_smul] using this
    have hall0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsmul
    intro i
    have hai0 : Classical.choose (ha i) = 0 :=
      (mul_eq_zero.mp (hall0 i)).resolve_left (nonZeroDivisors.ne_zero ht)
    have hspec : algebraMap A K s.1 * c i = 0 := by
      have := (Classical.choose_spec (ha i)).symm; rwa [hai0, map_zero, Algebra.smul_def] at this
    have hsK : algebraMap A K s.1 ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors (algebraMap A K) (IsFractionRing.injective A K) s.2
    exact (mul_eq_zero.mp hspec).resolve_left hsK
  have hbT_span : Submodule.span K (Set.range fun i : ι => algebraMap R T (b i)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨⟨r, sR⟩, hrx⟩ := IsLocalization.surj S' x
    rcases sR.2 with ⟨s, hs, hsR⟩
    have hsK : IsUnit (algebraMap A K s) :=
      isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors (algebraMap A K)
        (IsFractionRing.injective A K) hs)
    rcases hsK.exists_left_inv with ⟨sinv, hsinv⟩
    have hreq : r = ∑ i : ι, (b.repr r i) • b i := (b.sum_repr r).symm
    have hxeq : x = ∑ i : ι, (sinv * algebraMap A K (b.repr r i)) • algebraMap R T (b i) := by
      have husT : IsUnit (algebraMap R T (algebraMap A R s)) :=
        IsLocalization.map_units T (⟨algebraMap A R s, ⟨s, hs, rfl⟩⟩ : S')
      apply husT.mul_right_cancel
      have hlhs : x * algebraMap R T (algebraMap A R s) = algebraMap R T r := by
        rw [hsR]; exact hrx
      rw [hlhs]; symm
      have hmul : (∑ i : ι, (sinv * algebraMap A K (b.repr r i)) • algebraMap R T (b i)) *
          algebraMap R T (algebraMap A R s) =
          algebraMap A K s • ∑ i : ι, (sinv * algebraMap A K (b.repr r i)) •
            algebraMap R T (b i) := by
        rw [Algebra.smul_def, mul_comm]; congr 1
        exact (IsLocalization.lift_eq (S := K) (M := nonZeroDivisors A) (g := fAT) _ s).symm
      rw [hmul, Finset.smul_sum]
      conv_rhs => rw [hreq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_assoc, smul_eq_mul, ← mul_assoc, mul_comm (algebraMap A K s) sinv, hsinv, one_mul]
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; congr 1
      exact IsLocalization.lift_eq (S := K) (M := nonZeroDivisors A) (g := fAT) _ _
    rw [hxeq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bT : Module.Basis ι K T := Module.Basis.mk hbT_li hbT_span.ge
  have : FiniteDimensional K T := Module.Finite.of_basis bT
  have : IsArtinianRing T := isArtinian_of_tower K inferInstance
  have : Finite (MaximalSpectrum T) := inferInstance
  let _ : Fintype (MaximalSpectrum T) := Fintype.ofFinite (MaximalSpectrum T)
  have hlen_T : (Module.finrank A R : ℕ∞) = Module.length K T := by
    rw [Module.finrank_eq_card_basis b, Module.length_eq_rank, ← bT.mk_eq_rank'', Cardinal.mk_fintype]; simp
  -- Decompose `T ≃ₗ[K] ∏ M : MaximalSpectrum T, Localization.AtPrime M.asIdeal`!
  let eArt := artinianEquivPiLocalization T
  let eArtK : T ≃ₗ[K] (∀ M : MaximalSpectrum T, Localization.AtPrime M.asIdeal) :=
    { eArt.toEquiv with
      map_add' := map_add eArt
      map_smul' := fun c x => by
        change eArt (algebraMap K T c • x) = c • eArt x
        rw [map_smul eArt]; ext M; exact (IsScalarTower.algebraMap_smul T c (eArt x M)) }
  have hlen_pi : Module.length K T =
      ∑ M : MaximalSpectrum T, Module.length K (Localization.AtPrime M.asIdeal) := by
    rw [LinearEquiv.length_eq eArtK]
    -- Finite product length = sum of lengths
    let V : MaximalSpectrum T → Type _ := fun M => Localization.AtPrime M.asIdeal
    have hfinset : ∀ (s : Finset (MaximalSpectrum T)),
        Module.length K (∀ M : s, V M.1) = ∑ M ∈ s, Module.length K (V M) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        have : Subsingleton (∀ M : (∅ : Finset (MaximalSpectrum T)), V M.1) :=
          ⟨fun f g => funext fun M => absurd M.2 (Finset.notMem_empty _)⟩
        exact Module.length_eq_zero_iff.mpr this
      | insert a s has ih =>
        let eIns : (∀ M : (insert a s : Finset (MaximalSpectrum T)), V M.1) ≃ₗ[K]
            V a × (∀ M : s, V M.1) :=
          { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
              fun M => f ⟨M.1, Finset.mem_insert_of_mem M.2⟩)
            invFun := fun p M => if h : M.1 = a then Eq.recOn (motive := fun x _ => V x) h.symm p.1 else
              p.2 ⟨M.1, (Finset.mem_insert.mp M.2).resolve_left h⟩
            left_inv := fun f => funext fun ⟨M, hM⟩ => by
              dsimp; by_cases h : M = a
              · subst h; exact dif_pos rfl
              · exact dif_neg h
            right_inv := fun ⟨v, g⟩ => Prod.ext (dif_pos rfl) (funext fun ⟨M, hM⟩ => by
              have hne : M ≠ a := fun h => has (h ▸ hM)
              exact dif_neg hne)
            map_add' := fun p q => by
              ext ⟨M, hM⟩; dsimp; by_cases h : M = a
              · subst h; rfl
              · rfl
            map_smul' := fun c p => by
              ext ⟨M, hM⟩; dsimp; by_cases h : M = a
              · subst h; rfl
              · rfl }
        rw [LinearEquiv.length_eq eIns, Module.length_prod, ih, Finset.sum_insert has]
    let eUniv : (∀ M : MaximalSpectrum T, V M) ≃ₗ[K]
        (∀ M : (Finset.univ : Finset (MaximalSpectrum T)), V M.1) :=
      { toFun := fun f M => f M.1
        invFun := fun f M => f ⟨M, Finset.mem_univ M⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.length_eq eUniv, hfinset Finset.univ]
  -- Bijection `MaximalSpectrum T ≃ hfin.toFinset` via `comap (algebraMap R T)`!
  have hcomap_min : ∀ M : MaximalSpectrum T, M.asIdeal.comap (algebraMap R T) ∈ minimalPrimes R := by
    intro M
    let P := M.asIdeal.comap (algebraMap R T)
    have hPp : P.IsPrime := M.isMaximal.isPrime.comap _
    have hdisj : Disjoint (S' : Set R) (P : Set R) :=
      ((IsLocalization.isPrime_iff_isPrime_disjoint S' T M.asIdeal).mp M.isMaximal.isPrime).2
    refine ⟨⟨hPp, bot_le⟩, fun Q ⟨hQp, _⟩ hQP => ?_⟩
    have hdisjQ : Disjoint (S' : Set R) (Q : Set R) :=
      Set.disjoint_of_subset_right hQP hdisj
    let QT : Ideal T := Q.map (algebraMap R T)
    have hQTp : QT.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint S' T Q hQp hdisjQ
    have hQTm : QT.IsMaximal := Ideal.IsPrime.isMaximal' hQTp
    have hQTle : QT ≤ M.asIdeal := Ideal.map_le_iff_le_comap.mpr hQP
    have hQTeq : QT = M.asIdeal := hQTm.eq_of_le M.isMaximal.ne_top hQTle
    have hcQ : QT.comap (algebraMap R T) = Q :=
      IsLocalization.under_map_of_isPrime_disjoint S' T hQp hdisjQ
    rw [← hcQ, hQTeq]
  have hmap_max : ∀ P (hP : P ∈ minimalPrimes R),
      (P.map (algebraMap R T)).IsMaximal := by
    intro P hP
    have hdisj : Disjoint (S' : Set R) (P : Set R) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩
      exact minimalPrime_disjoint_algebraMap_nzd A R hP (nonZeroDivisors.ne_zero ha)
    exact Ideal.IsPrime.isMaximal'
      (IsLocalization.isPrime_of_isPrime_disjoint S' T P hP.1.1 hdisj)
  let bij : MaximalSpectrum T ≃ hfin.toFinset :=
    { toFun := fun M => ⟨M.asIdeal.comap (algebraMap R T), hfin.mem_toFinset.mpr (hcomap_min M)⟩
      invFun := fun P => ⟨P.1.map (algebraMap R T), hmap_max P.1 (hfin.mem_toFinset.mp P.2)⟩
      left_inv := fun M => MaximalSpectrum.ext (IsLocalization.map_under S' T M.asIdeal)
      right_inv := fun ⟨P, hP⟩ => Subtype.ext (by
        have hPm := hfin.mem_toFinset.mp hP
        have hdisj : Disjoint (S' : Set R) (P : Set R) := by
          rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩
          exact minimalPrime_disjoint_algebraMap_nzd A R hPm (nonZeroDivisors.ne_zero ha)
        exact IsLocalization.under_map_of_isPrime_disjoint S' T hPm.1.1 hdisj) }
  -- For each `M : MaximalSpectrum T` with `P = bij M`, `Localization.AtPrime M.asIdeal ≃+* Localization.AtPrime P`
  -- (compatible with `K`-algebra structure!)
  have hloc_iso : ∀ M : MaximalSpectrum T,
      let P := (bij M).1
      let hP : P ∈ minimalPrimes R := hfin.mem_toFinset.mp (bij M).2
      let _ : P.IsPrime := hP.1.1
      let _ : Algebra K (Localization.AtPrime P) :=
        (locAtPrimeHomOfDisjoint A R P
          (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha)).toAlgebra
      Nonempty (Localization.AtPrime M.asIdeal ≃ₐ[K] Localization.AtPrime P) := by
    intro M P hP _ _
    have hS'_sub : S' ≤ P.primeCompl := by
      rintro _ ⟨a, ha, rfl⟩
      exact minimalPrime_disjoint_algebraMap_nzd A R hP (nonZeroDivisors.ne_zero ha)
    let toRP : T →+* Localization.AtPrime P :=
      IsLocalization.lift (M := S') (g := algebraMap R (Localization.AtPrime P)) fun y =>
        IsLocalization.map_units (Localization.AtPrime P) (⟨y.1, hS'_sub y.2⟩ : P.primeCompl)
    let fwd : Localization.AtPrime M.asIdeal →+* Localization.AtPrime P :=
      IsLocalization.lift (M := M.asIdeal.primeCompl) (g := toRP) fun y => by
        obtain ⟨⟨r, s⟩, hrs'⟩ := IsLocalization.surj S' y.1
        have hrs : IsLocalization.mk' T r s = y.1 := (IsLocalization.eq_mk'_iff_mul_eq.mpr hrs').symm
        have hrP : r ∉ P := fun hr => y.2 (by
          rw [← hrs, IsLocalization.mk'_eq_mul_mk'_one]
          exact Ideal.mul_mem_right _ M.asIdeal hr)
        have hto : toRP y.1 * algebraMap R (Localization.AtPrime P) s.1 =
            algebraMap R (Localization.AtPrime P) r := by
          rw [← hrs]
          have : toRP (algebraMap R T s.1) = algebraMap R (Localization.AtPrime P) s.1 :=
            IsLocalization.lift_eq (M := S') _ s.1
          rw [← this, ← map_mul, IsLocalization.mk'_spec]
          exact IsLocalization.lift_eq (M := S') _ r
        have hus : IsUnit (algebraMap R (Localization.AtPrime P) s.1) :=
          IsLocalization.map_units (Localization.AtPrime P) (⟨s.1, hS'_sub s.2⟩ : P.primeCompl)
        have hur : IsUnit (algebraMap R (Localization.AtPrime P) r) :=
          IsLocalization.map_units (Localization.AtPrime P) (⟨r, hrP⟩ : P.primeCompl)
        rcases hur.exists_right_inv with ⟨rinv, hrinv⟩
        exact IsUnit.of_mul_eq_one (algebraMap R (Localization.AtPrime P) s.1 * rinv)
          (by rw [← mul_assoc, hto, hrinv])
    let bwd : Localization.AtPrime P →+* Localization.AtPrime M.asIdeal :=
      IsLocalization.lift (M := P.primeCompl)
        (g := (algebraMap T (Localization.AtPrime M.asIdeal)).comp (algebraMap R T)) fun y =>
        IsLocalization.map_units (Localization.AtPrime M.asIdeal) (⟨algebraMap R T y.1, y.2⟩ : M.asIdeal.primeCompl)
    have hfb : fwd.comp bwd = RingHom.id _ := by
      apply IsLocalization.ringHom_ext P.primeCompl
      ext r; simp [fwd, bwd, toRP]
    have hbf : bwd.comp fwd = RingHom.id _ := by
      apply IsLocalization.ringHom_ext M.asIdeal.primeCompl
      apply IsLocalization.ringHom_ext S'
      ext r; simp [fwd, bwd, toRP]
    have hcomm : ∀ c : K, fwd (algebraMap K (Localization.AtPrime M.asIdeal) c) =
        algebraMap K (Localization.AtPrime P) c := by
      have heq : fwd.comp (algebraMap K (Localization.AtPrime M.asIdeal)) =
          algebraMap K (Localization.AtPrime P) := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors A)
        ext a
        change fwd (algebraMap T _ (fKT (algebraMap A K a))) =
          locAtPrimeHomOfDisjoint A R P (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha) (algebraMap A K a)
        simp only [fKT, fAT, fwd, toRP, locAtPrimeHomOfDisjoint, RingHom.comp_apply, IsLocalization.lift_eq]; exact (IsLocalization.lift_eq (S := K) (M := nonZeroDivisors A) (g := (algebraMap R (Localization.AtPrime P)).comp (algebraMap A R)) _ a).symm
      exact fun c => RingHom.congr_fun heq c
    exact ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwd bwd hfb hbf) hcomm⟩
  -- ResidueField of `Localization.AtPrime P` is `K`-isomorphic to `FractionRing (R ⧸ P)`!
  have hres_iso : ∀ P (hP : P ∈ minimalPrimes R),
      let _ : P.IsPrime := hP.1.1
      let fKP := locAtPrimeHomOfDisjoint A R P
        (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha)
      let _ : Algebra K (ResidueField (Localization.AtPrime P)) :=
        ((IsLocalRing.residue (Localization.AtPrime P)).comp fKP).toAlgebra
      let _ : Algebra K (FractionRing (R ⧸ P)) :=
        (residueFieldAlgOfDisjoint A R P
          (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha)).toAlgebra
      Nonempty (ResidueField (Localization.AtPrime P) ≃ₐ[K] FractionRing (R ⧸ P)) := by
    intro P hP _ fKP _ _
    let RP := Localization.AtPrime P
    let kP := ResidueField RP
    let FP := FractionRing (R ⧸ P)
    -- Ring hom `RP →+* FP` sending `mk' r s ↦ mk' (mk P r) (mk P s)` factors through `kP`!
    let toFP : RP →+* FP :=
      IsLocalization.lift (M := P.primeCompl)
        (g := (algebraMap (R ⧸ P) FP).comp (Ideal.Quotient.mk P)) fun y =>
        have hq0 : (y.1 : R) ∉ P := y.2
        have hnz : Ideal.Quotient.mk P y.1 ∈ nonZeroDivisors (R ⧸ P) :=
          mem_nonZeroDivisors_of_ne_zero (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
        isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors (algebraMap (R ⧸ P) FP)
          (IsFractionRing.injective (R ⧸ P) FP) hnz)
    have hker : maximalIdeal RP ≤ RingHom.ker toFP := by
      intro x hx
      obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.surj P.primeCompl x
      have hxmk : x = IsLocalization.mk' RP r s := IsLocalization.eq_mk'_iff_mul_eq.mpr hxs
      rw [hxmk] at hx ⊢
      have hrP : r ∈ P := by
        by_contra hr
        exact ((mem_maximalIdeal _).mp hx)
          (by
            rw [IsLocalization.mk'_eq_mul_mk'_one]
            exact (IsLocalization.map_units RP (⟨r, hr⟩ : P.primeCompl)).mul
              (IsUnit.of_mul_eq_one (algebraMap R RP s.1) (by simp [IsLocalization.mk'_spec RP 1 s])))
      rw [RingHom.mem_ker, IsLocalization.lift_mk'_spec]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hrP]
    let fwd : kP →+* FP := Ideal.Quotient.lift (maximalIdeal RP) toFP hker
    let toKP : (R ⧸ P) →+* kP :=
      Ideal.Quotient.lift P ((IsLocalRing.residue RP).comp (algebraMap R RP)) fun r hr => by
        change IsLocalRing.residue RP (algebraMap R RP r) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        rcases hu.exists_right_inv with ⟨v, hv⟩
        obtain ⟨⟨r', s⟩, hvs⟩ := IsLocalization.surj P.primeCompl v
        have hvmk : v = IsLocalization.mk' RP r' s := IsLocalization.eq_mk'_iff_mul_eq.mpr hvs
        rw [hvmk] at hv
        have h1 : IsLocalization.mk' RP (r * r') s = 1 := by
          rwa [← IsLocalization.mul_mk'_eq_mk'_of_mul]
        rw [IsLocalization.mk'_eq_iff_eq_mul, one_mul, IsLocalization.eq_iff_exists P.primeCompl] at h1
        rcases h1 with ⟨c, hc⟩
        exact (c * s).2 (by
          have : ↑c * (r * r') ∈ P := Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hr)
          rw [hc] at this; simpa [mul_assoc] using this)
    let bwd : FP →+* kP :=
      IsLocalization.lift (M := nonZeroDivisors (R ⧸ P)) (g := toKP) fun y => by
        rcases Ideal.Quotient.mk_surjective y.1 with ⟨r, hr⟩
        have hrP : r ∉ P := fun hm => nonZeroDivisors.ne_zero y.2
          (hr ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
        rw [← hr]
        exact (IsLocalization.map_units RP (⟨r, hrP⟩ : P.primeCompl)).map (IsLocalRing.residue RP).toMonoidHom
    have hfb : fwd.comp bwd = RingHom.id FP := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (R ⧸ P))
      refine RingHom.ext fun s => ?_; rcases Ideal.Quotient.mk_surjective s with ⟨r, rfl⟩
      change fwd (bwd (algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P r))) =
        algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P r)
      have h1 : bwd (algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P r)) =
          IsLocalRing.residue RP (algebraMap R RP r) :=
        IsLocalization.lift_eq (M := nonZeroDivisors (R ⧸ P)) _ _
      rw [h1]
      change toFP (algebraMap R RP r) = _
      exact IsLocalization.lift_eq (M := P.primeCompl) _ r
    have hbf : bwd.comp fwd = RingHom.id kP := by
      refine RingHom.ext fun x => ?_; rcases Ideal.Quotient.mk_surjective x with ⟨z, rfl⟩
      obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
      have hzmk : z = IsLocalization.mk' RP r s := IsLocalization.eq_mk'_iff_mul_eq.mpr hzs
      rw [hzmk]
      have hs_eq : (IsLocalRing.residue RP (IsLocalization.mk' RP r s)) *
          (IsLocalRing.residue RP (algebraMap R RP s.1)) =
          IsLocalRing.residue RP (algebraMap R RP r) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      have hsu : IsLocalRing.residue RP (algebraMap R RP s.1) ≠ 0 :=
        ((IsLocalization.map_units RP (⟨s.1, s.2⟩ : P.primeCompl)).map (IsLocalRing.residue RP).toMonoidHom).ne_zero
      apply mul_right_cancel₀ hsu
      change bwd (toFP (IsLocalization.mk' RP r s)) * toKP (Ideal.Quotient.mk P s.1) = _
      have hto : toFP (IsLocalization.mk' RP r s) * algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P s.1) =
          algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P r) := by
        have hts : algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P s.1) = toFP (algebraMap R RP s.1) :=
          (IsLocalization.lift_eq (S := RP) (M := P.primeCompl) (g := (algebraMap (R ⧸ P) FP).comp (Ideal.Quotient.mk P)) _ s.1).symm
        rw [hts, ← map_mul, IsLocalization.mk'_spec]
        exact IsLocalization.lift_eq (M := P.primeCompl) _ r
      have hbwd_s : toKP (Ideal.Quotient.mk P s.1) =
          bwd (algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P s.1)) :=
        (IsLocalization.lift_eq (M := nonZeroDivisors (R ⧸ P)) _ _).symm
      rw [hbwd_s, ← map_mul, hto]
      exact (IsLocalization.lift_eq (M := nonZeroDivisors (R ⧸ P)) _ _).trans hs_eq.symm
    have hcomm : ∀ c : K, fwd (algebraMap K kP c) = algebraMap K FP c := by
      have heq : fwd.comp (algebraMap K kP) = algebraMap K FP := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors A)
        ext a
        change fwd (IsLocalRing.residue RP (fKP (algebraMap A K a))) =
          residueFieldAlgOfDisjoint A R P (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha) (algebraMap A K a)
        dsimp only [fKP, locAtPrimeHomOfDisjoint, residueFieldAlgOfDisjoint]; rw [IsLocalization.lift_eq, IsLocalization.lift_eq]; change toFP (algebraMap R RP (algebraMap A R a)) = _; exact IsLocalization.lift_eq (M := P.primeCompl) _ _
      exact fun c => RingHom.congr_fun heq c
    exact ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwd bwd hfb hbf) hcomm⟩
  -- Define `d P`!
  let d : Ideal R → ℕ := fun P =>
    if hP : P ∈ minimalPrimes R then
      let _ : P.IsPrime := hP.1.1
      let _ : Algebra K (FractionRing (R ⧸ P)) :=
        (residueFieldAlgOfDisjoint A R P
          (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha)).toAlgebra
      Module.finrank K (FractionRing (R ⧸ P))
    else 0
  -- Each term obeys `Module.length K (Localization.AtPrime M.asIdeal) = length_{R_P}(R_P) * d P`!
  have hterm : ∀ P (hP : P ∈ minimalPrimes R),
      let _ : P.IsPrime := hP.1.1
      let fKP := locAtPrimeHomOfDisjoint A R P
        (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha)
      let _ : Algebra K (Localization.AtPrime P) := fKP.toAlgebra
      let _ : Algebra K (FractionRing (R ⧸ P)) :=
        (residueFieldAlgOfDisjoint A R P
          (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha)).toAlgebra
      Module.length K (Localization.AtPrime P) < ⊤ ∧
      FiniteDimensional K (FractionRing (R ⧸ P)) ∧
      0 < d P ∧
      Module.length K (Localization.AtPrime P) =
        Module.length (Localization.AtPrime P) (Localization.AtPrime P) * (d P : ℕ∞) := by
    intro P hP _ fKP _ _
    let M : MaximalSpectrum T := bij.symm ⟨P, hfin.mem_toFinset.mpr hP⟩
    have hbijM : (bij M).1 = P := congrArg Subtype.val (bij.apply_symm_apply ⟨P, hfin.mem_toFinset.mpr hP⟩)
    -- `length K (Loc M) ≤ length K T < ⊤`!
    have hlenM_lt : Module.length K (Localization.AtPrime M.asIdeal) < ⊤ := by
      have hle : Module.length K (Localization.AtPrime M.asIdeal) ≤ Module.length K T := by
        rw [hlen_pi]; exact Finset.single_le_sum (f := fun N : MaximalSpectrum T => Module.length K (Localization.AtPrime N.asIdeal)) (fun _ _ => zero_le) (Finset.mem_univ M)
      exact hle.trans_lt (by rw [← hlen_T]; exact ENat.natCast_lt_top _)
    have hlenP_eq : Module.length K (Localization.AtPrime M.asIdeal) =
        Module.length K (Localization.AtPrime P) := by
      have hgen : ∀ (Q : Ideal R) (hQ : Q ∈ minimalPrimes R) (_ : (bij M).1 = Q),
          let _ : Q.IsPrime := hQ.1.1
          let _ : Algebra K (Localization.AtPrime Q) :=
            (locAtPrimeHomOfDisjoint A R Q
              (fun a ha => minimalPrime_disjoint_algebraMap_nzd A R hQ ha)).toAlgebra
          Module.length K (Localization.AtPrime M.asIdeal) =
            Module.length K (Localization.AtPrime Q) := by
        rintro Q hQ rfl; intro _ _; obtain ⟨eL⟩ := hloc_iso M; exact LinearEquiv.length_eq eL.toLinearEquiv
      exact hgen P hP hbijM
    have hlenP_lt : Module.length K (Localization.AtPrime P) < ⊤ := hlenP_eq ▸ hlenM_lt
    -- Direct filtration induction: `length_K M = length_B M * length_K (ResidueField B)` for any local `K`-algebra `(B, m)` over field `K`!
    let _ : Algebra K (ResidueField (Localization.AtPrime P)) :=
      ((IsLocalRing.residue (Localization.AtPrime P)).comp fKP).toAlgebra
    have hrs : Module.length K (Localization.AtPrime P) =
        Module.length (Localization.AtPrime P) (Localization.AtPrime P) *
          Module.length K (ResidueField (Localization.AtPrime P)) :=
      localRing_length_over_field K (Localization.AtPrime P)
    obtain ⟨eRes⟩ := hres_iso P hP
    have hlen_res : Module.length K (ResidueField (Localization.AtPrime P)) =
        Module.length K (FractionRing (R ⧸ P)) :=
      LinearEquiv.length_eq eRes.toLinearEquiv
    rw [hlen_res] at hrs
    have hRP_ne0 : Module.length (Localization.AtPrime P) (Localization.AtPrime P) ≠ 0 := by
      rw [ne_eq, Module.length_eq_zero_iff, not_subsingleton_iff_nontrivial]; exact inferInstance
    have hFP_lt : Module.length K (FractionRing (R ⧸ P)) < ⊤ := by
      rw [lt_top_iff_ne_top]; intro htop
      rw [hrs, htop, ENat.mul_top hRP_ne0] at hlenP_lt
      exact lt_irrefl ⊤ hlenP_lt
    have hfd : FiniteDimensional K (FractionRing (R ⧸ P)) :=
      by exact Module.finite_of_rank_eq_nat (n := (Module.length K (FractionRing (R ⧸ P))).toNat) (Cardinal.toENat_eq_natCast.mp (by rw [← Module.length_eq_rank, ENat.natCast_toNat hFP_lt.ne]))
    have hd_eq : (d P : ℕ∞) = Module.length K (FractionRing (R ⧸ P)) := by
      simp only [d, dif_pos hP]
      rw [Module.length_eq_rank, ← Module.finrank_eq_rank K (FractionRing (R ⧸ P))]
      simp
    have hd_pos : 0 < d P := by
      simp only [d, dif_pos hP]
      exact Module.finrank_pos
    exact ⟨hlenP_lt, hfd, hd_pos, by rwa [hd_eq]⟩
  refine ⟨d, fun P hP => ?_, ?_⟩
  · obtain ⟨_, hfd, hpos, _⟩ := hterm P hP
    exact ⟨hpos, hfd, dif_pos hP⟩
  · let term : hfin.toFinset → ℕ∞ := fun P =>
      haveI : P.1.IsPrime := (hfin.mem_toFinset.mp P.2).1.1
      Module.length (Localization.AtPrime P.1) (Localization.AtPrime P.1) * (d P.1 : ℕ∞)
    have hrhs : (∑ P ∈ hfin.toFinset.attach, term P) = ∑ P : hfin.toFinset, term P :=
      by rw [← Finset.sum_coe_sort hfin.toFinset.attach term]; exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (Finset.mem_attach hfin.toFinset)) (fun x => term x.1) term (fun _ => rfl)
    change (Module.finrank A R : ℕ∞) = ∑ P ∈ hfin.toFinset.attach, term P
    rw [hrhs, hlen_T, hlen_pi]
    refine Fintype.sum_equiv bij _ term fun M => ?_
    let P := (bij M).1
    have hP : P ∈ minimalPrimes R := hfin.mem_toFinset.mp (bij M).2
    have : P.IsPrime := hP.1.1
    let _ : Algebra K (Localization.AtPrime P) :=
      (locAtPrimeHomOfDisjoint A R P
        (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A R hP ha)).toAlgebra
    obtain ⟨eLoc⟩ := hloc_iso M
    rw [LinearEquiv.length_eq eLoc.toLinearEquiv]
    exact (hterm P hP).2.2.2

end MO304954Part1


namespace MO304954Part2

open Metric Filter Topology Complex MeasureTheory

open OMA.S_mo_304954

/-- Package a function holomorphic on an open neighborhood `U` of `0` into `HolomorphicGerm n`. -/
noncomputable def mkGerm {n : ℕ} (f : (Fin n → ℂ) → ℂ) {U : Set (Fin n → ℂ)}
    (hUo : IsOpen U) (hU0 : (0 : Fin n → ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) :
    HolomorphicGerm n :=
  ⟨(↑f : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ), f, U, hUo, hU0, hf, rfl⟩

/-- Extract a representative holomorphic on an open ball `ball 0 r` (`r > 0`) for any germ. -/
lemma exists_ball_rep {n : ℕ} (φ : HolomorphicGerm n) :
    ∃ (f : (Fin n → ℂ) → ℂ) (r : ℝ),
      0 < r ∧ DifferentiableOn ℂ f (ball 0 r) ∧
      (↑f : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = φ.1 := by
  rcases φ.2 with ⟨f, U, hUo, hU0, hf, hfeq⟩
  rcases Metric.isOpen_iff.mp hUo 0 hU0 with ⟨r, hr, hsub⟩
  exact ⟨f, r, hr, hf.mono hsub, hfeq⟩

/-- Evaluation at `0` as a `ℂ`-algebra homomorphism `HolomorphicGerm n →ₐ[ℂ] ℂ`. -/
noncomputable def evalZeroAlgHom (n : ℕ) : HolomorphicGerm n →ₐ[ℂ] ℂ where
  toFun φ := Filter.Germ.value φ.1
  map_one' := rfl
  map_mul' a b := by
    change Filter.Germ.value (a.1 * b.1) = Filter.Germ.value a.1 * Filter.Germ.value b.1
    exact Filter.Germ.inductionOn a.1 fun f => Filter.Germ.inductionOn b.1 fun g => rfl
  map_zero' := rfl
  map_add' a b := by
    change Filter.Germ.value (a.1 + b.1) = Filter.Germ.value a.1 + Filter.Germ.value b.1
    exact Filter.Germ.inductionOn a.1 fun f => Filter.Germ.inductionOn b.1 fun g => rfl
  commutes' _ := rfl

lemma evalZero_mk {n : ℕ} {φ : HolomorphicGerm n} {f : (Fin n → ℂ) → ℂ}
    (h : (↑f : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = φ.1) :
    evalZeroAlgHom n φ = f 0 := by
  change Filter.Germ.value φ.1 = f 0
  rw [← h]; rfl

lemma isUnit_iff_evalZero_ne_zero {n : ℕ} (φ : HolomorphicGerm n) :
    IsUnit φ ↔ evalZeroAlgHom n φ ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have h1 : evalZeroAlgHom n (u.val * u.inv) = 1 := by rw [u.val_inv, map_one]
    rw [map_mul, h, zero_mul] at h1
    exact zero_ne_one h1
  · intro hne
    rcases φ.2 with ⟨f, U, hUo, hU0, hf, hfeq⟩
    have hf0 : f 0 ≠ 0 := (evalZero_mk hfeq) ▸ hne
    have hcont : ContinuousAt f 0 :=
      (hf.differentiableAt (hUo.mem_nhds hU0)).continuousAt
    have hev : ∀ᶠ z in nhds (0 : Fin n → ℂ), z ∈ U ∧ f z ≠ 0 :=
      Filter.Eventually.and (hUo.mem_nhds hU0) (hcont.eventually_ne hf0)
    rcases _root_.mem_nhds_iff.mp hev with ⟨V, hVU, hVo, hV0⟩
    let ψ : HolomorphicGerm n := mkGerm (fun z => (f z)⁻¹) hVo hV0
      ((hf.mono fun z hz => (hVU hz).1).inv fun z hz => (hVU hz).2)
    refine isUnit_iff_exists_inv.mpr ⟨ψ, Subtype.ext ?_⟩
    change φ.1 * (↑(fun z : Fin n → ℂ => (f z)⁻¹) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = 1
    rw [← hfeq]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [hVo.mem_nhds hV0] with z hz using mul_inv_cancel₀ (hVU hz).2

instance instIsLocalRingHolomorphicGerm (n : ℕ) : IsLocalRing (HolomorphicGerm n) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, isUnit_iff_evalZero_ne_zero, not_not] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]

lemma mem_maximalIdeal_holomorphicGerm {n : ℕ} (φ : HolomorphicGerm n) :
    φ ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n) ↔ evalZeroAlgHom n φ = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_evalZero_ne_zero, not_not]

/-- Composition/pullback of holomorphic germs along a holomorphic map germ `Φ` with `Φ 0 = 0`. -/
noncomputable def compAlgHom {m n : ℕ} (Φ : (Fin n → ℂ) → (Fin m → ℂ))
    {W : Set (Fin n → ℂ)} (hWo : IsOpen W) (hW0 : (0 : Fin n → ℂ) ∈ W)
    (hΦ : DifferentiableOn ℂ Φ W) (hΦ0 : Φ 0 = 0) :
    HolomorphicGerm m →ₐ[ℂ] HolomorphicGerm n where
  toFun φ :=
    ⟨Filter.Germ.compTendsto φ.1 Φ
      (show Tendsto Φ (nhds (0 : Fin n → ℂ)) (nhds (0 : Fin m → ℂ)) from by
        have ht := (hΦ.differentiableAt (hWo.mem_nhds hW0)).continuousAt.tendsto
        rwa [hΦ0] at ht),
     by
      rcases φ.2 with ⟨f, U, hUo, hU0, hf, hfeq⟩
      let V : Set (Fin n → ℂ) := W ∩ interior (Φ ⁻¹' U)
      have hVo : IsOpen V := hWo.inter isOpen_interior
      have hV0 : (0 : Fin n → ℂ) ∈ V := ⟨hW0, mem_interior_iff_mem_nhds.mpr
        ((hΦ.differentiableAt (hWo.mem_nhds hW0)).continuousAt.preimage_mem_nhds
          (hUo.mem_nhds (hΦ0.symm ▸ hU0)))⟩
      refine ⟨f ∘ Φ, V, hVo, hV0,
        hf.comp (hΦ.mono Set.inter_subset_left)
          (fun z hz => (interior_subset : interior (Φ ⁻¹' U) ⊆ Φ ⁻¹' U) hz.2), ?_⟩
      rw [← hfeq]; rfl⟩
  map_one' := Subtype.ext rfl
  map_mul' a b := Subtype.ext <| by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    revert ha hb; refine Filter.Germ.inductionOn a fun _ => Filter.Germ.inductionOn b fun _ _ _ => rfl
  map_zero' := Subtype.ext rfl
  map_add' a b := Subtype.ext <| by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    revert ha hb; refine Filter.Germ.inductionOn a fun _ => Filter.Germ.inductionOn b fun _ _ _ => rfl
  commutes' _ := Subtype.ext rfl

lemma compAlgHom_coe {m n : ℕ} (Φ : (Fin n → ℂ) → (Fin m → ℂ))
    {W : Set (Fin n → ℂ)} (hWo : IsOpen W) (hW0 : (0 : Fin n → ℂ) ∈ W)
    (hΦ : DifferentiableOn ℂ Φ W) (hΦ0 : Φ 0 = 0)
    (φ : HolomorphicGerm m) (g : (Fin m → ℂ) → ℂ)
    (hg : (↑g : Filter.Germ (nhds (0 : Fin m → ℂ)) ℂ) = φ.1) :
    (compAlgHom Φ hWo hW0 hΦ hΦ0 φ).1 = (↑(g ∘ Φ) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) := by
  rcases φ with ⟨φv, hφ⟩; dsimp only at hg; subst hg; rfl

/-- Linear automorphism equivalence on `HolomorphicGerm n`. -/
noncomputable def compLinearEquiv {n : ℕ} (T : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) :
    HolomorphicGerm n ≃ₐ[ℂ] HolomorphicGerm n :=
  AlgEquiv.ofAlgHom
    (compAlgHom T isOpen_univ (Set.mem_univ _) T.differentiable.differentiableOn (map_zero T))
    (compAlgHom T.symm isOpen_univ (Set.mem_univ _) T.symm.differentiable.differentiableOn
      (map_zero T.symm))
    (AlgHom.ext fun ⟨φ, hφ⟩ => Subtype.ext <| by
      revert hφ; refine Filter.Germ.inductionOn φ fun f _ => ?_
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z =>
        congrArg f (T.symm_apply_apply z)))
    (AlgHom.ext fun ⟨φ, hφ⟩ => Subtype.ext <| by
      revert hφ; refine Filter.Germ.inductionOn φ fun f _ => ?_
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z =>
        congrArg f (T.apply_symm_apply z)))

/-- Identity theorem on `ball 0 r ⊆ ℂⁿ`. -/
lemma eqOn_zero_ball_of_eventuallyEq_zero_at {n : ℕ} {f : (Fin n → ℂ) → ℂ} {r : ℝ}
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ ball 0 r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (h0 : ∀ᶠ z in nhds z₀, f z = 0) :
    Set.EqOn f 0 (ball 0 r) := by
  intro z hz
  let v := z - z₀
  let U₁ : Set ℂ := (fun t : ℂ => z₀ + t • v) ⁻¹' ball 0 r
  have hU₁o : IsOpen U₁ :=
    isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hU₁c : Convex ℝ U₁ := by
    intro a ha b hb s t hs ht hst
    simp only [U₁, Set.mem_preimage] at ha hb ⊢
    have heq : z₀ + ((s • a + t • b : ℂ)) • v = s • (z₀ + a • v) + t • (z₀ + b • v) := by
      have hs' : (s : ℂ) • v = s • v := rfl
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
      linear_combination -z₀ i * hstC
    rw [heq]
    exact convex_ball (0 : Fin n → ℂ) r ha hb hs ht hst
  have h0U₁ : (0 : ℂ) ∈ U₁ := by simpa [U₁] using hz₀
  have h1U₁ : (1 : ℂ) ∈ U₁ := by simpa [U₁, v] using hz
  have hdiff₁ : DifferentiableOn ℂ (fun t : ℂ => f (z₀ + t • v)) U₁ :=
    hf.comp ((differentiable_const z₀).add (differentiable_id.smul_const v)).differentiableOn
      (fun _ ht => ht)
  have hcont₀ : ContinuousAt (fun t : ℂ => z₀ + t • v) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hev₁ : (fun t : ℂ => f (z₀ + t • v)) =ᶠ[nhds (0 : ℂ)] 0 :=
    hcont₀.eventually (show ∀ᶠ y in nhds (z₀ + (0 : ℂ) • v), f y = 0 by simpa using h0)
  have hres := (hdiff₁.analyticOnNhd hU₁o).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hU₁c.isPreconnected h0U₁ hev₁ h1U₁
  simpa [v] using hres

instance instIsDomainHolomorphicGerm (n : ℕ) : IsDomain (HolomorphicGerm n) := by
  have : NoZeroDivisors (HolomorphicGerm n) := ⟨fun {a b} hab => by
    rw [or_iff_not_imp_left]
    intro ha
    rcases exists_ball_rep a with ⟨f, r₁, hr₁, hf, hfeq⟩
    rcases exists_ball_rep b with ⟨g, r₂, hr₂, hg, hgeq⟩
    have hprod : ∀ᶠ z in nhds (0 : Fin n → ℂ), f z * g z = 0 :=
      Filter.Germ.coe_eq.mp
        (show (↑(f * g) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = 0 from by
          change (↑f : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) * (↑g : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = 0
          rw [hfeq, hgeq]; exact congrArg Subtype.val hab)
    rcases Metric.mem_nhds_iff.mp hprod with ⟨r₃, hr₃, hsub₃⟩
    let r := min (min r₁ r₂) r₃
    have hr : 0 < r := lt_min (lt_min hr₁ hr₂) hr₃
    have hf_ne : ∃ z ∈ ball (0 : Fin n → ℂ) r, f z ≠ 0 := by
      by_contra hall; push Not at hall
      apply ha; apply Subtype.ext; change a.1 = 0; rw [← hfeq]
      refine Filter.Germ.coe_eq.mpr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz using hall z hz
    rcases hf_ne with ⟨z₀, hz₀, hfz₀⟩
    have hz₀1 : z₀ ∈ ball 0 r₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz₀
    have hcont : ContinuousAt f z₀ := (hf.differentiableAt (isOpen_ball.mem_nhds hz₀1)).continuousAt
    have hevg : ∀ᶠ z in nhds z₀, g z = 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz₀, hcont.eventually_ne hfz₀] with z hz hfz
      exact (mul_eq_zero.mp (hsub₃ (ball_subset_ball (min_le_right _ _) hz))).resolve_left hfz
    have hg0 := eqOn_zero_ball_of_eventuallyEq_zero_at hz₀
      (hg.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))) hevg
    apply Subtype.ext; change b.1 = 0; rw [← hgeq]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz using hg0 hz⟩
  exact NoZeroDivisors.to_isDomain (HolomorphicGerm n)

noncomputable def coordGerm {n : ℕ} (i : Fin n) : HolomorphicGerm n :=
  mkGerm (fun z : Fin n → ℂ => z i) isOpen_univ (Set.mem_univ _)
    (differentiable_apply i).differentiableOn

/-- Uniform Cauchy bound on `fderiv` on an interior ball. -/
lemma norm_fderiv_le_of_bound {m : ℕ} {g : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    {r M : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (ball z (3 * r / 2)))
    (hb : ∀ u ∈ closedBall z r, ‖g u‖ ≤ M) :
    ‖fderiv ℂ g z‖ ≤ M / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hr.le) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let R : ℝ := r / ‖v‖
    have hR : 0 < R := div_pos hr hvn
    have hgd : DifferentiableOn ℂ (fun t : ℂ => g (z + t • v)) (ball 0 (3 * R / 2)) := by
      refine hg.comp ((differentiable_const z).add (differentiable_id.smul_const v)).differentiableOn
        fun t ht => ?_
      rw [mem_ball_zero_iff] at ht
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖t‖ * ‖v‖ < (3 * R / 2) * ‖v‖ := mul_lt_mul_of_pos_right ht hvn
        _ = 3 * r / 2 := by dsimp [R]; field_simp
    have hdc : DiffContOnCl ℂ (fun t : ℂ => g (z + t • v)) (ball 0 R) :=
      hgd.diffContOnCl_ball (closedBall_subset_ball (by linarith : R < 3 * R / 2))
    have hdl : ‖deriv (fun t : ℂ => g (z + t • v)) 0‖ ≤ M / R :=
      norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc fun t ht => by
        refine hb _ ?_
        rw [mem_sphere_zero_iff_norm] at ht
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, ht]
        exact (div_mul_cancel₀ r hvn.ne').le
    have hfd : HasFDerivAt g (fderiv ℂ g z) (z + (0 : ℂ) • v) := by
      simpa using (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).hasFDerivAt
    have hhas : HasDerivAt (fun t : ℂ => g (z + t • v)) (fderiv ℂ g z v) 0 :=
      hfd.comp_hasDerivAt (0 : ℂ) (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z)
    rw [hhas.deriv] at hdl
    calc ‖fderiv ℂ g z v‖ ≤ M / R := hdl
      _ = (M / r) * ‖v‖ := by dsimp [R]; rw [div_div_eq_mul_div, mul_div_right_comm]

/-- Differentiation under a 1D `circleIntegral` with respect to parameters `z' ∈ ball 0 δ`. -/
lemma differentiableOn_circleIntegral_param {m : ℕ} {Φ : (Fin m → ℂ) → ℂ → ℂ}
    {δ ρ : ℝ} (_hδ : 0 < δ) (hρ : 0 < ρ)
    (hcont : ContinuousOn (Function.uncurry Φ) (ball (0 : Fin m → ℂ) δ ×ˢ sphere (0 : ℂ) ρ))
    (hdiff : ∀ w ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z' => Φ z' w) (ball 0 δ)) :
    DifferentiableOn ℂ (fun z' => ∮ w in C(0, ρ), Φ z' w) (ball 0 δ) := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hz₀n : ‖z₀‖ < δ := by simpa using hz₀
  let r : ℝ := (δ - ‖z₀‖) / 4
  have hr : 0 < r := by positivity
  have hsub3 : closedBall z₀ (3 * r) ⊆ ball (0 : Fin m → ℂ) δ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ < δ := by dsimp [r] at hz ⊢; linarith
  have hK : IsCompact (closedBall z₀ (3 * r) ×ˢ sphere (0 : ℂ) ρ) :=
    (isCompact_closedBall z₀ (3 * r)).prod (isCompact_sphere 0 ρ)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hcont.mono (Set.prod_mono hsub3 Set.Subset.rfl))
  let M' : ℝ := max M 0
  let B : ℝ := M' / r
  have hfderiv_bound : ∀ z ∈ ball z₀ r, ∀ w ∈ sphere (0 : ℂ) ρ,
      ‖fderiv ℂ (fun z' => Φ z' w) z‖ ≤ B := by
    intro z hz w hw
    have hzz : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using hz
    refine norm_fderiv_le_of_bound hr (le_max_right _ _)
      ((hdiff w hw).mono fun u hu => hsub3 (by
        rw [mem_ball, dist_eq_norm] at hu; rw [mem_closedBall, dist_eq_norm]
        calc ‖u - z₀‖ = ‖(u - z) + (z - z₀)‖ := by abel_nf
          _ ≤ ‖u - z‖ + ‖z - z₀‖ := norm_add_le _ _
          _ ≤ 3 * r := by linarith))
      fun u hu => (hM (u, w) ⟨by
        rw [mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u - z₀‖ = ‖(u - z) + (z - z₀)‖ := by abel_nf
          _ ≤ ‖u - z‖ + ‖z - z₀‖ := norm_add_le _ _
          _ ≤ 3 * r := by linarith, hw⟩).trans (le_max_left _ _)
  let F : (Fin m → ℂ) → ℝ → ℂ := fun z' θ =>
    deriv (circleMap 0 ρ) θ • Φ z' (circleMap 0 ρ θ)
  let F' : (Fin m → ℂ) → ℝ → ((Fin m → ℂ) →L[ℂ] ℂ) := fun z' θ =>
    deriv (circleMap 0 ρ) θ • fderiv ℂ (fun u => Φ u (circleMap 0 ρ θ)) z'
  have hcm : ∀ θ : ℝ, circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ :=
    fun θ => circleMap_mem_sphere 0 hρ.le θ
  have hdm : ∀ θ : ℝ, ‖deriv (circleMap 0 ρ) θ‖ = ρ := by
    intro θ; rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
      abs_of_pos hρ]
  have hcF : ∀ u ∈ ball (0 : Fin m → ℂ) δ, Continuous (fun θ => F u θ) := fun u hu => by
    have hd : Continuous (deriv (circleMap 0 ρ)) := by
      have : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * Complex.I :=
        funext fun θ => deriv_circleMap 0 ρ θ
      rw [this]; exact (continuous_circleMap 0 ρ).mul continuous_const
    exact hd.smul (hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 ρ))
      fun θ => ⟨hu, hcm θ⟩)
  have hsub1 : ball z₀ r ⊆ ball (0 : Fin m → ℂ) δ := fun z hz =>
    hsub3 (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
  have hhas2 : HasFDerivAt (fun z' => ∫ θ in (0 : ℝ)..(2 * Real.pi), F z' θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F' z₀ θ) z₀ := by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℂ) (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
      (F := F) (F' := F') (x₀ := z₀) (s := ball z₀ r) (bound := fun _ => ρ * B)
      (isOpen_ball.mem_nhds (mem_ball_self hr)) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
      exact (hcF z (hsub1 hz)).aestronglyMeasurable
    · exact (hcF z₀ hz₀).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · have hseq : ∀ i : Fin m, AEStronglyMeasurable
          (fun θ : ℝ => F' z₀ θ (Pi.single i 1))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        intro i
        let step : ℕ → ℂ := fun k => ((r / 2 : ℝ) : ℂ) / ((k : ℂ) + 1)
        let seq : ℕ → ℝ → ℂ := fun k θ =>
          (step k)⁻¹ * (F (z₀ + step k • Pi.single i (1 : ℂ)) θ - F z₀ θ)
        refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (f := seq) (fun k => ?_) ?_
        · have hzk : z₀ + step k • (Pi.single i 1 : Fin m → ℂ) ∈ ball (0 : Fin m → ℂ) δ := by
            apply hsub3; rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
            have h1 : ‖(Pi.single i (1 : ℂ) : Fin m → ℂ)‖ ≤ 1 := by
              rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
              by_cases hij : j = i <;> simp [hij]
            have h2 : ‖step k‖ ≤ r / 2 := by
              have hc : ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) := by push_cast; ring
              rw [show step k = ((r / 2 : ℝ) : ℂ) / ((k + 1 : ℝ) : ℂ) from by dsimp [step]; rw [hc],
                norm_div, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
              exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
            calc ‖step k‖ * ‖(Pi.single i (1 : ℂ) : Fin m → ℂ)‖
                ≤ (r / 2) * 1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
              _ ≤ 3 * r := by linarith
          exact (continuous_const.mul ((hcF _ hzk).sub (hcF _ hz₀))).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun θ => ?_
          have hfd : HasFDerivAt (fun u => F u θ) (F' z₀ θ) z₀ :=
            HasFDerivAt.const_smul (((hdiff _ (hcm θ)).differentiableAt (isOpen_ball.mem_nhds hz₀)).hasFDerivAt) (deriv (circleMap 0 ρ) θ)
          have hlin : HasDerivAt (fun t : ℂ => z₀ + t • (Pi.single i 1 : Fin m → ℂ))
              (Pi.single i 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
              (Pi.single i (1 : ℂ) : Fin m → ℂ)).const_add z₀
          have hfd' : HasFDerivAt (fun u => F u θ) (F' z₀ θ) (z₀ + (0 : ℂ) • Pi.single i 1) := by simpa using hfd
          have hd := HasFDerivAt.comp_hasDerivAt (0 : ℂ) hfd' hlin
          have htend : Tendsto step atTop (nhdsWithin 0 ({0}ᶜ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
            · rw [tendsto_zero_iff_norm_tendsto_zero]
              have heq : (fun k : ℕ => ‖step k‖) = fun k : ℕ => (r / 2) / ((k : ℝ) + 1) := by
                ext k
                have hc : ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) := by push_cast; ring
                rw [show step k = ((r / 2 : ℝ) : ℂ) / ((k + 1 : ℝ) : ℂ) from by dsimp [step]; rw [hc],
                  norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                  Real.norm_of_nonneg (by positivity)]
              rw [heq]
              exact tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            · exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
                (by exact_mod_cast Nat.succ_ne_zero k)
          have hts := hd.tendsto_slope_zero.comp htend
          refine hts.congr fun k => ?_
          change (step k)⁻¹ • (F (z₀ + (0 + step k) • Pi.single i 1) θ -
            F (z₀ + (0 : ℂ) • Pi.single i 1) θ) = seq k θ
          rw [zero_add, zero_smul, add_zero, smul_eq_mul]
      have hrepr : (fun θ => F' z₀ θ) = fun θ =>
          ∑ i : Fin m, (F' z₀ θ (Pi.single i 1)) •
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i) := by
        ext θ v
        simp only [sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        conv_lhs => rw [show v = ∑ i : Fin m, v i • Pi.single i (1 : ℂ) from by
          ext j; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      change AEStronglyMeasurable (fun θ => F' z₀ θ) _; rw [hrepr]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (hseq i).smul_const _
    · refine Filter.Eventually.of_forall fun θ z hz => ?_
      change ‖deriv (circleMap 0 ρ) θ • fderiv ℂ (fun u => Φ u (circleMap 0 ρ θ)) z‖ ≤ ρ * B
      rw [norm_smul, hdm θ]
      exact mul_le_mul_of_nonneg_left (hfderiv_bound z hz _ (hcm θ)) hρ.le
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · refine Filter.Eventually.of_forall fun θ z hz => ?_
      exact HasFDerivAt.const_smul (((hdiff _ (hcm θ)).differentiableAt
        (isOpen_ball.mem_nhds (hsub1 hz))).hasFDerivAt) (deriv (circleMap 0 ρ) θ)
  exact hhas2.differentiableAt

/-- Partial derivative with respect to coordinate `i` of a holomorphic function on `ball 0 r` is
holomorphic on `ball 0 r` (via Cauchy's derivative integral formula). -/
lemma differentiableOn_partialDeriv {n : ℕ} {f : (Fin n → ℂ) → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) (i : Fin n) :
    DifferentiableOn ℂ (fun z => deriv (fun w : ℂ => f (z + w • Pi.single i 1)) 0) (ball 0 r) := by
  intro z₀ hz₀
  have hz₀n : ‖z₀‖ < r := by simpa using hz₀
  let δ : ℝ := (r - ‖z₀‖) / 3
  have hδ : 0 < δ := by positivity
  have hnorm_e : ‖(Pi.single i (1 : ℂ) : Fin n → ℂ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; by_cases hij : j = i <;> simp [hij]
  have hin : ∀ u ∈ ball (0 : Fin n → ℂ) δ, ∀ w : ℂ, ‖w‖ < 2 * δ →
      z₀ + u + w • (Pi.single i 1 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r := by
    intro u hu w hw
    rw [mem_ball_zero_iff] at hu ⊢
    calc ‖z₀ + u + w • (Pi.single i 1 : Fin n → ℂ)‖
        ≤ ‖z₀‖ + ‖u‖ + ‖w‖ * ‖(Pi.single i 1 : Fin n → ℂ)‖ := by
          rw [← norm_smul]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _ |> fun _ => by linarith [norm_add_le z₀ u])
      _ < ‖z₀‖ + δ + 2 * δ := by nlinarith [norm_nonneg w]
      _ = r := by dsimp [δ]; ring
  let G : (Fin n → ℂ) → ℂ := fun u =>
    (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ w in C(0, δ), (w ^ 2)⁻¹ * f (z₀ + u + w • Pi.single i 1)
  have hGd : DifferentiableOn ℂ G (ball 0 δ) := by
    refine DifferentiableOn.const_mul ?_ _
    refine differentiableOn_circleIntegral_param hδ hδ ?_ ?_
    · refine ContinuousOn.mul ((continuousOn_snd.pow 2).inv₀ fun ⟨_, w⟩ ⟨_, hw⟩ =>
        pow_ne_zero 2 (by rw [mem_sphere_zero_iff_norm] at hw
                          exact norm_ne_zero_iff.mp (hw.symm ▸ hδ.ne'))) ?_
      exact hf.continuousOn.comp
        ((continuous_const.add continuous_fst).add
          (continuous_snd.smul continuous_const)).continuousOn
        fun ⟨u, w⟩ ⟨hu, hw⟩ => hin u hu w (by rw [mem_sphere_zero_iff_norm.mp hw]; linarith)
    · intro w hw
      refine DifferentiableOn.const_mul ?_ _
      exact hf.comp (((differentiable_const z₀).add differentiable_id).add_const _).differentiableOn
        fun u hu => hin u hu w (by rw [mem_sphere_zero_iff_norm.mp hw]; linarith)
  have heq : ∀ u ∈ ball (0 : Fin n → ℂ) δ,
      deriv (fun w : ℂ => f ((z₀ + u) + w • Pi.single i 1)) 0 = G u := by
    intro u hu
    have h1d : DifferentiableOn ℂ (fun w : ℂ => f ((z₀ + u) + w • Pi.single i 1))
        (ball 0 (2 * δ)) :=
      hf.comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn
        fun w hw => hin u hu w (by simpa using hw)
    -- Cauchy formula for `deriv` at `0`: `(2πi)⁻¹ ∮ f(w)/w² dw`
    let g : ℂ → ℂ := fun w => f ((z₀ + u) + w • Pi.single i 1)
    have hds : DifferentiableOn ℂ (dslope g 0) (ball 0 (2 * δ)) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).mpr h1d
    have hci : (∮ w in C(0, δ), (w - 0)⁻¹ • dslope g 0 w) =
        (2 * ↑Real.pi * Complex.I : ℂ) * dslope g 0 0 :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty (mem_ball_self hδ)
        (hds.continuousOn.mono (closedBall_subset_ball (by linarith)))
        (fun w hw => hds.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw.1))) |> fun h => by
          have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
          rw [← h, smul_eq_mul, mul_inv_cancel_left₀ hpi]
    have hcf : deriv g 0 = G u := by
        rw [dslope_same] at hci
        -- `∮ (w - 0)⁻¹ • dslope g 0 w = ∮ w⁻² * g w - g 0 * ∮ w⁻²` and `∮ w⁻² = 0`!
        have hcongr : (∮ w in C(0, δ), (w - 0)⁻¹ • dslope g 0 w) =
            (∮ w in C(0, δ), (w ^ 2)⁻¹ * g w) - g 0 * (∮ w in C(0, δ), (w ^ 2)⁻¹) := by
          have hint1 : CircleIntegrable (fun w : ℂ => (w ^ 2)⁻¹ * g w) 0 δ :=
            ContinuousOn.circleIntegrable hδ.le
              (((continuousOn_id.pow 2).inv₀ fun w hw => pow_ne_zero 2
                (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw).symm ▸ hδ.ne'))).mul
                (h1d.continuousOn.mono fun w hw => by
                  rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm.mp hw]; linarith))
          have hint2 : CircleIntegrable (fun w : ℂ => g 0 * (w ^ 2)⁻¹) 0 δ :=
            ContinuousOn.circleIntegrable hδ.le
              (continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun w hw => pow_ne_zero 2
                (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw).symm ▸ hδ.ne'))))
          rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hint1 hint2]
          refine circleIntegral.integral_congr hδ.le fun w hw => ?_
          have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hw).symm ▸ hδ.ne')
          rw [dslope_of_ne _ hw0, slope_def_field]
          simp only [sub_zero, smul_eq_mul]
          field_simp
        have hzero : (∮ w in C(0, δ), (w ^ 2)⁻¹) = 0 := by
          -- `-w⁻¹` is a primitive of `(w^2)⁻¹` on `sphere 0 δ`!
          have := circleIntegral.integral_sub_zpow_of_ne (n := (-2 : ℤ)) (by norm_num) (0 : ℂ) (0 : ℂ) δ
          simpa [sub_zero, zpow_neg] using this
        rw [hcongr, hzero, mul_zero, sub_zero] at hci
        have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        exact (eq_inv_mul_iff_mul_eq₀ hpi).mpr hci.symm
    exact hcf
  have hGd0 : DifferentiableAt ℂ G (z₀ - z₀) := by
    rw [sub_self]; exact hGd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hGdiff : DifferentiableAt ℂ (fun z => G (z - z₀)) z₀ :=
    DifferentiableAt.comp (f := fun z => z - z₀) z₀ hGd0
      (differentiable_id.sub_const z₀).differentiableAt
  refine (hGdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
  have hu : z - z₀ ∈ ball (0 : Fin n → ℂ) δ := by
    rw [mem_ball, dist_eq_norm] at hz; simpa using hz
  have := heq (z - z₀) hu; rwa [add_sub_cancel] at this

/-- Maximal ideal of `HolomorphicGerm n` is generated by `coordGerm 0, …, coordGerm (n - 1)`. -/
lemma maximalIdeal_eq_span_coord (n : ℕ) :
    IsLocalRing.maximalIdeal (HolomorphicGerm n) =
      Ideal.span (Set.range (coordGerm (n := n))) := by
  apply le_antisymm
  · intro φ hφ
    rw [mem_maximalIdeal_holomorphicGerm] at hφ
    rcases exists_ball_rep φ with ⟨f, r, hr, hf, hfeq⟩
    have hf0 : f 0 = 0 := (evalZero_mk hfeq) ▸ hφ
    let pderiv : Fin n → (Fin n → ℂ) → ℂ := fun i z =>
      deriv (fun w : ℂ => f (z + w • Pi.single i (1 : ℂ))) 0
    have hpdiff : ∀ i : Fin n, DifferentiableOn ℂ (pderiv i) (ball 0 r) :=
      fun i => differentiableOn_partialDeriv hf i
    let g : Fin n → (Fin n → ℂ) → ℂ := fun i z =>
      ∫ t in (0 : ℝ)..1, pderiv i ((t : ℂ) • z)
    have hgdiff : ∀ i : Fin n, DifferentiableOn ℂ (g i) (ball 0 (r / 4)) := by
      intro i z₀ hz₀
      refine DifferentiableAt.differentiableWithinAt ?_
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℂ) (3 * r / 4)).exists_bound_of_continuousOn
        ((hpdiff i).continuousOn.mono (closedBall_subset_ball (by linarith)))
      let M' := max M 0
      let B : ℝ := M' / (r / 8)
      have hsc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ ball z₀ (r / 8),
          (t : ℂ) • z ∈ closedBall (0 : Fin n → ℂ) (3 * r / 8) := by
        intro t ht z hz
        rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have h1 : ‖z₀‖ < r / 4 := by simpa using hz₀
        have h2 : ‖z - z₀‖ < r / 8 := by simpa [dist_eq_norm] using hz
        have hzn : ‖z‖ ≤ 3 * r / 8 := by
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ 3 * r / 8 := by linarith
        exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hzn
      have hfb : ∀ u ∈ closedBall (0 : Fin n → ℂ) (3 * r / 8),
          ‖fderiv ℂ (pderiv i) u‖ ≤ B := fun u hu =>
        norm_fderiv_le_of_bound (by positivity) (le_max_right _ _)
          ((hpdiff i).mono fun v hv => by
            rw [mem_closedBall_zero_iff] at hu; rw [mem_ball, dist_eq_norm] at hv
            rw [mem_ball_zero_iff]
            calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
              _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
              _ < r := by linarith)
          fun v hv => (hM v (by
            rw [mem_closedBall_zero_iff] at hu ⊢; rw [mem_closedBall, dist_eq_norm] at hv
            calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
              _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
              _ ≤ 3 * r / 4 := by linarith)).trans (le_max_left _ _)
      let G' : (Fin n → ℂ) → ℝ → ((Fin n → ℂ) →L[ℂ] ℂ) := fun z t =>
        (t : ℂ) • fderiv ℂ (pderiv i) ((t : ℂ) • z)
      have hh : HasFDerivAt (fun z => ∫ t in (0 : ℝ)..1, pderiv i ((t : ℂ) • z))
          (∫ t in (0 : ℝ)..1, G' z₀ t) z₀ := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (𝕜 := ℂ) (μ := volume.restrict (Set.Ioc 0 1))
          (F := fun z (t : ℝ) => pderiv i ((t : ℂ) • z)) (F' := G')
          (x₀ := z₀) (s := ball z₀ (r / 8)) (bound := fun _ => B)
          (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r / 8)))
          ?_ ?_ ?_ ?_ ?_ ?_
        · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r / 8))] with z hz
          exact (((hpdiff i).continuousOn.comp
            (Complex.continuous_ofReal.smul continuous_const).continuousOn
            fun t ht => closedBall_subset_ball (by linarith)
              (hsc t ht z hz)).aestronglyMeasurable measurableSet_Icc).mono_set
            Set.Ioc_subset_Icc_self
        · exact ((hpdiff i).continuousOn.comp
            (Complex.continuous_ofReal.smul continuous_const).continuousOn
            fun t ht => closedBall_subset_ball (by linarith)
              (hsc t ht z₀ (mem_ball_self (by positivity)))).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        · have hcfderiv : ContinuousOn (fderiv ℂ (pderiv i)) (ball 0 r) := by
            have heq : Set.EqOn (fun w : Fin n → ℂ => ∑ k : Fin n,
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k).smulRight
                  (deriv (fun ζ : ℂ => pderiv i (w + ζ • Pi.single k (1 : ℂ))) 0))
                (fderiv ℂ (pderiv i)) (ball 0 r) := fun w hw => by
              have hdw : DifferentiableAt ℂ (pderiv i) w :=
                (hpdiff i w hw).differentiableAt (isOpen_ball.mem_nhds hw)
              ext v; simp only [sum_apply,
                ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
              have hdk : ∀ k : Fin n,
                  deriv (fun ζ : ℂ => pderiv i (w + ζ • Pi.single k (1 : ℂ))) 0 =
                    fderiv ℂ (pderiv i) w (Pi.single k 1) := fun k => by
                have h1 : HasDerivAt (fun ζ : ℂ => w + ζ • Pi.single k (1 : ℂ))
                    (Pi.single k 1) 0 := by
                  simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single k (1 : ℂ)) |>.const_add w
                have h2 : HasFDerivAt (pderiv i) (fderiv ℂ (pderiv i) w) (w + (0 : ℂ) • Pi.single k 1) := by
                  simpa using hdw.hasFDerivAt
                exact (h2.comp_hasDerivAt 0 h1).deriv
              simp_rw [hdk, ← map_smul]; rw [← map_sum]
              congr 1; ext j; rw [Finset.sum_apply]
              simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            refine (continuousOn_finsetSum _ fun k _ => ?_).congr heq.symm
            exact ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) ℂ
              (ContinuousLinearMap.proj k) |>.continuous.comp_continuousOn
              (differentiableOn_partialDeriv (hpdiff i) k).continuousOn
          have hcf : ContinuousOn (fun t : ℝ => G' z₀ t) (Set.Icc 0 1) :=
            Complex.continuous_ofReal.continuousOn.smul
              (hcfderiv.comp
                (Complex.continuous_ofReal.smul continuous_const).continuousOn
                fun t ht => closedBall_subset_ball (by linarith)
                  (hsc t ht z₀ (mem_ball_self (by positivity))))
          exact (hcf.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
        · rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun t ht z hz => ?_
          have ht' := Set.Ioc_subset_Icc_self ht
          change ‖(t : ℂ) • fderiv ℂ (pderiv i) ((t : ℂ) • z)‖ ≤ B
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2).trans (hfb _ (hsc t ht' z hz))
        · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
        · rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun t ht z hz => ?_
          have ht' := Set.Ioc_subset_Icc_self ht
          have h1 := ((hpdiff i).differentiableAt (isOpen_ball.mem_nhds
            (closedBall_subset_ball (by linarith) (hsc t ht' z hz)))).hasFDerivAt
          exact (h1.comp z ((hasFDerivAt_id z).const_smul (t : ℂ))).congr_fderiv
            (by ext v; simp [G'])
      exact hh.differentiableAt
    have hftc : ∀ z ∈ ball (0 : Fin n → ℂ) (r / 4), f z = ∑ i : Fin n, g i z * z i := by
      intro z hz
      have hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => f ((s : ℂ) • z))
            (∑ i : Fin n, z i * pderiv i ((t : ℂ) • z)) t := by
        intro t ht
        have htz : (t : ℂ) • z ∈ ball (0 : Fin n → ℂ) r := by
          rw [mem_ball_zero_iff] at hz ⊢
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
            _ < r := by linarith
        have hfd := (hf.differentiableAt (isOpen_ball.mem_nhds htz)).hasFDerivAt
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) • z) ((1 : ℂ) • z) t :=
          HasDerivAt.smul_const (Complex.ofRealCLM.hasDerivAt (x := t)) z
        rw [one_smul] at hlin
        refine ((hfd.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv ?_
        change fderiv ℂ f ((t : ℂ) • z) z = _
        conv_lhs => rw [show z = ∑ i : Fin n, z i • Pi.single i (1 : ℂ) from by
          ext j; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]; congr 1
        have hfd' : HasFDerivAt f (fderiv ℂ f ((t : ℂ) • z)) ((t : ℂ) • z + (0 : ℂ) • Pi.single i 1) := by
          simpa using hfd
        have hstep : HasDerivAt (fun w : ℂ => (t : ℂ) • z + w • (Pi.single i (1 : ℂ) : Fin n → ℂ))
            (Pi.single i (1 : ℂ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
            (Pi.single i (1 : ℂ) : Fin n → ℂ)).const_add ((t : ℂ) • z)
        have hcomp : HasDerivAt (fun w : ℂ => f ((t : ℂ) • z + w • Pi.single i 1))
            ((fderiv ℂ f ((t : ℂ) • z)) (Pi.single i 1)) 0 :=
          HasFDerivAt.comp_hasDerivAt (0 : ℂ) hfd' hstep
        have hzeq : ∑ j : Fin n, z j • (Pi.single j (1 : ℂ) : Fin n → ℂ) = z := by
          ext k; simp [Pi.single_apply]
        dsimp [pderiv]; conv_lhs => rw [hzeq]
        exact hcomp.deriv.symm
      have hint : ∀ i : Fin n, IntervalIntegrable (fun t : ℝ => z i * pderiv i ((t : ℂ) • z))
          volume 0 1 := fun i =>
        (continuous_const.continuousOn.mul ((hpdiff i).continuousOn.comp
          (show Continuous (fun t : ℝ => (t : ℂ) • z) from
            Complex.continuous_ofReal.smul continuous_const).continuousOn fun t ht => by
            rw [Set.uIcc_of_le zero_le_one] at ht
            rw [mem_ball_zero_iff] at hz ⊢
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
              _ < r := by linarith)).intervalIntegrable
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht => (hpath t ht).continuousAt.continuousWithinAt)
        (fun t ht => hpath t (Set.Ioo_subset_Icc_self ht))
        ((continuousOn_finsetSum Finset.univ fun i _ => continuous_const.continuousOn.mul ((hpdiff i).continuousOn.comp (show Continuous (fun t : ℝ => (t : ℂ) • z) from Complex.continuous_ofReal.smul continuous_const).continuousOn fun t ht => by rw [Set.uIcc_of_le zero_le_one] at ht; rw [mem_ball_zero_iff] at hz ⊢; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)).trans_lt (by linarith))).intervalIntegrable)
      simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, hf0, sub_zero] at h1
      rw [← h1, intervalIntegral.integral_finsetSum fun i _ => hint i]
      exact Finset.sum_congr rfl fun i _ => by
        rw [intervalIntegral.integral_const_mul, mul_comm]
    let γ : Fin n → HolomorphicGerm n := fun i =>
      mkGerm (g i) isOpen_ball (mem_ball_self (by positivity)) (hgdiff i)
    have hφeq : φ = ∑ i : Fin n, γ i * coordGerm i := by
      apply Subtype.ext
      rw [← hfeq, AddSubmonoidClass.coe_finsetSum]
      have hcoe : (∑ i : Fin n, (γ i * coordGerm i).1) =
          (↑(fun z : Fin n → ℂ => ∑ i : Fin n, g i z * z i) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) := by
        change (∑ i : Fin n, (↑(fun z : Fin n → ℂ => g i z * z i) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ)) = _
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => rfl
        | insert a s has ih =>
          rw [Finset.sum_insert has, ih]
          exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
            simp [Finset.sum_insert has])
      rw [hcoe]
      refine Filter.Germ.coe_eq.mpr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r / 4))] with z hz
        using hftc z hz
    rw [hφeq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (γ i) (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_maximalIdeal_holomorphicGerm (coordGerm i)).mpr rfl

/-! ### Newton's identities, Weierstrass Preparation, and Weierstrass Division -/

noncomputable def newtonElem (s : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | t + 1 => ((t + 1 : ℂ)⁻¹) *
      ∑ j : Fin (t + 1), (-1 : ℂ) ^ (j : ℕ) * newtonElem s (t - j) * s (j + 1)

/-- Elementary symmetric polynomial on a multiset `M : Multiset ℂ`, and its expansion
`∏ α ∈ M, (w - α) = ∑ t ∈ range (M.card + 1), (-1)^t * M.esymm t * w^(M.card - t)`. -/
lemma esymm_zero_eq_one (K : Multiset ℂ) : K.esymm 0 = 1 := by simp [Multiset.esymm]

lemma multiset_esymm_cons (a : ℂ) (L : Multiset ℂ) (n : ℕ) :
    (a ::ₘ L).esymm (n + 1) = L.esymm (n + 1) + a * L.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons]
  congr 1
  generalize Multiset.powersetCard n L = K
  induction K using Multiset.induction_on with
  | empty => simp
  | cons x xs ih => simp [ih]; ring

lemma multiset_prod_sub_eq_sum_esymm (M : Multiset ℂ) (w : ℂ) :
    (M.map (fun α => w - α)).prod =
      ∑ t ∈ Finset.range (M.card + 1), (-1 : ℂ) ^ t * M.esymm t * w ^ (M.card - t) := by
  induction M using Multiset.induction_on with
  | empty => simp [Multiset.esymm]
  | cons a L ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, esymm_zero_eq_one, Nat.sub_zero]
    -- Compare `(w - a) * ∑_{t=0}^{|L|} (-1)^t e_t w^{|L|-t}` with `w^{|L|+1} + ∑_{k=0}^{|L|} (-1)^{k+1} (e_{k+1} + a e_k) w^{|L|-k}`
    have hsplit :
        ∑ k ∈ Finset.range (L.card + 1),
          (-1 : ℂ) ^ (k + 1) * (a ::ₘ L).esymm (k + 1) * w ^ (L.card + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (L.card + 1),
          (-1 : ℂ) ^ (k + 1) * L.esymm (k + 1) * w ^ (L.card - k)) +
        (-a) * (∑ k ∈ Finset.range (L.card + 1),
          (-1 : ℂ) ^ k * L.esymm k * w ^ (L.card - k)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [multiset_esymm_cons, Nat.succ_sub_succ_eq_sub, pow_succ (-1 : ℂ)]; ring
    rw [hsplit]
    have hlast : L.esymm (L.card + 1) = 0 := by
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (Nat.lt_succ_self L.card)]; simp
    have hw_sum :
        w * (∑ t ∈ Finset.range (L.card + 1), (-1 : ℂ) ^ t * L.esymm t * w ^ (L.card - t)) =
        w ^ (L.card + 1) +
          ∑ k ∈ Finset.range (L.card + 1),
            (-1 : ℂ) ^ (k + 1) * L.esymm (k + 1) * w ^ (L.card - k) := by
      conv_lhs => rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ (f := fun k => (-1 : ℂ) ^ (k + 1) * L.esymm (k + 1) * w ^ (L.card - k))]
      simp only [hlast, mul_zero, zero_mul, add_zero, pow_zero, one_mul, esymm_zero_eq_one,
        Nat.sub_zero, mul_add, Finset.mul_sum]
      rw [add_comm _ (w * w ^ L.card), ← pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hsub : L.card - k = (L.card - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ']; ring
    linear_combination hw_sum

lemma newton_eq_esymm (M : Multiset ℂ) (t : ℕ) :
    newtonElem (fun j => (M.map (fun α : ℂ => α ^ j)).sum) t = M.esymm t := by
  have hid : ∀ (L : Multiset ℂ) (m : ℕ),
      ((m + 1 : ℂ)) * L.esymm (m + 1) =
        ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m - j) *
          (L.map (fun α : ℂ => α ^ ((j : ℕ) + 1))).sum := by
    intro L
    induction L using Multiset.induction_on with
    | empty =>
      intro m
      have : (0 : Multiset ℂ).esymm (m + 1) = 0 := by
        rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp)]; simp
      simp [this]
    | cons a L ihL =>
      intro m
      rw [multiset_esymm_cons]
      have h1 := ihL m
      cases m with
      | zero =>
        have hL1 : L.esymm 1 = L.sum := by
          simp [Multiset.esymm, Multiset.powersetCard_one]
        simp [hL1, esymm_zero_eq_one]; ring
      | succ m =>
        have h2 := congrArg (a * ·) (ihL m)
        have hfirst :
            ∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * (a ::ₘ L).esymm (m + 1 - j) *
              ((a ::ₘ L).map (fun α : ℂ => α ^ ((j : ℕ) + 1))).sum =
            (∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m + 1 - j) *
              (L.map (fun α : ℂ => α ^ ((j : ℕ) + 1))).sum) +
            (∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m + 1 - j) *
              a ^ ((j : ℕ) + 1)) +
            (a * ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m - j) *
              (L.map (fun α : ℂ => α ^ ((j : ℕ) + 1))).sum) +
            (∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m - j) *
              a ^ ((j : ℕ) + 2)) := by
          simp only [Multiset.map_cons, Multiset.sum_cons]
          conv_lhs => rw [Fin.sum_univ_castSucc]
          have hcongr :
              ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j.castSucc : ℕ) *
                (a ::ₘ L).esymm (m + 1 - j.castSucc) *
                (a ^ ((j.castSucc : ℕ) + 1) + (L.map (fun α => α ^ ((j.castSucc : ℕ) + 1))).sum) =
              ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) *
                (L.esymm (m + 1 - j) + a * L.esymm (m - j)) *
                (a ^ ((j : ℕ) + 1) + (L.map (fun α => α ^ ((j : ℕ) + 1))).sum) :=
            Finset.sum_congr rfl fun j _ => by
              have hsub : m + 1 - (j : ℕ) = (m - (j : ℕ)) + 1 := by omega
              simp only [Fin.val_castSucc]; rw [hsub, multiset_esymm_cons]
          rw [hcongr]
          conv_rhs =>
            arg 1; arg 1; arg 1; rw [Fin.sum_univ_castSucc]
          conv_rhs =>
            arg 1; arg 1; arg 2; rw [Fin.sum_univ_castSucc]
          rw [Finset.mul_sum]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, esymm_zero_eq_one]
          have hexp :
              ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) *
                (L.esymm (m + 1 - j) + a * L.esymm (m - j)) *
                (a ^ ((j : ℕ) + 1) + (L.map (fun α => α ^ ((j : ℕ) + 1))).sum) =
              (∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m + 1 - j) *
                (L.map (fun α => α ^ ((j : ℕ) + 1))).sum) +
              (∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m + 1 - j) *
                a ^ ((j : ℕ) + 1)) +
              (∑ j : Fin (m + 1), a * ((-1 : ℂ) ^ (j : ℕ) * L.esymm (m - j) *
                (L.map (fun α => α ^ ((j : ℕ) + 1))).sum)) +
              (∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m - j) *
                a ^ ((j : ℕ) + 2)) := by
            simp only [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by rw [pow_succ a ((j : ℕ) + 1)]; ring
          rw [hexp]; ring
        have htele :
            (∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m + 1 - j) *
              a ^ ((j : ℕ) + 1)) +
            (∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m - j) *
              a ^ ((j : ℕ) + 2)) = a * L.esymm (m + 1) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, zero_add, pow_one,
            Fin.val_succ, Nat.succ_sub_succ_eq_sub, add_assoc]
          have h0 :
              (∑ j : Fin (m + 1), (-1 : ℂ) ^ ((j : ℕ) + 1) * L.esymm (m - j) * a ^ ((j : ℕ) + 2)) +
              (∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) * L.esymm (m - j) * a ^ ((j : ℕ) + 2)) = 0 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun j _ => by rw [pow_succ (-1 : ℂ)]; ring
          rw [h0, add_zero, mul_comm]
        rw [hfirst, ← h1, ← h2]
        push_cast at h1 h2 ⊢
        linear_combination -htele
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp [newtonElem, esymm_zero_eq_one]
    | succ t =>
      simp only [newtonElem]
      have hc :
          ∑ j : Fin (t + 1), (-1 : ℂ) ^ (j : ℕ) *
            newtonElem (fun k => (M.map (fun α => α ^ k)).sum) (t - j) *
            (M.map (fun α => α ^ ((j : ℕ) + 1))).sum =
          ∑ j : Fin (t + 1), (-1 : ℂ) ^ (j : ℕ) * M.esymm (t - j) *
            (M.map (fun α => α ^ ((j : ℕ) + 1))).sum :=
        Finset.sum_congr rfl fun j _ => by rw [ih (t - j) (by omega)]
      rw [hc, ← hid M t, inv_mul_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero t)]

/-- 1D finite-zero factorization on a disc: if `g : ℂ → ℂ` is holomorphic on `ball 0 R` and
nonvanishing on `sphere 0 ρ` (`0 < ρ < R`), then `g w = (∏ α ∈ M, (w - α)) * u w` on `ball 0 R'`
(`ρ < R' ≤ R`) with all `α ∈ ball 0 ρ` and `u` holomorphic and nonvanishing on `ball 0 R'`. -/
lemma factor_zeros_on_disc {g : ℂ → ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hsph : ∀ w ∈ sphere (0 : ℂ) ρ, g w ≠ 0) :
    ∃ (M : Multiset ℂ) (u : ℂ → ℂ) (R' : ℝ),
      ρ < R' ∧ R' ≤ R ∧ (∀ α ∈ M, α ∈ ball (0 : ℂ) ρ) ∧
      DifferentiableOn ℂ u (ball 0 R') ∧ (∀ w ∈ ball (0 : ℂ) R', u w ≠ 0) ∧
      (∀ w ∈ ball (0 : ℂ) R', g w = (M.map (fun α => w - α)).prod * u w) := by
  -- Step 1: find `R' ∈ (ρ, R)` so `g w ≠ 0` whenever `ρ ≤ ‖w‖ < R'`
  have hR' : ∃ R' : ℝ, ρ < R' ∧ R' < R ∧ ∀ w, ρ ≤ ‖w‖ → ‖w‖ < R' → g w ≠ 0 := by
    by_contra hall; push Not at hall
    let seq : ℕ → ℝ := fun k => ρ + (R - ρ) / ((k : ℝ) + 2)
    have hsub_pos : 0 < R - ρ := sub_pos.mpr hρR
    have hseq : ∀ k, ∃ w : ℂ, ρ ≤ ‖w‖ ∧ ‖w‖ < seq k ∧ g w = 0 := fun k =>
      hall (seq k) (by dsimp [seq]; linarith [div_pos hsub_pos (show (0:ℝ) < k + 2 by positivity)])
        (by dsimp [seq]
            have : (R - ρ) / ((k : ℝ) + 2) < R - ρ :=
              div_lt_self hsub_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith)
    choose w hw1 hw2 hwg using hseq
    have hmemK : ∀ k, w k ∈ closedBall (0 : ℂ) ((ρ + R) / 2) := fun k => by
      rw [mem_closedBall_zero_iff]
      refine (hw2 k).le.trans ?_
      dsimp [seq]
      have : (R - ρ) / ((k : ℝ) + 2) ≤ (R - ρ) / 2 :=
        div_le_div_of_nonneg_left hsub_pos.le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    obtain ⟨w₀, _, φ, hφ, hwlim⟩ :=
      (isCompact_closedBall (0 : ℂ) ((ρ + R) / 2)).tendsto_subseq hmemK
    have hnorm : ‖w₀‖ = ρ := by
      apply le_antisymm
      · have hst : Tendsto seq atTop (nhds (ρ + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at hst
        exact le_of_tendsto_of_tendsto hwlim.norm (hst.comp hφ.tendsto_atTop)
          (Filter.Eventually.of_forall fun k => (hw2 (φ k)).le)
      · exact ge_of_tendsto hwlim.norm (Filter.Eventually.of_forall fun k => hw1 (φ k))
    have hc : ContinuousAt g w₀ :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (by simp [hnorm, hρR]))).continuousAt
    have hgw₀ : g w₀ = 0 := tendsto_nhds_unique (hc.tendsto.comp hwlim)
      (by simp [Function.comp_def, hwg])
    exact hsph w₀ (by simpa using hnorm) hgw₀
  rcases hR' with ⟨R', hρR', hR'R, hann⟩
  have hga : AnalyticOnNhd ℂ g (ball 0 R') :=
    (hg.mono (ball_subset_ball hR'R.le)).analyticOnNhd isOpen_ball
  -- Step 2: every zero `z ∈ closedBall 0 ρ` of `g` is isolated (otherwise `g ≡ 0` on `ball 0 R'`, contradicting `hsph`)
  have hne0 : ∀ z ∈ ball (0 : ℂ) R', ¬ (g =ᶠ[nhds z] 0) := by
    intro z hz hev
    have h0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 R').isPreconnected hz hev
      (show (ρ : ℂ) ∈ ball (0 : ℂ) R' by
        simp [Complex.norm_real, abs_of_pos hρ, hρR'])
    exact hsph (ρ : ℂ) (by simp [Complex.norm_real, abs_of_pos hρ]) h0
  -- Finite zero set in `closedBall 0 ρ` by compactness + isolated zeros
  have hZfin : {w ∈ closedBall (0 : ℂ) ρ | g w = 0}.Finite := by
    have hiso : ∀ z ∈ closedBall (0 : ℂ) ρ, ∃ ε > (0 : ℝ),
        ∀ w ∈ ball z ε, g w = 0 → w = z := by
      intro z hz
      have hzb : z ∈ ball (0 : ℂ) R' := closedBall_subset_ball hρR' hz
      by_cases hgz : g z = 0
      · have hev := (hga z hzb).eventually_eq_zero_or_eventually_ne_zero.resolve_left (hne0 z hzb)
        rw [eventually_nhdsWithin_iff] at hev
        rcases Metric.mem_nhds_iff.mp hev with ⟨ε, hε, hεs⟩
        exact ⟨ε, hε, fun w hw hgw => of_not_not fun hne => hεs hw hne hgw⟩
      · rcases Metric.mem_nhds_iff.mp ((hga z hzb).continuousAt.eventually_ne hgz) with ⟨ε, hε, hεs⟩
        exact ⟨ε, hε, fun w hw hgw => absurd hgw (hεs hw)⟩
    choose ε hε hεs using hiso
    classical
    obtain ⟨S, hScb, hcov⟩ := (isCompact_closedBall (0 : ℂ) ρ).elim_nhds_subcover
        (fun z => if hz : z ∈ closedBall (0 : ℂ) ρ then ball z (ε z hz) else Set.univ)
        (fun z hz => by rw [dif_pos hz]; exact isOpen_ball.mem_nhds (mem_ball_self (hε z hz)))
    refine (S.finite_toSet).subset fun w ⟨hw1, hw2⟩ => ?_
    rcases Set.mem_iUnion₂.mp (hcov hw1) with ⟨z, hzS, hwz⟩
    have hzc : z ∈ closedBall (0 : ℂ) ρ := hScb z hzS
    rw [dif_pos hzc] at hwz
    rwa [hεs z hzc w hwz hw2]
  -- Step 3: peel off finite zeros with multiplicity using `dslope`!
  classical
  have hsum_ord : ∃ N : ℕ,
      (∑ z ∈ hZfin.toFinset, (analyticOrderAt g z).toNat) = N := ⟨_, rfl⟩
  rcases hsum_ord with ⟨N, hN⟩
  suffices hstep : ∀ (N : ℕ) (g : ℂ → ℂ),
      (∀ w ∈ sphere (0 : ℂ) ρ, g w ≠ 0) →
      DifferentiableOn ℂ g (ball 0 R') →
      (∀ w, ρ ≤ ‖w‖ → ‖w‖ < R' → g w ≠ 0) →
      (hga : AnalyticOnNhd ℂ g (ball 0 R')) →
      (∀ z ∈ ball (0 : ℂ) R', ¬ (g =ᶠ[nhds z] 0)) →
      (hZf : {w ∈ closedBall (0 : ℂ) ρ | g w = 0}.Finite) →
      (∑ z ∈ hZf.toFinset, (analyticOrderAt g z).toNat) = N →
      ∃ (M : Multiset ℂ) (u : ℂ → ℂ),
        (∀ α ∈ M, α ∈ ball (0 : ℂ) ρ) ∧ DifferentiableOn ℂ u (ball 0 R') ∧
        (∀ w ∈ ball (0 : ℂ) R', u w ≠ 0) ∧
        (∀ w ∈ ball (0 : ℂ) R', g w = (M.map (fun α => w - α)).prod * u w) by
    obtain ⟨M, u, h1, h2, h3, h4⟩ :=
      hstep N g hsph (hg.mono (ball_subset_ball hR'R.le)) hann hga hne0 hZfin hN
    exact ⟨M, u, R', hρR', hR'R.le, h1, h2, h3, h4⟩
  clear hsph hg hann hga hne0 hZfin hN g
  intro N; induction N with
  | zero =>
    intro g hsph hg hann hga hne0 hZfin hN
    refine ⟨0, g, by simp, hg, ?_, by simp⟩
    intro w hw
    by_cases hlt : ‖w‖ ≤ ρ
    · intro hgw
      have hwmem : w ∈ hZfin.toFinset :=
        hZfin.mem_toFinset.mpr ⟨by simpa using hlt, hgw⟩
      have h0 : (analyticOrderAt g w).toNat = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hwmem).trans hN.le)
      have hne_top : analyticOrderAt g w ≠ ⊤ :=
        mt analyticOrderAt_eq_top.mp (hne0 w hw)
      have hpos : analyticOrderAt g w ≠ 0 :=
        (hga w hw).analyticOrderAt_ne_zero.mpr hgw
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
      rw [← hm] at h0 hpos
      have hm1 : m ≠ 0 := fun h => hpos (by simp [h])
      simp at h0; omega
    · exact hann w (le_of_not_ge hlt) (by simpa using hw)
  | succ N ih =>
    intro g hsph hg hann hga hne0 hZfin hN
    have hnonempty : hZfin.toFinset.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hN
      exact Nat.succ_ne_zero N hN.symm
    obtain ⟨α, hαmem⟩ := hnonempty
    obtain ⟨hαcb, hα0⟩ := hZfin.mem_toFinset.mp hαmem
    have hαball : α ∈ ball (0 : ℂ) ρ := by
      rw [mem_closedBall_zero_iff] at hαcb; rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne hαcb fun heq => hsph α (by simpa using heq) hα0
    have hαR' : α ∈ ball (0 : ℂ) R' := ball_subset_ball hρR'.le hαball
    let g₁ : ℂ → ℂ := dslope g α
    have hg₁d : DifferentiableOn ℂ g₁ (ball 0 R') :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hαR')).mpr hg
    have hfac : ∀ w, g w = (w - α) * g₁ w := fun w => by
      by_cases hw : w = α
      · simp [hw, hα0]
      · simp [g₁, dslope_of_ne _ hw, slope_def_field, hα0, mul_div_cancel₀ _ (sub_ne_zero.mpr hw)]
    have hg₁a : AnalyticOnNhd ℂ g₁ (ball 0 R') := hg₁d.analyticOnNhd isOpen_ball
    have hg₁_sph : ∀ w ∈ sphere (0 : ℂ) ρ, g₁ w ≠ 0 := fun w hw h0 =>
      hsph w hw (by rw [hfac w, h0, mul_zero])
    have hg₁_ann : ∀ w, ρ ≤ ‖w‖ → ‖w‖ < R' → g₁ w ≠ 0 := fun w h1 h2 h0 =>
      hann w h1 h2 (by rw [hfac w, h0, mul_zero])
    have hg₁_ne0 : ∀ z ∈ ball (0 : ℂ) R', ¬ (g₁ =ᶠ[nhds z] 0) := fun z hz hev =>
      hne0 z hz (hev.mono fun w hw => by change g w = 0; change g₁ w = 0 at hw; rw [hfac w, hw, mul_zero])
    have hZ₁_sub : {w ∈ closedBall (0 : ℂ) ρ | g₁ w = 0} ⊆ {w ∈ closedBall (0 : ℂ) ρ | g w = 0} :=
      fun w ⟨h1, h2⟩ => ⟨h1, by rw [hfac w, h2, mul_zero]⟩
    have hZ₁fin : {w ∈ closedBall (0 : ℂ) ρ | g₁ w = 0}.Finite := hZfin.subset hZ₁_sub
    -- Order at `α` drops by `1`, and at every `z ≠ α` stays unchanged!
    have hord_eq : ∀ z ∈ ball (0 : ℂ) R',
        analyticOrderAt g z = (if z = α then 1 else 0) + analyticOrderAt g₁ z := by
      intro z hz
      have hfeq : g =ᶠ[nhds z] (fun w => w - α) * g₁ :=
        Filter.Eventually.of_forall fun w => hfac w
      rw [analyticOrderAt_congr hfeq,
        analyticOrderAt_mul (f := fun w => w - α) (g := g₁) (analyticAt_id.sub analyticAt_const) (hg₁a z hz)]
      congr 1
      by_cases hza : z = α
      · subst hza
        rw [if_pos rfl]; simpa only [pow_one, Nat.cast_one] using (analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := z) (n := 1))
      · rw [if_neg hza]; exact ((analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero).mpr (sub_ne_zero.mpr hza)

    have hsum₁ : (∑ z ∈ hZ₁fin.toFinset, (analyticOrderAt g₁ z).toNat) = N := by
      have hsub_fs : hZ₁fin.toFinset ⊆ hZfin.toFinset := fun z hz =>
        hZfin.mem_toFinset.mpr (hZ₁_sub (hZ₁fin.mem_toFinset.mp hz))
      have hsame : ∑ z ∈ hZ₁fin.toFinset, (analyticOrderAt g₁ z).toNat =
          ∑ z ∈ hZfin.toFinset, (analyticOrderAt g₁ z).toNat :=
        Finset.sum_subset hsub_fs fun z hz hnot => by
          have hzc := (hZfin.mem_toFinset.mp hz).1
          have hnz : g₁ z ≠ 0 := fun h0 => hnot (hZ₁fin.mem_toFinset.mpr ⟨hzc, h0⟩)
          have ho0 : analyticOrderAt g₁ z = 0 :=
            (hg₁a z (closedBall_subset_ball hρR' hzc)).analyticOrderAt_eq_zero.mpr hnz
          simp [ho0]
      rw [hsame]
      have hadd : (∑ z ∈ hZfin.toFinset, (analyticOrderAt g z).toNat) =
          1 + ∑ z ∈ hZfin.toFinset, (analyticOrderAt g₁ z).toNat := by
        have hpt : ∀ z ∈ hZfin.toFinset,
            (analyticOrderAt g z).toNat =
              (if z = α then 1 else 0) + (analyticOrderAt g₁ z).toNat := by
          intro z hz
          have hzR' : z ∈ ball (0 : ℂ) R' :=
            closedBall_subset_ball hρR' (hZfin.mem_toFinset.mp hz).1
          have hnt : analyticOrderAt g₁ z ≠ ⊤ :=
            mt analyticOrderAt_eq_top.mp (hg₁_ne0 z hzR')
          rw [hord_eq z hzR']
          by_cases hza : z = α
          · rcases ENat.ne_top_iff_exists.mp hnt with ⟨k, hk⟩
            rw [if_pos hza, if_pos hza, ← hk, ← Nat.cast_one, ← Nat.cast_add,
              ENat.toNat_coe, ENat.toNat_coe]
          · rw [if_neg hza, if_neg hza, zero_add, zero_add]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' _ α, if_pos hαmem]
      omega
    obtain ⟨M₁, u, hM₁, hud, hunz, hg₁eq⟩ :=
      ih g₁ hg₁_sph hg₁d hg₁_ann hg₁a hg₁_ne0 hZ₁fin hsum₁
    refine ⟨α ::ₘ M₁, u, ?_, hud, hunz, fun w hw => ?_⟩
    · intro β hβ
      rcases Multiset.mem_cons.mp hβ with rfl | hβ'
      · exact hαball
      · exact hM₁ β hβ'
    · rw [hfac w, hg₁eq w hw, Multiset.map_cons, Multiset.prod_cons, mul_assoc]

/-- Power-sum logarithmic residue formula: if `g w = (∏ α ∈ M, (w - α)) * u w` on `ball 0 R'`
(`0 < ρ < R'`) with all `α ∈ ball 0 ρ` and `u` holomorphic nonvanishing on `ball 0 R'`, then
`(2πi)⁻¹ ∮_{|w|=ρ} w^j * (deriv g w / g w) dw = ∑ α ∈ M, α^j`. -/
lemma log_residue_power_sum {g u : ℂ → ℂ} {M : Multiset ℂ} {ρ R' : ℝ}
    (hρ : 0 < ρ) (hρR' : ρ < R') (j : ℕ)
    (hM : ∀ α ∈ M, α ∈ ball (0 : ℂ) ρ)
    (hud : DifferentiableOn ℂ u (ball 0 R'))
    (hunz : ∀ w ∈ ball (0 : ℂ) R', u w ≠ 0)
    (hfac : ∀ w ∈ ball (0 : ℂ) R', g w = (M.map (fun α => w - α)).prod * u w) :
    (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ w in C(0, ρ), w ^ j * (deriv g w / g w)) =
      (M.map (fun α => α ^ j)).sum := by
  -- Logarithmic derivative: on `sphere 0 ρ`, `deriv g w / g w = (∑ α ∈ M, (w - α)⁻¹) + deriv u w / u w`
  have hlog : ∀ w ∈ sphere (0 : ℂ) ρ,
      deriv g w / g w = (M.map (fun α => (w - α)⁻¹)).sum + deriv u w / u w := by
    intro w hw
    have hwR' : w ∈ ball (0 : ℂ) R' := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hρR'
    have hprod_log : ∀ L : Multiset ℂ, (∀ α ∈ L, w ≠ α) →
        HasDerivAt (fun z : ℂ => (L.map (fun α => z - α)).prod)
          ((L.map (fun α => w - α)).prod * (L.map (fun α => (w - α)⁻¹)).sum) w := by
      intro L
      induction L using Multiset.induction_on with
      | empty => intro _; simpa using hasDerivAt_const w (1 : ℂ)
      | cons α L ihL =>
        intro hne
        have hwα : w - α ≠ 0 := sub_ne_zero.mpr (hne α (Multiset.mem_cons_self α L))
        have h1 : HasDerivAt (fun z : ℂ => z - α) 1 w := by
          simpa using (hasDerivAt_id w).sub_const α
        have h2 := ihL fun β hβ => hne β (Multiset.mem_cons_of_mem hβ)
        have hfun : (fun z : ℂ => ((α ::ₘ L).map (fun β => z - β)).prod) =
            fun z => (z - α) * (L.map (fun β => z - β)).prod := by ext z; simp
        rw [hfun]
        refine (h1.mul h2).congr_deriv ?_
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, one_mul]
        have hcancel : (w - α) * (w - α)⁻¹ = 1 := mul_inv_cancel₀ hwα
        calc (L.map (fun β => w - β)).prod + (w - α) * ((L.map (fun β => w - β)).prod * (L.map (fun β => (w - β)⁻¹)).sum)
            = (L.map (fun β => w - β)).prod * ((w - α) * (w - α)⁻¹) + (w - α) * (L.map (fun β => w - β)).prod * (L.map (fun β => (w - β)⁻¹)).sum := by rw [hcancel, mul_one, mul_assoc]
          _ = (w - α) * (L.map (fun β => w - β)).prod * ((w - α)⁻¹ + (L.map (fun β => (w - β)⁻¹)).sum) := by ring
    have hne : ∀ α ∈ M, w ≠ α := fun α hα heq => by
      subst heq
      exact (lt_irrefl ρ) (by
        have h1 := mem_ball_zero_iff.mp (hM w hα)
        rwa [mem_sphere_zero_iff_norm.mp hw] at h1)
    have hPnz : (M.map (fun α => w - α)).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 => by
        rcases Multiset.mem_map.mp h0 with ⟨α, hα, hαeq⟩
        exact sub_ne_zero.mpr (hne α hα) hαeq
    have hud_w : HasDerivAt u (deriv u w) w :=
      (hud.differentiableAt (isOpen_ball.mem_nhds hwR')).hasDerivAt
    have hgd_w : HasDerivAt g
        ((M.map (fun α => w - α)).prod * (M.map (fun α => (w - α)⁻¹)).sum * u w +
          (M.map (fun α => w - α)).prod * deriv u w) w :=
      (((hprod_log M hne).mul hud_w).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwR') fun z hz => hfac z hz))
    have hunzw := hunz w hwR'
    rw [hgd_w.deriv, hfac w hwR']
    field_simp
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  -- Integrate term-by-term:
  have hu_diff : DifferentiableOn ℂ (fun w => w ^ j * (deriv u w / u w)) (ball 0 R') :=
    (differentiableOn_id.pow j).mul
      (((hud.analyticOnNhd isOpen_ball).deriv.differentiableOn).div hud hunz)
  have hu_zero : (∮ w in C(0, ρ), w ^ j * (deriv u w / u w)) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le Set.countable_empty
      (hu_diff.continuousOn.mono (closedBall_subset_ball hρR'))
      fun w hw => hu_diff.differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hρR'.le hw.1))
  have hM_int : ∀ L : Multiset ℂ, (∀ α ∈ L, α ∈ ball (0 : ℂ) ρ) →
      (∮ w in C(0, ρ), w ^ j * (L.map (fun α => (w - α)⁻¹)).sum) =
        (2 * ↑Real.pi * Complex.I : ℂ) * (L.map (fun α => α ^ j)).sum := by
    intro L
    induction L using Multiset.induction_on with
    | empty => intro _; simp [circleIntegral]
    | cons α L ihL =>
      intro hL
      have hα : α ∈ ball (0 : ℂ) ρ := hL α (Multiset.mem_cons_self α L)
      have hL' : ∀ β ∈ L, β ∈ ball (0 : ℂ) ρ := fun β hβ => hL β (Multiset.mem_cons_of_mem hβ)
      have hc1 : ContinuousOn (fun w : ℂ => w ^ j * (w - α)⁻¹) (sphere 0 ρ) :=
        (continuousOn_id.pow j).mul ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => by
          have : w = α := sub_eq_zero.mp h0; subst this
          exact (mem_ball_zero_iff.mp hα).ne (mem_sphere_zero_iff_norm.mp hw))
      have hc2 : ContinuousOn (fun w : ℂ => w ^ j * (L.map (fun β => (w - β)⁻¹)).sum)
          (sphere 0 ρ) := by
        refine (continuousOn_id.pow j).mul ?_
        have : ∀ K : Multiset ℂ, (∀ β ∈ K, β ∈ ball (0 : ℂ) ρ) →
            ContinuousOn (fun w : ℂ => (K.map (fun β => (w - β)⁻¹)).sum) (sphere 0 ρ) := by
          intro K; induction K using Multiset.induction_on with
          | empty => intro _; simpa using continuousOn_const
          | cons β K ihK =>
            intro hK
            have heq : (fun w : ℂ => ((β ::ₘ K).map (fun γ => (w - γ)⁻¹)).sum) =
                fun w => (w - β)⁻¹ + (K.map (fun γ => (w - γ)⁻¹)).sum := by ext w; simp
            rw [heq]
            refine ContinuousOn.add ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => ?_)
              (ihK fun γ hγ => hK γ (Multiset.mem_cons_of_mem hγ))
            have : w = β := sub_eq_zero.mp h0; subst this
            exact (mem_ball_zero_iff.mp (hK w (Multiset.mem_cons_self w K))).ne
              (mem_sphere_zero_iff_norm.mp hw)
        exact this L hL'
      have hcongr : (∮ w in C(0, ρ), w ^ j * ((α ::ₘ L).map (fun β => (w - β)⁻¹)).sum) =
          (∮ w in C(0, ρ), (w - α)⁻¹ • w ^ j) +
            (∮ w in C(0, ρ), w ^ j * (L.map (fun β => (w - β)⁻¹)).sum) := by
        rw [← circleIntegral.integral_add (by
              simpa [smul_eq_mul, mul_comm] using hc1.circleIntegrable hρ.le)
            (hc2.circleIntegrable hρ.le)]
        refine circleIntegral.integral_congr hρ.le fun w _ => ?_
        simp [smul_eq_mul, mul_add, mul_comm]
      have hcauchy : (∮ w in C(0, ρ), (w - α)⁻¹ • w ^ j) =
          (2 * ↑Real.pi * Complex.I : ℂ) * α ^ j :=
        by simpa using (Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (c := (0 : ℂ)) (R := ρ) (w := α) (s := (∅ : Set ℂ)) (f := fun z : ℂ => z ^ j)
          Set.countable_empty (by simpa [mem_ball] using hα) (continuous_pow j).continuousOn
          (fun w _ => (differentiableAt_pow (𝕜 := ℂ) (x := w) j)))
      rw [hcongr, hcauchy, ihL hL', Multiset.map_cons, Multiset.sum_cons, mul_add]
  have hcongr_main :
      (∮ w in C(0, ρ), w ^ j * (deriv g w / g w)) =
      (∮ w in C(0, ρ), w ^ j * (M.map (fun α => (w - α)⁻¹)).sum) +
        (∮ w in C(0, ρ), w ^ j * (deriv u w / u w)) := by
    have hcM : ContinuousOn (fun w : ℂ => w ^ j * (M.map (fun α => (w - α)⁻¹)).sum) (sphere 0 ρ) := by
      refine (continuousOn_id.pow j).mul ?_
      revert hM; clear hlog hM_int hfac
      induction M using Multiset.induction_on with
      | empty => intro _; simpa using continuousOn_const
      | cons β K ihK =>
        intro hM

        have heq : (fun w : ℂ => ((β ::ₘ K).map (fun γ => (w - γ)⁻¹)).sum) =
            fun w => (w - β)⁻¹ + (K.map (fun γ => (w - γ)⁻¹)).sum := by ext w; simp
        rw [heq]
        refine ContinuousOn.add ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw h0 => ?_)
          (ihK fun γ hγ => hM γ (Multiset.mem_cons_of_mem hγ))
        have : w = β := sub_eq_zero.mp h0; subst this
        exact (mem_ball_zero_iff.mp (hM w (Multiset.mem_cons_self w K))).ne
          (mem_sphere_zero_iff_norm.mp hw)
    have hcu : ContinuousOn (fun w : ℂ => w ^ j * (deriv u w / u w)) (sphere 0 ρ) :=
      hu_diff.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hρR'))
    rw [← circleIntegral.integral_add (hcM.circleIntegrable hρ.le) (hcu.circleIntegrable hρ.le)]
    exact circleIntegral.integral_congr hρ.le fun w hw => by rw [hlog w hw, mul_add]
  rw [hcongr_main, hM_int M hM, hu_zero, add_zero, inv_mul_cancel_left₀ hpi]

/-- Split coordinates on `Fin (m + 1) → ℂ` via `Fin.snoc z' w`.
**Weierstrass Preparation Theorem**: if `f` is holomorphic on `ball 0 R ⊆ ℂ^{m+1}` (`R > 0`) and
`w ↦ f (Fin.snoc 0 w)` is not identically zero near `0`, then there exist `k : ℕ`, `δ > 0`, `ρ > 0`,
holomorphic coefficients `a : Fin k → (Fin m → ℂ) → ℂ` on `ball 0 δ` with `a j 0 = 0`, and a
holomorphic nonvanishing unit `u` on `ball 0 δ × ball 0 ρ` such that for all `z' ∈ ball 0 δ` and
`w ∈ ball 0 ρ`:
`f (Fin.snoc z' w) = (w ^ k + ∑ j : Fin k, a j z' * w ^ (j : ℕ)) * u (Fin.snoc z' w)`. -/
theorem weierstrass_prep {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hne : ¬ ((fun w : ℂ => f (Fin.snoc 0 w)) =ᶠ[nhds (0 : ℂ)] 0)) :
    ∃ (k : ℕ) (δ ρ : ℝ) (a : Fin k → (Fin m → ℂ) → ℂ) (u : (Fin (m + 1) → ℂ) → ℂ),
      0 < δ ∧ 0 < ρ ∧ ρ < R ∧ δ ≤ R ∧
      (∀ j : Fin k, DifferentiableOn ℂ (a j) (ball 0 δ) ∧ a j 0 = 0) ∧
      DifferentiableOn ℂ u {z | Fin.init z ∈ ball (0 : Fin m → ℂ) δ ∧ z (Fin.last m) ∈ ball 0 ρ} ∧
      (∀ z : Fin (m + 1) → ℂ, Fin.init z ∈ ball (0 : Fin m → ℂ) δ → z (Fin.last m) ∈ ball 0 ρ →
        u z ≠ 0 ∧
        f z = ((z (Fin.last m)) ^ k + ∑ j : Fin k, a j (Fin.init z) * (z (Fin.last m)) ^ (j : ℕ)) *
          u z) := by

  -- Find `ρ ∈ (0, R / 2)` so `f (Fin.snoc 0 w) ≠ 0` for all `0 < ‖w‖ ≤ ρ`
  have hf0a : AnalyticAt ℂ (fun w : ℂ => f (Fin.snoc 0 w)) 0 := by
    have hd : DifferentiableOn ℂ (fun w : ℂ => f (Fin.snoc 0 w)) (ball 0 R) := by
      refine hf.comp ?_ fun w hw => ?_
      · rw [differentiableOn_pi]; intro i; refine Fin.lastCases ?_ ?_ i
        · have he : (fun w : ℂ => (Fin.snoc (0 : Fin m → ℂ) w : Fin (m + 1) → ℂ) (Fin.last m)) = id :=
            funext fun w => by simp [Fin.snoc]
          rw [he]; exact differentiableOn_id (s := ball (0 : ℂ) R)
        · intro j
          have he : (fun w : ℂ => (Fin.snoc (0 : Fin m → ℂ) w : Fin (m + 1) → ℂ) j.castSucc) = fun _ => 0 :=
            funext fun w => by simp [Fin.snoc_castSucc]
          rw [he]; exact differentiableOn_const (0 : ℂ)
      · rw [mem_ball_zero_iff] at hw ⊢
        rw [pi_norm_lt_iff ((norm_nonneg w).trans_lt hw)]
        intro i; refine Fin.lastCases (by simpa) (fun j => by simp [(norm_nonneg w).trans_lt hw]) i
    exact (hd.analyticOnNhd isOpen_ball) 0 (mem_ball_self hR)
  have hev_nz := hf0a.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne
  rw [eventually_nhdsWithin_iff] at hev_nz
  rcases Metric.mem_nhds_iff.mp hev_nz with ⟨ρ₀, hρ₀, hρ₀s⟩
  let ρ : ℝ := min (ρ₀ / 2) (R / 3)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρR : ρ < R / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hf0_nz : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ ρ → f (Fin.snoc 0 w) ≠ 0 := fun w hwpos hwle =>
    hρ₀s (by rw [mem_ball_zero_iff]; linarith [min_le_left (ρ₀ / 2) (R / 3)])
      (norm_ne_zero_iff.mp hwpos.ne')
  -- Find `δ ∈ (0, R / 2)` so `f (Fin.snoc z' w) ≠ 0` for all `z' ∈ ball 0 δ` and `w ∈ sphere 0 ρ`
  have hsnoc_cont : Continuous (fun p : (Fin m → ℂ) × ℂ => (Fin.snoc p.1 p.2 : Fin (m + 1) → ℂ)) :=
    continuous_pi fun i => Fin.lastCases (by simpa using continuous_snd)
      (fun j => by simpa [Function.comp_def] using (continuous_apply j).comp continuous_fst) i
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < R / 2 ∧
      ∀ z' ∈ ball (0 : Fin m → ℂ) δ, ∀ w ∈ sphere (0 : ℂ) ρ, f (Fin.snoc z' w) ≠ 0 := by
    by_contra hall; push Not at hall
    let seq : ℕ → ℝ := fun k => (R / 3) / ((k : ℝ) + 1)
    have hseq : ∀ k, ∃ z' ∈ ball (0 : Fin m → ℂ) (seq k), ∃ w ∈ sphere (0 : ℂ) ρ,
        f (Fin.snoc z' w) = 0 := fun k =>
      hall (seq k) (by dsimp [seq]; positivity)
        (by dsimp [seq]
            have : (R / 3) / ((k : ℝ) + 1) ≤ R / 3 :=
              div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith)
    choose z' hz' w hw hfw using hseq
    obtain ⟨w₀, hw₀, φ, hφ, hwlim⟩ := (isCompact_sphere (0 : ℂ) ρ).tendsto_subseq hw
    have hz'lim : Tendsto (z' ∘ φ) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (mem_ball_zero_iff.mp (hz' (φ k))).le) ?_
      exact (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ.tendsto_atTop
    have hplim : Tendsto (fun k => (Fin.snoc (z' (φ k)) (w (φ k)) : Fin (m + 1) → ℂ))
        atTop (nhds (Fin.snoc 0 w₀)) :=
      (hsnoc_cont.tendsto (0, w₀)).comp (hz'lim.prodMk_nhds hwlim)
    have h0mem : (Fin.snoc (0 : Fin m → ℂ) w₀ : Fin (m + 1) → ℂ) ∈ ball 0 R := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hR]; intro i
      refine Fin.lastCases (by simp only [Fin.snoc_last, mem_sphere_zero_iff_norm.mp hw₀]; linarith)
        (fun j => by simp [hR]) i
    have hc := (hf.differentiableAt (isOpen_ball.mem_nhds h0mem)).continuousAt
    have hf0w₀ : f (Fin.snoc 0 w₀) = 0 :=
      tendsto_nhds_unique (hc.tendsto.comp hplim) (by simp [Function.comp_def, hfw])
    have hw₀n : ‖w₀‖ = ρ := mem_sphere_zero_iff_norm.mp hw₀
    exact hf0_nz w₀ (hw₀n.symm ▸ hρ) hw₀n.le hf0w₀
  rcases hδ_ex with ⟨δ, hδ, hδR, hfnz⟩
  -- Define `fw z' w = deriv (f (Fin.snoc z' ·)) w`, holomorphic in `z'`!
  let fw : (Fin m → ℂ) → ℂ → ℂ := fun z' w => deriv (fun ζ : ℂ => f (Fin.snoc z' ζ)) w
  have hfw_eq : ∀ z' w, fw z' w =
      deriv (fun ζ : ℂ => f (Fin.snoc z' w + ζ • Pi.single (Fin.last m) 1)) 0 := by
    intro z' w
    have h1 : (fun ζ : ℂ => f (Fin.snoc z' w + ζ • Pi.single (Fin.last m) 1)) =
        fun ζ => f (Fin.snoc z' (w + ζ)) := by
      ext ζ; congr 1; ext i; refine Fin.lastCases (by simp) (fun j => by
        simp [Fin.snoc_castSucc]) i
    rw [h1]
    have h2 := deriv_comp_const_add (fun u : ℂ => f (Fin.snoc z' u)) w 0
    simpa only [add_zero] using h2.symm
  have hfw_diff : DifferentiableOn ℂ
      (fun z : Fin (m + 1) → ℂ => deriv (fun ζ : ℂ => f (z + ζ • Pi.single (Fin.last m) 1)) 0)
      (ball 0 R) := differentiableOn_partialDeriv hf (Fin.last m)
  have hsnoc_in : ∀ z' ∈ ball (0 : Fin m → ℂ) δ, ∀ w ∈ ball (0 : ℂ) (R / 2),
      (Fin.snoc z' w : Fin (m + 1) → ℂ) ∈ ball 0 R := by
    intro z' hz' w hw
    rw [mem_ball_zero_iff] at hz' hw ⊢
    rw [pi_norm_lt_iff hR]; intro i
    refine Fin.lastCases (by simp; linarith)
      (fun j => by simp; exact (norm_le_pi_norm z' j).trans_lt (by linarith)) i
  have hsnoc_diff_fst : ∀ w : ℂ,
      Differentiable ℂ (fun z' : Fin m → ℂ => (Fin.snoc z' w : Fin (m + 1) → ℂ)) := fun w =>
    differentiable_pi.mpr fun i => Fin.lastCases (by simp [differentiable_const])
      (fun j => by simpa using differentiable_apply j) i
  -- Power sums `s j z' = (2πi)⁻¹ ∮_{|w|=ρ} w^j * (fw z' w / f (Fin.snoc z' w)) dw`
  let psum : ℕ → (Fin m → ℂ) → ℂ := fun j z' =>
    (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ w in C(0, ρ), w ^ j * (fw z' w / f (Fin.snoc z' w))
  have hpsum_diff : ∀ j : ℕ, DifferentiableOn ℂ (psum j) (ball 0 δ) := by
    intro j
    refine DifferentiableOn.const_mul ?_ _
    refine differentiableOn_circleIntegral_param hδ hρ ?_ ?_
    · refine (continuousOn_snd.pow j).mul (ContinuousOn.div ?_ ?_ fun ⟨z', w⟩ ⟨hz', hw⟩ =>
        hfnz z' hz' w hw)
      · have heq : Set.EqOn (Function.uncurry fw)
            ((fun z => deriv (fun ζ : ℂ => f (z + ζ • Pi.single (Fin.last m) 1)) 0) ∘
              fun p : (Fin m → ℂ) × ℂ => Fin.snoc p.1 p.2)
            (ball 0 δ ×ˢ sphere 0 ρ) := fun ⟨z', w⟩ _ => hfw_eq z' w
        exact (hfw_diff.continuousOn.comp hsnoc_cont.continuousOn fun ⟨z', w⟩ ⟨hz', hw⟩ =>
          hsnoc_in z' hz' w (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hρR)).congr heq
      · exact hf.continuousOn.comp hsnoc_cont.continuousOn fun ⟨z', w⟩ ⟨hz', hw⟩ =>
          hsnoc_in z' hz' w (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hρR)
    · intro w hw
      have hw' : w ∈ ball (0 : ℂ) (R / 2) := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw]; exact hρR
      have hd1 : DifferentiableOn ℂ (fun z' : Fin m → ℂ => fw z' w) (ball 0 δ) := by
        have heq : (fun z' => fw z' w) = fun z' =>
            deriv (fun ζ : ℂ => f (Fin.snoc z' w + ζ • Pi.single (Fin.last m) 1)) 0 :=
          funext fun z' => hfw_eq z' w
        rw [heq]
        exact hfw_diff.comp (hsnoc_diff_fst w).differentiableOn fun z' hz' => hsnoc_in z' hz' w hw'
      have hd2 : DifferentiableOn ℂ (fun z' : Fin m → ℂ => f (Fin.snoc z' w)) (ball 0 δ) :=
        hf.comp (hsnoc_diff_fst w).differentiableOn fun z' hz' => hsnoc_in z' hz' w hw'
      exact ((hd1.mul (hd2.inv fun z' hz' => hfnz z' hz' w hw)).congr fun z' _ => (div_eq_mul_inv _ _).symm).const_mul _

  -- For each `z' ∈ ball 0 δ`, factor `w ↦ f (Fin.snoc z' w)` and compute `psum j z'`!
  have hslice : ∀ z' ∈ ball (0 : Fin m → ℂ) δ,
      ∃ (M : Multiset ℂ) (uz : ℂ → ℂ) (R' : ℝ),
        ρ < R' ∧ R' ≤ R / 2 ∧ (∀ α ∈ M, α ∈ ball (0 : ℂ) ρ) ∧
        DifferentiableOn ℂ uz (ball 0 R') ∧ (∀ w ∈ ball (0 : ℂ) R', uz w ≠ 0) ∧
        (∀ w ∈ ball (0 : ℂ) R', f (Fin.snoc z' w) = (M.map (fun α => w - α)).prod * uz w) ∧
        (∀ j : ℕ, psum j z' = (M.map (fun α => α ^ j)).sum) := by
    intro z' hz'
    have h1d : DifferentiableOn ℂ (fun w : ℂ => f (Fin.snoc z' w)) (ball 0 (R / 2)) :=
      hf.comp (differentiable_pi.mpr fun i => Fin.lastCases (by simp)
        (fun j => by simp [differentiable_const]) i).differentiableOn
        fun w hw => hsnoc_in z' hz' w hw
    obtain ⟨M, uz, R', hρR', hR'R, hM, huzd, huznz, hfac⟩ :=
      factor_zeros_on_disc hρ hρR h1d (hfnz z' hz')
    refine ⟨M, uz, R', hρR', hR'R, hM, huzd, huznz, hfac, fun j =>
      log_residue_power_sum hρ hρR' j hM huzd huznz hfac⟩
  -- Degree `k` is constant on the connected ball `ball 0 δ`!
  obtain ⟨M₀, _, _, _, _, hM₀, _, _, hfac₀, hps₀⟩ := hslice 0 (mem_ball_self hδ)
  let k : ℕ := M₀.card
  have hcard_eq : ∀ z' ∈ ball (0 : Fin m → ℂ) δ, psum 0 z' = (k : ℂ) := by
    -- `psum 0` is continuous on connected `ball 0 δ` and takes values in `Set.range Nat.cast` (discrete!)
    have hval : ∀ z' ∈ ball (0 : Fin m → ℂ) δ, ∃ n : ℕ, psum 0 z' = (n : ℂ) := by
      intro z' hz'
      obtain ⟨M, _, _, _, _, _, _, _, _, hps⟩ := hslice z' hz'
      exact ⟨M.card, by simpa using hps 0⟩
    have h0eq : psum 0 0 = (k : ℂ) := by simpa [k] using hps₀ 0
    have hloc : IsLocallyConstant (fun z' : ball (0 : Fin m → ℂ) δ => psum 0 z'.1) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro ⟨z', hz'⟩
      rcases hval z' hz' with ⟨n, hn⟩
      have hc : ContinuousAt (fun x : ball (0 : Fin m → ℂ) δ => psum 0 x.1) ⟨z', hz'⟩ :=
        ContinuousAt.comp (f := Subtype.val) (g := psum 0)
          ((hpsum_diff 0).differentiableAt (isOpen_ball.mem_nhds hz')).continuousAt
          continuous_subtype_val.continuousAt
      filter_upwards [hc.eventually (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ) < 1/2)))]
        with ⟨y, hy⟩ hdist
      rcases hval y hy with ⟨n', hn'⟩
      change psum 0 y = psum 0 z'
      rw [hn, hn'] at hdist ⊢
      change dist (n' : ℂ) (n : ℂ) < 1 / 2 at hdist
      rw [dist_eq_norm] at hdist
      have hreal : |(n' : ℝ) - (n : ℝ)| < 1 / 2 := by
        have : ((n' : ℂ) - (n : ℂ)) = (((n' : ℝ) - (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rwa [this, Complex.norm_real, Real.norm_eq_abs] at hdist
      have hnn : n' = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h1
        · have : (n' : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          rw [abs_of_neg (by linarith)] at hreal; linarith
        · have : (n : ℝ) + 1 ≤ (n' : ℝ) := by exact_mod_cast h1
          rw [abs_of_pos (by linarith)] at hreal; linarith
      rw [hnn]
    have : PreconnectedSpace (ball (0 : Fin m → ℂ) δ) :=
      Subtype.preconnectedSpace (convex_ball 0 δ).isPreconnected
    intro z' hz'
    exact (IsLocallyConstant.apply_eq_of_preconnectedSpace hloc ⟨z', hz'⟩ ⟨0, mem_ball_self hδ⟩).trans h0eq
  -- Define the holomorphic coefficients `a j z' = (-1)^(k - j) * newtonElem (psum · z') (k - j)`
  let elem : ℕ → (Fin m → ℂ) → ℂ := fun t z' => newtonElem (fun j => psum j z') t
  have helem_diff : ∀ t : ℕ, DifferentiableOn ℂ (elem t) (ball 0 δ) := by
    intro t; induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero =>
        have he0 : elem 0 = fun _ : Fin m → ℂ => (1 : ℂ) := funext fun _ => by simp [elem, newtonElem]
        rw [he0]; exact differentiableOn_const (1 : ℂ)
      | succ t =>
        have heqt : elem (t + 1) = fun z' => (((t : ℂ) + 1)⁻¹) *
            ∑ j : Fin (t + 1), (-1 : ℂ) ^ (j : ℕ) * elem (t - (j : ℕ)) z' * psum ((j : ℕ) + 1) z' :=
          funext fun z' => by simp [elem, newtonElem]
        rw [heqt]
        refine DifferentiableOn.const_mul ?_ _
        exact DifferentiableOn.fun_sum fun j _ =>
          ((ih (t - (j : ℕ)) (by omega)).const_mul _).mul (hpsum_diff _)
  -- At `z' = 0`, every root `α ∈ M₀` equals `0` (since `f (Fin.snoc 0 w) ≠ 0` for `0 < ‖w‖ ≤ ρ`)!
  have hM₀_zero : ∀ α ∈ M₀, α = 0 := by
    intro α hα
    by_contra hα0
    have hαn : ‖α‖ < ρ := mem_ball_zero_iff.mp (hM₀ α hα)
    have hfα : f (Fin.snoc 0 α) = 0 := by
      rw [hfac₀ α (by rw [mem_ball_zero_iff]; linarith)]
      refine mul_eq_zero_of_left (Multiset.prod_eq_zero ?_) _
      exact Multiset.mem_map.mpr ⟨α, hα, sub_self α⟩
    exact hf0_nz α (norm_pos_iff.mpr hα0) hαn.le hfα
  have helem_zero : ∀ t : ℕ, 0 < t → elem t 0 = 0 := by
    intro t ht
    change newtonElem (fun j => psum j 0) t = 0
    have hcongr : (fun j => psum j 0) = fun j => (M₀.map (fun α => α ^ j)).sum :=
      funext hps₀
    rw [hcongr, newton_eq_esymm]
    have hM₀eq : M₀ = Multiset.replicate k (0 : ℂ) :=
      Multiset.eq_replicate.mpr ⟨rfl, hM₀_zero⟩
    rw [hM₀eq]
    cases t with
    | zero => omega
    | succ t =>
      simp only [Multiset.esymm]
      refine Multiset.sum_eq_zero fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨s, hs, rfl⟩
      have hsc : s.card = t + 1 := (Multiset.mem_powersetCard.mp hs).2
      have hsub : s ≤ Multiset.replicate k (0 : ℂ) := (Multiset.mem_powersetCard.mp hs).1
      obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
      have hy0 : y = 0 := Multiset.eq_of_mem_replicate (Multiset.mem_of_le hsub hy)
      exact Multiset.prod_eq_zero (hy0 ▸ hy)
  let a : Fin k → (Fin m → ℂ) → ℂ := fun j z' => (-1 : ℂ) ^ (k - (j : ℕ)) * elem (k - (j : ℕ)) z'
  let W : (Fin m → ℂ) → ℂ → ℂ := fun z' w =>
    w ^ k + ∑ j : Fin k, a j z' * w ^ (j : ℕ)
  have hW_eq : ∀ z' ∈ ball (0 : Fin m → ℂ) δ, ∀ (M : Multiset ℂ),
      (∀ j, psum j z' = (M.map (fun α => α ^ j)).sum) →
      ∀ w : ℂ, W z' w = (M.map (fun α => w - α)).prod := by
    intro z' hz' M hps w
    have hMc : M.card = k := by
      have h1 : (M.card : ℂ) = (k : ℂ) := by
        calc (M.card : ℂ) = psum 0 z' := by simpa using (hps 0).symm
          _ = (k : ℂ) := hcard_eq z' hz'
      exact Nat.cast_injective h1
    rw [multiset_prod_sub_eq_sum_esymm, hMc]
    have hps_fn : (fun j => psum j z') = fun j => (M.map (fun α => α ^ j)).sum := funext hps
    have hsum : ∑ t ∈ Finset.range (k + 1), (-1 : ℂ) ^ t * M.esymm t * w ^ (k - t) =
        w ^ k + ∑ j : Fin k, a j z' * w ^ (j : ℕ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, esymm_zero_eq_one, Nat.sub_zero]
      rw [add_comm]; congr 1
      -- Reindex `t ∈ range k` (representing `t + 1`) to `j : Fin k` via `j = k - 1 - t`!
      rw [← Fin.sum_univ_eq_sum_range (fun t => (-1 : ℂ) ^ (t + 1) * M.esymm (t + 1) * w ^ (k - (t + 1))) k]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun t => ?_
      change _ = a (Fin.rev t) z' * w ^ (Fin.rev t : ℕ)
      have hsub : k - ((t : ℕ) + 1) = (Fin.rev t : ℕ) := by simp [Fin.rev]
      have hsub2 : k - (Fin.rev t : ℕ) = (t : ℕ) + 1 := by simp [Fin.rev]; omega
      dsimp [a, elem]
      rw [hsub, hsub2, hps_fn, newton_eq_esymm]
    exact hsum.symm
  -- Express the unit `u z = (2πi)⁻¹ ∮_{|ζ|=ρ} (f (snoc z' ζ) / W z' ζ) / (ζ - w) dζ`!
  let Udom : Set (Fin (m + 1) → ℂ) :=
    {z | Fin.init z ∈ ball (0 : Fin m → ℂ) δ ∧ z (Fin.last m) ∈ ball (0 : ℂ) ρ}
  let u : (Fin (m + 1) → ℂ) → ℂ := fun z =>
    (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(0, ρ), (ζ - z (Fin.last m))⁻¹ *
        (f (Fin.snoc (Fin.init z) ζ) / W (Fin.init z) ζ)
  have hW_nz_sph : ∀ z' ∈ ball (0 : Fin m → ℂ) δ, ∀ ζ ∈ sphere (0 : ℂ) ρ, W z' ζ ≠ 0 := by
    intro z' hz' ζ hζ
    obtain ⟨M, _, _, _, _, hM, _, _, _, hps⟩ := hslice z' hz'
    rw [hW_eq z' hz' M hps ζ]
    refine Multiset.prod_ne_zero fun hx => ?_
    rcases Multiset.mem_map.mp hx with ⟨α, hα, h0⟩
    have : ζ = α := sub_eq_zero.mp h0; subst this
    exact (mem_ball_zero_iff.mp (hM ζ hα)).ne (mem_sphere_zero_iff_norm.mp hζ)
  have hW_diff_fst : ∀ ζ : ℂ, DifferentiableOn ℂ (fun z' => W z' ζ) (ball 0 δ) := fun ζ =>
    (DifferentiableOn.fun_sum fun j _ => ((helem_diff _).const_mul _).mul_const _).const_add _
  have hW_cont : ContinuousOn (Function.uncurry W) (ball 0 δ ×ˢ (Set.univ : Set ℂ)) :=
    (continuousOn_snd.pow k).add (continuousOn_finsetSum _ fun j _ =>
      ((continuousOn_const.mul ((helem_diff _).continuousOn.comp continuousOn_fst
        fun p hp => hp.1))).mul (continuousOn_snd.pow _))
  have hu_spec : ∀ z ∈ Udom, u z ≠ 0 ∧ f z = W (Fin.init z) (z (Fin.last m)) * u z := by
    intro z ⟨hz', hw⟩
    obtain ⟨M, uz, R', hρR', _, hM, huzd, huznz, hfac, hps⟩ := hslice (Fin.init z) hz'
    have hu_eq : u z = uz (z (Fin.last m)) := by
      have hcauchy : (∮ ζ in C(0, ρ), (ζ - z (Fin.last m))⁻¹ • uz ζ) =
          (2 * ↑Real.pi * Complex.I : ℂ) * uz (z (Fin.last m)) := by
        simpa [smul_eq_mul] using Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          Set.countable_empty hw (huzd.continuousOn.mono (closedBall_subset_ball hρR'))
          (fun ζ hζ => huzd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hρR'.le hζ.1)))
      have hcongr : (∮ ζ in C(0, ρ), (ζ - z (Fin.last m))⁻¹ *
          (f (Fin.snoc (Fin.init z) ζ) / W (Fin.init z) ζ)) =
          ∮ ζ in C(0, ρ), (ζ - z (Fin.last m))⁻¹ • uz ζ :=
        circleIntegral.integral_congr hρ.le fun ζ hζ => by
          have hζR' : ζ ∈ ball (0 : ℂ) R' := by
            rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hρR'
          have hWnz := hW_nz_sph (Fin.init z) hz' ζ hζ
          rw [hfac ζ hζR', ← hW_eq (Fin.init z) hz' M hps ζ, mul_div_cancel_left₀ _ hWnz, smul_eq_mul]
      have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      dsimp [u]; rw [hcongr]
      exact ((eq_inv_mul_iff_mul_eq₀ hpi).mpr hcauchy.symm).symm
    rw [hu_eq]
    have hwR' : z (Fin.last m) ∈ ball (0 : ℂ) R' := ball_subset_ball hρR'.le hw
    refine ⟨huznz _ hwR', ?_⟩
    have hzeq : Fin.snoc (Fin.init z) (z (Fin.last m)) = z := Fin.snoc_init_self z
    conv_lhs => rw [← hzeq]
    rw [hfac _ hwR', hW_eq (Fin.init z) hz' M hps]
  have hu_diff : DifferentiableOn ℂ u Udom := by
    -- Rewrite on `ball 0 (min δ ρ)`? Even better: apply `differentiableOn_circleIntegral_param` after scaling `z` into a single ball!
    intro z₀ ⟨hz₀', hw₀⟩
    have hε : ∃ ε > (0 : ℝ), ∀ v ∈ ball (0 : Fin (m + 1) → ℂ) ε, z₀ + v ∈ Udom := by
      have ho : IsOpen Udom :=
        IsOpen.inter
          ((isOpen_ball (x := (0 : Fin m → ℂ)) (ε := δ)).preimage
            (show Continuous (fun z : Fin (m + 1) → ℂ => Fin.init z) from
              continuous_pi fun j : Fin m => continuous_apply j.castSucc))
          ((isOpen_ball (x := (0 : ℂ)) (ε := ρ)).preimage
            (show Continuous (fun z : Fin (m + 1) → ℂ => z (Fin.last m)) from
              continuous_apply (Fin.last m)))
      rcases Metric.isOpen_iff.mp ho z₀ ⟨hz₀', hw₀⟩ with ⟨ε, hε, hs⟩
      exact ⟨ε, hε, fun v hv => hs (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hv)⟩
    rcases hε with ⟨ε, hε, hεU⟩
    have hinit_diff : Differentiable ℂ (fun z : Fin (m + 1) → ℂ => Fin.init z) :=
      differentiable_pi.mpr fun j => differentiable_apply j.castSucc
    have hsub_ne : ∀ v ∈ ball (0 : Fin (m + 1) → ℂ) ε, ∀ ζ ∈ sphere (0 : ℂ) ρ,
        ζ - (z₀ + v) (Fin.last m) ≠ 0 := by
      intro v hv ζ hζ h0
      have hw := (hεU v hv).2
      have : ζ = (z₀ + v) (Fin.last m) := sub_eq_zero.mp h0
      rw [← this] at hw
      exact (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hζ)
    have hvd : DifferentiableOn ℂ (fun v => u (z₀ + v)) (ball 0 ε) := by
      refine DifferentiableOn.const_mul ?_ _
      refine differentiableOn_circleIntegral_param hε hρ ?_ ?_
      · refine ContinuousOn.mul ?_ (ContinuousOn.div ?_ ?_ fun ⟨v, ζ⟩ ⟨hv, hζ⟩ =>
          hW_nz_sph _ (hεU v hv).1 ζ hζ)
        · exact (continuousOn_snd.sub (((continuous_apply (Fin.last m)).comp
            (continuous_const.add continuous_fst)).continuousOn)).inv₀
            fun ⟨v, ζ⟩ ⟨hv, hζ⟩ => hsub_ne v hv ζ hζ
        · exact hf.continuousOn.comp
            (hsnoc_cont.comp ((hinit_diff.continuous.comp
              (continuous_const.add continuous_fst)).prodMk continuous_snd)).continuousOn
            fun ⟨v, ζ⟩ ⟨hv, hζ⟩ => hsnoc_in _ (hεU v hv).1 ζ
              (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hρR)
        · exact hW_cont.comp
            ((hinit_diff.continuous.comp (continuous_const.add continuous_fst)).prodMk
              continuous_snd).continuousOn
            fun ⟨v, ζ⟩ ⟨hv, _⟩ => ⟨(hεU v hv).1, Set.mem_univ ζ⟩
      · intro ζ hζ
        have hζ' : ζ ∈ ball (0 : ℂ) (R / 2) := by
          rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hρR
        have hsh : Differentiable ℂ (fun v : Fin (m + 1) → ℂ => z₀ + v) :=
          differentiable_id.const_add z₀
        have hl : DifferentiableOn ℂ (fun v : Fin (m + 1) → ℂ => ζ - (z₀ + v) (Fin.last m))
            (ball 0 ε) :=
          (differentiableOn_const (𝕜 := ℂ) ζ).sub
            (((differentiable_apply (Fin.last m)).comp hsh).differentiableOn)
        have h1 : DifferentiableOn ℂ (fun v : Fin (m + 1) → ℂ => (ζ - (z₀ + v) (Fin.last m))⁻¹)
            (ball 0 ε) := hl.inv fun v hv => hsub_ne v hv ζ hζ
        have h2 : DifferentiableOn ℂ
            (fun v : Fin (m + 1) → ℂ => f (Fin.snoc (Fin.init (z₀ + v)) ζ)) (ball 0 ε) :=
          hf.comp ((hsnoc_diff_fst ζ).comp (hinit_diff.comp hsh)).differentiableOn
            fun v hv => hsnoc_in _ (hεU v hv).1 ζ hζ'
        have h3 : DifferentiableOn ℂ
            (fun v : Fin (m + 1) → ℂ => W (Fin.init (z₀ + v)) ζ) (ball 0 ε) :=
          (hW_diff_fst ζ).comp (hinit_diff.comp hsh).differentiableOn fun v hv => (hεU v hv).1
        exact h1.mul ((h2.mul (h3.inv fun v hv => hW_nz_sph (Fin.init (z₀ + v)) (hεU v hv).1 ζ hζ)).congr fun _ _ => (div_eq_mul_inv _ _).symm)
    have hvd0 : DifferentiableAt ℂ (fun v => u (z₀ + v)) (z₀ - z₀) := by
      rw [sub_self]; exact hvd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))
    have hat : DifferentiableAt ℂ (fun z => u (z₀ + (z - z₀))) z₀ :=
      DifferentiableAt.comp (f := fun z => z - z₀) z₀ hvd0
        (differentiable_id.sub_const z₀).differentiableAt
    exact (hat.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
      congrArg u (add_sub_cancel z₀ z).symm)).differentiableWithinAt
  refine ⟨k, δ, ρ, a, u, hδ, hρ, hρR.trans (by linarith), hδR.le.trans (by linarith),
    fun j => ⟨(helem_diff _).const_mul _, by
      dsimp [a]; rw [helem_zero _ (by omega), mul_zero]⟩,
    hu_diff, fun z hz' hw => hu_spec z ⟨hz', hw⟩⟩

/-- **Weierstrass Division Theorem (for germs)**: given a monic Weierstrass polynomial germ
`W = z_m^k + ∑_{j < k} a_j(z') * z_m^j` with `a_j ∈ maximalIdeal (HolomorphicGerm m)`, every
`g ∈ HolomorphicGerm (m + 1)` can be written `g = W * q + ∑_{j < k} r_j(z') * z_m^j` with
`q ∈ HolomorphicGerm (m + 1)` and `r_j ∈ HolomorphicGerm m`. -/
noncomputable def initEmbed (m : ℕ) : HolomorphicGerm m →ₐ[ℂ] HolomorphicGerm (m + 1) :=
  compAlgHom Fin.init isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun j => differentiable_apply j.castSucc).differentiableOn
    (by ext j; simp [Fin.init])

lemma initEmbed_coordGerm (m : ℕ) (j : Fin m) :
    initEmbed m (coordGerm j) = coordGerm j.castSucc :=
  Subtype.ext (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ : Fin (m + 1) → ℂ => rfl))

theorem weierstrass_div_germ {m k : ℕ} (a : Fin k → HolomorphicGerm m)
    (ha : ∀ j : Fin k, a j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm m))
    (g : HolomorphicGerm (m + 1)) :
    ∃ (q : HolomorphicGerm (m + 1)) (r : Fin k → HolomorphicGerm m),
      g = ((coordGerm (Fin.last m)) ^ k +
            ∑ j : Fin k, initEmbed m (a j) * (coordGerm (Fin.last m)) ^ (j : ℕ)) * q +
          ∑ j : Fin k, initEmbed m (r j) * (coordGerm (Fin.last m)) ^ (j : ℕ) := by
  -- Choose common ball `ball 0 R` for all `a j` and `g`
  choose fa Ra hRa hfad hfaeq using fun j => exists_ball_rep (a j)
  rcases exists_ball_rep g with ⟨fg, Rg, hRg, hfgd, hfgeq⟩
  have hfa0 : ∀ j : Fin k, fa j 0 = 0 := fun j =>
    (evalZero_mk (hfaeq j)) ▸ (mem_maximalIdeal_holomorphicGerm (a j)).mp (ha j)
  let R₀ : ℝ := (Finset.univ : Finset (Fin k)).fold min Rg Ra
  have hR₀_pos : 0 < R₀ := by
    dsimp [R₀]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simpa using hRg
    | insert j s _ ih => simp [lt_min (hRa j) ih]
  have hR₀_le_g : R₀ ≤ Rg := by
    dsimp [R₀]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => exact le_rfl
    | insert j s _ ih => simp only [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
  have hR₀_le_a : ∀ j : Fin k, R₀ ≤ Ra j := by
    intro j
    have hmem : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
    dsimp [R₀]
    revert hmem
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      intro hmem; simp only [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hmem with rfl | hs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hs)
  -- Pick `ρ = R₀ / 2`, then pick `δ ∈ (0, R₀ / 2]` so `∑_{j<k} ‖fa j z'‖ * ρ^j ≤ ρ^k / 2` for `z' ∈ ball 0 δ`!
  let ρ : ℝ := R₀ / 2
  have hρ : 0 < ρ := by positivity
  let W : (Fin m → ℂ) → ℂ → ℂ := fun z' w => w ^ k + ∑ j : Fin k, fa j z' * w ^ (j : ℕ)
  have hδ_ex : ∀ j : Fin k, ∃ δj > (0 : ℝ), ∀ z' ∈ ball (0 : Fin m → ℂ) δj,
      ‖fa j z'‖ * ρ ^ (j : ℕ) < ρ ^ k / (2 * ((k : ℝ) + 1)) := by
    intro j
    have hc : ContinuousAt (fun z' => ‖fa j z'‖ * ρ ^ (j : ℕ)) 0 :=
      (((hfad j).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (hRa j)))).continuousAt.norm).mul
        continuousAt_const
    have h0 : ‖fa j 0‖ * ρ ^ (j : ℕ) = 0 := by simp [hfa0 j]
    have heps : 0 < ρ ^ k / (2 * ((k : ℝ) + 1)) := by positivity
    rcases Metric.mem_nhds_iff.mp (hc.eventually (gt_mem_nhds (h0.symm ▸ heps))) with ⟨δj, hδj, hs⟩
    exact ⟨δj, hδj, hs⟩
  choose δj hδj hδjs using hδ_ex
  let δ : ℝ := (Finset.univ : Finset (Fin k)).fold min ρ δj
  have hδ : 0 < δ := by
    dsimp [δ]; induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => exact hρ
    | insert j s _ ih => simp [lt_min (hδj j) ih]
  have hδ_le_ρ : δ ≤ ρ := by
    dsimp [δ]; induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => exact le_rfl
    | insert j s _ ih => simp only [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
  have hδ_le_j : ∀ j : Fin k, δ ≤ δj j := by
    intro j; have hm := Finset.mem_univ j; dsimp [δ]; revert hm
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      intro hm; simp only [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hm with rfl | hs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hs)
  have hW_nz : ∀ z' ∈ ball (0 : Fin m → ℂ) δ, ∀ ζ ∈ sphere (0 : ℂ) ρ, W z' ζ ≠ 0 := by
    intro z' hz' ζ hζ h0
    have hζn : ‖ζ‖ = ρ := mem_sphere_zero_iff_norm.mp hζ
    have hsum_lt : ‖∑ j : Fin k, fa j z' * ζ ^ (j : ℕ)‖ < ρ ^ k := by
      calc ‖∑ j : Fin k, fa j z' * ζ ^ (j : ℕ)‖
          ≤ ∑ j : Fin k, ‖fa j z'‖ * ρ ^ (j : ℕ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, norm_pow, hζn]
        _ ≤ ∑ _j : Fin k, ρ ^ k / (2 * ((k : ℝ) + 1)) :=
            Finset.sum_le_sum fun j _ => (hδjs j z' (ball_subset_ball (hδ_le_j j) hz')).le
        _ = (k : ℝ) * (ρ ^ k / (2 * ((k : ℝ) + 1))) := by simp
        _ < ρ ^ k := by
            have hpk : 0 < ρ ^ k := pow_pos hρ k
            have hk1 : 0 < 2 * ((k : ℝ) + 1) := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hk1]
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have heq : ζ ^ k = -(∑ j : Fin k, fa j z' * ζ ^ (j : ℕ)) := eq_neg_of_add_eq_zero_left h0
    have := congrArg norm heq
    rw [norm_pow, hζn, norm_neg] at this
    linarith
  -- Cauchy quotient `fq z = (2πi)⁻¹ ∮_{|ζ|=ρ} (ζ - z_m)⁻¹ * (fg(snoc z' ζ) / W z' ζ) dζ`
  let fq : (Fin (m + 1) → ℂ) → ℂ := fun z =>
    (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(0, ρ), (ζ - z (Fin.last m))⁻¹ *
        (fg (Fin.snoc (Fin.init z) ζ) / W (Fin.init z) ζ)
  -- Divided difference `(W z' ζ - W z' w) / (ζ - w) = ∑_{j : Fin k} P_j(z', ζ) * w^j`!
  let P : Fin k → (Fin m → ℂ) → ℂ → ℂ := fun j z' ζ =>
    ζ ^ (k - 1 - (j : ℕ)) +
      ∑ i : Fin k, if (j : ℕ) < (i : ℕ) then fa i z' * ζ ^ ((i : ℕ) - 1 - (j : ℕ)) else 0
  have hdiv_diff : ∀ (z' : Fin m → ℂ) (ζ w : ℂ),
      W z' ζ - W z' w = (ζ - w) * ∑ j : Fin k, P j z' ζ * w ^ (j : ℕ) := by
    intro z' ζ w
    have hgeom : ∀ d : ℕ, ζ ^ d - w ^ d = (ζ - w) * ∑ s ∈ Finset.range d, ζ ^ (d - 1 - s) * w ^ s := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, mul_add]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have hcongr : ∑ s ∈ Finset.range d, ζ ^ (d - s) * w ^ s =
            ζ * ∑ s ∈ Finset.range d, ζ ^ (d - 1 - s) * w ^ s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_range] at hs
          have : d - s = (d - 1 - s) + 1 := by omega
          rw [this, pow_succ']; ring
        rw [hcongr, ← mul_assoc, mul_comm (ζ - w) ζ, mul_assoc, ← ih]
        simp only [pow_succ]; ring
    dsimp [W, P]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
    rw [mul_add, Fin.sum_univ_eq_sum_range (fun s => ζ ^ (k - 1 - s) * w ^ s) k, ← hgeom k]
    rw [add_sub_add_comm]; congr 1
    rw [← Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub_i :
        (∑ x : Fin k, if (x : ℕ) < (i : ℕ) then fa i z' * ζ ^ ((i : ℕ) - 1 - (x : ℕ)) * w ^ (x : ℕ) else 0) =
        fa i z' * ∑ s ∈ Finset.range (i : ℕ), ζ ^ ((i : ℕ) - 1 - s) * w ^ s := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      simp only [← Finset.sum_filter]
      refine Finset.sum_bij (fun (x : Fin k) hx => ⟨(x : ℕ), (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.1, lt_trans b.2 i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun x _ => by simp [mul_assoc])
    rw [hsub_i, ← mul_assoc, mul_comm (ζ - w), mul_assoc, ← hgeom (i : ℕ), mul_sub]
  let fr : Fin k → (Fin m → ℂ) → ℂ := fun j z' =>
    (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(0, ρ), (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ
  have hsnoc_in : ∀ z' ∈ ball (0 : Fin m → ℂ) δ, ∀ ζ : ℂ, ‖ζ‖ < R₀ →
      (Fin.snoc z' ζ : Fin (m + 1) → ℂ) ∈ ball 0 Rg := by
    intro z' hz' ζ hζ
    rw [mem_ball_zero_iff] at hz' ⊢
    rw [pi_norm_lt_iff hRg]; intro i
    refine Fin.lastCases (by simp; linarith)
      (fun j => by
        simp; exact (norm_le_pi_norm z' j).trans_lt (by dsimp [ρ] at hδ_le_ρ; linarith [hR₀_le_g])) i
  have hsnoc_cont : Continuous (fun p : (Fin m → ℂ) × ℂ => (Fin.snoc p.1 p.2 : Fin (m + 1) → ℂ)) :=
    continuous_pi fun i => Fin.lastCases (by simpa using continuous_snd)
      (fun j => by simpa [Function.comp_def] using (continuous_apply j).comp continuous_fst) i
  have hsnoc_diff_fst : ∀ ζ : ℂ,
      Differentiable ℂ (fun z' : Fin m → ℂ => (Fin.snoc z' ζ : Fin (m + 1) → ℂ)) := fun ζ =>
    differentiable_pi.mpr fun i => Fin.lastCases (by simp [differentiable_const])
      (fun j => by simpa using differentiable_apply j) i
  have hfa_on : ∀ j : Fin k, DifferentiableOn ℂ (fa j) (ball 0 δ) := fun j =>
    (hfad j).mono (ball_subset_ball (by dsimp [ρ] at hδ_le_ρ; linarith [hR₀_le_a j]))
  have hW_cont : ContinuousOn (Function.uncurry W) (ball 0 δ ×ˢ sphere 0 ρ) :=
    (continuousOn_snd.pow k).add (continuousOn_finsetSum _ fun j _ =>
      (((hfa_on j).continuousOn.comp continuousOn_fst fun p hp => hp.1)).mul (continuousOn_snd.pow _))
  have hW_dfst : ∀ ζ : ℂ, DifferentiableOn ℂ (fun z' => W z' ζ) (ball 0 δ) := fun ζ =>
    (DifferentiableOn.fun_sum fun j _ => (hfa_on j).mul_const _).const_add _
  have hfq_diff : DifferentiableOn ℂ fq (ball 0 δ) := by
    have hinit_in : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) δ, Fin.init z ∈ ball (0 : Fin m → ℂ) δ := by
      intro z hz; rw [mem_ball_zero_iff, pi_norm_lt_iff hδ] at hz ⊢
      intro j; exact hz j.castSucc
    have hlast_in : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) δ, ‖z (Fin.last m)‖ < ρ := by
      intro z hz; rw [mem_ball_zero_iff, pi_norm_lt_iff hδ] at hz
      exact (hz (Fin.last m)).trans_le hδ_le_ρ
    have hinit_d : Differentiable ℂ (Fin.init : (Fin (m + 1) → ℂ) → (Fin m → ℂ)) :=
      differentiable_pi.mpr fun j => differentiable_apply j.castSucc
    refine DifferentiableOn.const_mul ?_ _
    refine differentiableOn_circleIntegral_param hδ hρ ?_ ?_
    · refine ContinuousOn.mul ?_ (ContinuousOn.div ?_ ?_ fun ⟨z, ζ⟩ ⟨hz, hζ⟩ =>
        hW_nz _ (hinit_in z hz) ζ hζ)
      · exact (continuousOn_snd.sub ((continuous_apply (Fin.last m)).comp continuous_fst).continuousOn).inv₀
          fun ⟨z, ζ⟩ ⟨hz, hζ⟩ h0 => (hlast_in z hz).ne
            (by have he : ζ = z (Fin.last m) := sub_eq_zero.mp h0
                rw [← he, mem_sphere_zero_iff_norm.mp hζ])
      · exact hfgd.continuousOn.comp
          (hsnoc_cont.comp ((hinit_d.continuous.comp continuous_fst).prodMk continuous_snd)).continuousOn
          fun ⟨z, ζ⟩ ⟨hz, hζ⟩ => hsnoc_in _ (hinit_in z hz) ζ
            (by rw [mem_sphere_zero_iff_norm.mp hζ]; dsimp [ρ]; linarith)
      · exact hW_cont.comp ((hinit_d.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun ⟨z, ζ⟩ ⟨hz, hζ⟩ => ⟨hinit_in z hz, hζ⟩
    · intro ζ hζ
      have hq1 : DifferentiableOn ℂ (fun z : Fin (m + 1) → ℂ => (ζ - z (Fin.last m))⁻¹) (ball 0 δ) :=
        ((differentiableOn_const (𝕜 := ℂ) ζ).sub
          (differentiable_apply (Fin.last m)).differentiableOn).inv
          fun z hz h0 => (hlast_in z hz).ne
            (by have he : ζ = z (Fin.last m) := sub_eq_zero.mp h0
                rw [← he, mem_sphere_zero_iff_norm.mp hζ])
      have hq2 : DifferentiableOn ℂ (fun z : Fin (m + 1) → ℂ => fg (Fin.snoc (Fin.init z) ζ)) (ball 0 δ) :=
        hfgd.comp ((hsnoc_diff_fst ζ).comp hinit_d).differentiableOn
          fun z hz => hsnoc_in _ (hinit_in z hz) ζ
            (by rw [mem_sphere_zero_iff_norm.mp hζ]; dsimp [ρ]; linarith)
      have hq3 : DifferentiableOn ℂ (fun z : Fin (m + 1) → ℂ => W (Fin.init z) ζ) (ball 0 δ) :=
        (hW_dfst ζ).comp hinit_d.differentiableOn fun z hz => hinit_in z hz
      exact hq1.mul ((hq2.mul (hq3.inv fun z hz => hW_nz _ (hinit_in z hz) ζ hζ)).congr fun _ _ => (div_eq_mul_inv _ _).symm)
  have hfr_diff : ∀ j : Fin k, DifferentiableOn ℂ (fr j) (ball 0 δ) := by
    intro j
    refine DifferentiableOn.const_mul ?_ _
    refine differentiableOn_circleIntegral_param hδ hρ ?_ ?_
    · refine (ContinuousOn.div ?_ hW_cont fun ⟨z', ζ⟩ ⟨hz', hζ⟩ => hW_nz z' hz' ζ hζ).mul ?_
      · exact hfgd.continuousOn.comp hsnoc_cont.continuousOn fun ⟨z', ζ⟩ ⟨hz', hζ⟩ =>
          hsnoc_in z' hz' ζ (by rw [mem_sphere_zero_iff_norm.mp hζ]; dsimp [ρ]; linarith)
      · refine (continuousOn_snd.pow _).add (continuousOn_finsetSum _ fun i _ => ?_)
        by_cases hji : (j : ℕ) < (i : ℕ)
        · simp only [if_pos hji]
          exact ((hfa_on i).continuousOn.comp continuousOn_fst fun p hp => hp.1).mul
            (continuousOn_snd.pow _)
        · simp only [if_neg hji]; exact continuousOn_const
    · intro ζ hζ
      have hr1 : DifferentiableOn ℂ (fun z' : Fin m → ℂ => fg (Fin.snoc z' ζ)) (ball 0 δ) :=
        hfgd.comp (hsnoc_diff_fst ζ).differentiableOn fun z' hz' =>
          hsnoc_in z' hz' ζ (by rw [mem_sphere_zero_iff_norm.mp hζ]; dsimp [ρ]; linarith)
      refine ((hr1.mul ((hW_dfst ζ).inv fun z' hz' => hW_nz z' hz' ζ hζ)).congr fun _ _ => (div_eq_mul_inv _ _).symm).mul ?_
      refine (differentiableOn_const (ζ ^ (k - 1 - (j : ℕ)))).add (DifferentiableOn.fun_sum fun i _ => ?_)
      by_cases hji : (j : ℕ) < (i : ℕ)
      · simp only [if_pos hji]; exact (hfa_on i).mul_const _
      · simp only [if_neg hji]; exact differentiableOn_const 0
  -- Pointwise identity `fg z = W (init z) (z_m) * fq z + ∑ j, fr j (init z) * z_m^j` on `ball 0 δ`!
  have hpt : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) δ,
      fg z = W (Fin.init z) (z (Fin.last m)) * fq z +
        ∑ j : Fin k, fr j (Fin.init z) * (z (Fin.last m)) ^ (j : ℕ) := by
    intro z hz
    have hz' : Fin.init z ∈ ball (0 : Fin m → ℂ) δ := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hδ] at hz ⊢; intro j; exact hz j.castSucc
    have hw : z (Fin.last m) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff, pi_norm_lt_iff hδ] at hz
      exact (hz (Fin.last m)).trans_le hδ_le_ρ
    let z' := Fin.init z
    let w := z (Fin.last m)
    have h1d : DifferentiableOn ℂ (fun ζ : ℂ => fg (Fin.snoc z' ζ)) (ball 0 R₀) :=
      hfgd.comp (differentiable_pi.mpr fun i => Fin.lastCases (by simp)
        (fun j => by simp [differentiable_const]) i).differentiableOn
        fun ζ hζ => hsnoc_in z' hz' ζ (mem_ball_zero_iff.mp hζ)
    have hcauchy : (∮ ζ in C(0, ρ), (ζ - w)⁻¹ • fg (Fin.snoc z' ζ)) =
        (2 * ↑Real.pi * Complex.I : ℂ) * fg (Fin.snoc z' w) := by
      simpa [smul_eq_mul] using Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty hw (h1d.continuousOn.mono (closedBall_subset_ball (by dsimp [ρ]; linarith)))
        (fun ζ hζ => h1d.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by dsimp [ρ]; linarith) hζ.1)))
    have hzeq : Fin.snoc z' w = z := Fin.snoc_init_self z
    rw [hzeq] at hcauchy
    have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hfg_eq : fg z = (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(0, ρ), (ζ - w)⁻¹ * fg (Fin.snoc z' ζ) :=
      (eq_inv_mul_iff_mul_eq₀ hpi).mpr (by simpa [smul_eq_mul] using hcauchy.symm)
    have hq_cont : ContinuousOn (fun ζ : ℂ => fg (Fin.snoc z' ζ) / W z' ζ) (sphere 0 ρ) :=
      (h1d.continuousOn.mono fun ζ hζ => by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; dsimp [ρ]; linarith).div
        ((continuousOn_id.pow k).add (continuousOn_finsetSum _ fun j _ =>
          continuousOn_const.mul (continuousOn_id.pow _)))
        (hW_nz z' hz')
    have hint_q : CircleIntegrable (fun ζ : ℂ => W z' w * ((ζ - w)⁻¹ * (fg (Fin.snoc z' ζ) / W z' ζ)))
        0 ρ := ContinuousOn.circleIntegrable hρ.le
      (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ h0 =>
        (mem_ball_zero_iff.mp hw).ne (by have he : ζ = w := sub_eq_zero.mp h0; change ‖w‖ = ρ; rw [← he, mem_sphere_zero_iff_norm.mp hζ])).mul
        hq_cont))
    have hint_r : ∀ j : Fin k, CircleIntegrable
        (fun ζ : ℂ => (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ)) 0 ρ := fun j =>
      ContinuousOn.circleIntegrable hρ.le ((hq_cont.mul ((continuousOn_id.pow _).add
        (continuousOn_finsetSum _ fun i _ => by
          by_cases hji : (j : ℕ) < (i : ℕ)
          · simp only [if_pos hji]; exact continuousOn_const.mul (continuousOn_id.pow _)
          · simp only [if_neg hji]; exact continuousOn_const))).mul continuousOn_const)
    -- Combine integrals on RHS!
    have hrhs : W z' w * fq z + ∑ j : Fin k, fr j z' * w ^ (j : ℕ) =
        (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
          ((∮ ζ in C(0, ρ), W z' w * ((ζ - w)⁻¹ * (fg (Fin.snoc z' ζ) / W z' ζ))) +
           (∮ ζ in C(0, ρ), ∑ j : Fin k, (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ))) := by
      have hrc : ∀ j : Fin k, ContinuousOn
          (fun ζ : ℂ => (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ)) (sphere 0 ρ) := fun j =>
        (hq_cont.mul ((continuousOn_id.pow _).add (continuousOn_finsetSum _ fun i _ => by
          by_cases hji : (j : ℕ) < (i : ℕ)
          · simp only [if_pos hji]; exact continuousOn_const.mul (continuousOn_id.pow _)
          · simp only [if_neg hji]; exact continuousOn_const))).mul continuousOn_const
      have hsum_int : ∀ s : Finset (Fin k),
          (∮ ζ in C(0, ρ), ∑ j ∈ s, (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ)) =
            ∑ j ∈ s, (∮ ζ in C(0, ρ), (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ) * w ^ (j : ℕ) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [circleIntegral]
        | insert a s has ih =>
          have h2 : CircleIntegrable
              (fun ζ => ∑ j ∈ s, (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ)) 0 ρ :=
            (continuousOn_finsetSum s fun j _ => hrc j).circleIntegrable hρ.le
          have h12 : (fun ζ => ∑ j ∈ insert a s, (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ)) =
              fun ζ => (fg (Fin.snoc z' ζ) / W z' ζ) * P a z' ζ * w ^ (a : ℕ) +
                ∑ j ∈ s, (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ) := by
            ext ζ; exact Finset.sum_insert has
          have hmc : (∮ ζ in C(0, ρ), (fg (Fin.snoc z' ζ) / W z' ζ) * P a z' ζ * w ^ (a : ℕ)) =
              (∮ ζ in C(0, ρ), (fg (Fin.snoc z' ζ) / W z' ζ) * P a z' ζ) * w ^ (a : ℕ) := by
            have : (fun ζ => (fg (Fin.snoc z' ζ) / W z' ζ) * P a z' ζ * w ^ (a : ℕ)) =
                fun ζ => w ^ (a : ℕ) * ((fg (Fin.snoc z' ζ) / W z' ζ) * P a z' ζ) := by
              ext ζ; ring
            rw [this, circleIntegral.integral_const_mul, mul_comm]
          rw [h12, circleIntegral.integral_add (hint_r a) h2, hmc, ih, Finset.sum_insert has]
      dsimp [fq, fr]
      rw [circleIntegral.integral_const_mul, hsum_int Finset.univ, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    have hint_rsum : CircleIntegrable
        (fun ζ => ∑ j : Fin k, (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ)) 0 ρ :=
      (continuousOn_finsetSum Finset.univ fun j _ =>
        (hq_cont.mul ((continuousOn_id.pow _).add (continuousOn_finsetSum _ fun i _ => by
          by_cases hji : (j : ℕ) < (i : ℕ)
          · simp only [if_pos hji]; exact continuousOn_const.mul (continuousOn_id.pow _)
          · simp only [if_neg hji]; exact continuousOn_const))).mul continuousOn_const).circleIntegrable hρ.le
    rw [hfg_eq, hrhs, ← circleIntegral.integral_add hint_q hint_rsum]
    congr 1
    refine circleIntegral.integral_congr hρ.le fun ζ hζ => ?_
    have hsub_ne : ζ - w ≠ 0 := fun h0 =>
      (mem_ball_zero_iff.mp hw).ne (by have he : ζ = w := sub_eq_zero.mp h0; change ‖w‖ = ρ; rw [← he, mem_sphere_zero_iff_norm.mp hζ])
    have hWnz := hW_nz z' hz' ζ hζ
    have hsumP : (∑ j : Fin k, (fg (Fin.snoc z' ζ) / W z' ζ) * P j z' ζ * w ^ (j : ℕ)) =
        (fg (Fin.snoc z' ζ) / W z' ζ) * ∑ j : Fin k, P j z' ζ * w ^ (j : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsumP]
    have hdd := hdiv_diff z' ζ w
    have hdd' : (∑ j : Fin k, P j z' ζ * w ^ (j : ℕ)) = (ζ - w)⁻¹ * (W z' ζ - W z' w) := by
      rw [hdd, inv_mul_cancel_left₀ hsub_ne]
    rw [hdd']
    field_simp; ring
  refine ⟨mkGerm fq isOpen_ball (mem_ball_self hδ) hfq_diff,
    fun j => mkGerm (fr j) isOpen_ball (mem_ball_self hδ) (hfr_diff j), ?_⟩
  -- Compare germs on `ball 0 δ`!
  have hcoe_sum : ∀ (c : Fin k → HolomorphicGerm m) (fc : Fin k → (Fin m → ℂ) → ℂ),
      (∀ j, (↑(fc j) : Filter.Germ (nhds (0 : Fin m → ℂ)) ℂ) = (c j).1) →
      (∑ j : Fin k, initEmbed m (c j) * (coordGerm (Fin.last m)) ^ (j : ℕ)).1 =
        (↑(fun z : Fin (m + 1) → ℂ => ∑ j : Fin k, fc j (Fin.init z) * (z (Fin.last m)) ^ (j : ℕ)) :
          Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ) := by
    intro c fc hfc
    have hterm : ∀ j : Fin k, (initEmbed m (c j) * (coordGerm (Fin.last m)) ^ (j : ℕ)).1 =
        (↑(fun z : Fin (m + 1) → ℂ => fc j (Fin.init z) * (z (Fin.last m)) ^ (j : ℕ)) :
          Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ) := by
      intro j
      rw [Subring.coe_mul]; unfold initEmbed
      have hc := compAlgHom_coe Fin.init isOpen_univ (Set.mem_univ _)
        (differentiable_pi.mpr fun i : Fin m => differentiable_apply i.castSucc).differentiableOn
        rfl (c j) (fc j) (hfc j)
      rw [hc]; rfl
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hterm]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => rfl
    | insert i s his ih =>
      rw [Finset.sum_insert his, ih]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
        simp [Finset.sum_insert his])
  apply Subtype.ext
  rw [← hfgeq, Subring.coe_add, Subring.coe_mul, Subring.coe_add,
    hcoe_sum a fa hfaeq, hcoe_sum _ fr (fun _ => rfl)]
  change (↑fg : Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ) =
    (((↑(fun z : Fin (m + 1) → ℂ => z (Fin.last m)) : Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ) ^ k + _) *
      (↑fq : Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ)) + _
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz using hpt z hz

/-- Every nonzero `φ ∈ HolomorphicGerm (m + 1)` becomes regular in the last variable after a
`ℂ`-linear automorphism `T : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ)`. -/
lemma exists_linearEquiv_regular_last {m : ℕ} {φ : HolomorphicGerm (m + 1)} (hφ : φ ≠ 0) :
    ∃ (T : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ))
      (f : (Fin (m + 1) → ℂ) → ℂ) (R : ℝ),
      0 < R ∧ DifferentiableOn ℂ f (ball 0 R) ∧
      (↑f : Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ) = (compLinearEquiv T φ).1 ∧
      ¬ ((fun w : ℂ => f (Fin.snoc 0 w)) =ᶠ[nhds (0 : ℂ)] 0) := by
  rcases exists_ball_rep φ with ⟨g, R₀, hR₀, hgd, hgeq⟩
  have hex : ∃ v ∈ ball (0 : Fin (m + 1) → ℂ) (R₀ / 2), g v ≠ 0 := by
    by_contra hall; push Not at hall
    apply hφ; apply Subtype.ext; change φ.1 = 0; rw [← hgeq]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < R₀ / 2))] with z hz
      using hall z hz
  rcases hex with ⟨v, hv, hgv⟩
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨ContinuousLinearEquiv.refl ℂ _, g, R₀, hR₀, hgd, (compAlgHom_coe _ isOpen_univ (Set.mem_univ _) (ContinuousLinearEquiv.refl ℂ _).differentiable.differentiableOn (map_zero _) φ g hgeq).symm, fun hev => hgv ?_⟩
    have h0 := hev.self_of_nhds
    have hsn : (Fin.snoc (0 : Fin m → ℂ) (0 : ℂ) : Fin (m + 1) → ℂ) = 0 := by
      ext i; exact Fin.lastCases (by simp) (fun j => by simp) i
    change g (Fin.snoc 0 0) = 0 at h0; rwa [hsn] at h0
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 := Function.ne_iff.mp hv0
    -- Build `T` mapping `Pi.single (Fin.last m) 1` to `v`!
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ (Fin.last m)
    let v' : Fin (m + 1) → ℂ := v ∘ σ
    have hv'last : v' (Fin.last m) ≠ 0 := by simp [v', σ, hi₀]
    let L₁ : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
      { toFun := fun z i =>
          if i = Fin.last m then v' (Fin.last m) * z (Fin.last m)
          else z i + v' i * z (Fin.last m)
        invFun := fun y i =>
          if i = Fin.last m then (v' (Fin.last m))⁻¹ * y (Fin.last m)
          else y i - v' i * ((v' (Fin.last m))⁻¹ * y (Fin.last m))
        map_add' := fun a b => by ext i; by_cases h : i = Fin.last m <;> simp [h] <;> ring
        map_smul' := fun c a => by ext i; by_cases h : i = Fin.last m <;> simp [h] <;> ring
        left_inv := fun z => by
          ext i; by_cases h : i = Fin.last m
          · simp [h, inv_mul_cancel_left₀ hv'last]
          · simp [h, inv_mul_cancel_left₀ hv'last]
        right_inv := fun y => by
          ext i; by_cases h : i = Fin.last m
          · simp [h, mul_inv_cancel_left₀ hv'last]
          · simp [h] }
    let L₂ : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
      LinearEquiv.funCongrLeft ℂ ℂ σ
    let T : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) :=
      (L₁.trans L₂).toContinuousLinearEquiv
    have hTe : ∀ w : ℂ, T (Fin.snoc 0 w) = w • v := by
      intro w; ext i
      change L₁ (Fin.snoc 0 w) (σ i) = w * v i
      by_cases h : σ i = Fin.last m
      · simp only [L₁, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, if_pos h, Fin.snoc_last]
        have : v' (Fin.last m) = v i := by rw [← h]; simp [v', σ]
        rw [this, mul_comm]
      · rcases Fin.exists_castSucc_eq.mpr h with ⟨j, hj⟩
        rw [← hj]
        simp only [L₁, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          if_neg (Fin.castSucc_ne_last j), Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply, zero_add]
        have : v' j.castSucc = v i := by rw [hj]; simp [v', σ]
        rw [this, mul_comm]
    have hopen : IsOpen (T ⁻¹' ball (0 : Fin (m + 1) → ℂ) R₀) :=
      isOpen_ball.preimage T.continuous
    rcases Metric.isOpen_iff.mp hopen 0 (by simp [hR₀]) with ⟨R, hR, hRsub⟩
    refine ⟨T, g ∘ T, R, hR,
      hgd.comp T.differentiable.differentiableOn hRsub,
      (compAlgHom_coe (⇑T) isOpen_univ (Set.mem_univ _) T.differentiable.differentiableOn (map_zero T) φ g hgeq).symm,
      fun hev => ?_⟩
    have h1d : DifferentiableOn ℂ (fun w : ℂ => g (w • v)) (ball 0 2) :=
      hgd.comp (differentiable_id.smul_const v).differentiableOn fun w hw => by
        rw [mem_ball_zero_iff] at hw hv ⊢; rw [norm_smul]
        nlinarith [norm_nonneg w, norm_nonneg v]
    have hev' : (fun w : ℂ => g (w • v)) =ᶠ[nhds (0 : ℂ)] 0 :=
      hev.mono fun w hw => by simpa [Function.comp_def, hTe] using hw
    have h0 := (h1d.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 2).isPreconnected (mem_ball_self two_pos) hev'
      (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by norm_num)
    exact hgv (by simpa using h0)

/-- **Rückert-Weierstrass Theorem**: `HolomorphicGerm n` is a Noetherian ring for every `n : ℕ`. -/
instance instIsNoetherianRingHolomorphicGerm : ∀ n : ℕ, IsNoetherianRing (HolomorphicGerm n)
  | 0 => by
    -- `HolomorphicGerm 0 ≃+* ℂ` (a field!)
    have hbij : Function.Bijective (evalZeroAlgHom 0) := by
      refine ⟨fun a b hab => ?_, fun c => ⟨algebraMap ℂ _ c, by simp⟩⟩
      rcases exists_ball_rep a with ⟨f, rf, hrf, _, hfeq⟩
      rcases exists_ball_rep b with ⟨g, rg, hrg, _, hgeq⟩
      have h0 : f 0 = g 0 := by rw [← evalZero_mk hfeq, ← evalZero_mk hgeq, hab]
      apply Subtype.ext; rw [← hfeq, ← hgeq]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
        rw [Subsingleton.elim z 0, h0])
    exact isNoetherianRing_of_ringEquiv ℂ (RingEquiv.ofBijective (evalZeroAlgHom 0).toRingHom hbij).symm
  | m + 1 => by
    have : IsNoetherianRing (HolomorphicGerm m) := instIsNoetherianRingHolomorphicGerm m
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_cases hI : I = ⊥
    · rw [hI]; exact Submodule.fg_bot
    · obtain ⟨φ, hφI, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨T, f, R, hR, hfd, hfeq, hne⟩ := exists_linearEquiv_regular_last hφ0
      let e := compLinearEquiv T
      let I' : Ideal (HolomorphicGerm (m + 1)) := I.map e.toRingHom
      suffices hI'fg : I'.FG by
        have hback : I = I'.map e.symm.toRingHom := by
          rw [Ideal.map_map]
          have hid : e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom = RingHom.id _ := RingHom.ext fun x => e.symm_apply_apply x
          rw [hid, Ideal.map_id]
        rw [hback]; exact hI'fg.map e.symm.toRingHom
      obtain ⟨k, δ, ρ, a, u, hδ, hρ, _, _, ha, hud, huspec⟩ := weierstrass_prep hR hfd hne
      let ag : Fin k → HolomorphicGerm m := fun j =>
        mkGerm (a j) isOpen_ball (mem_ball_self hδ) (ha j).1
      have hag_max : ∀ j : Fin k, ag j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm m) := fun j =>
        (mem_maximalIdeal_holomorphicGerm (ag j)).mpr (ha j).2
      let Wg : HolomorphicGerm (m + 1) :=
        (coordGerm (Fin.last m)) ^ k +
          ∑ j : Fin k, initEmbed m (ag j) * (coordGerm (Fin.last m)) ^ (j : ℕ)
      have hUopen : IsOpen {z : Fin (m + 1) → ℂ |
          Fin.init z ∈ ball (0 : Fin m → ℂ) δ ∧ z (Fin.last m) ∈ ball (0 : ℂ) ρ} :=
        IsOpen.inter
          ((isOpen_ball (x := (0 : Fin m → ℂ)) (ε := δ)).preimage
            (show Continuous (fun z : Fin (m + 1) → ℂ => Fin.init z) from
              continuous_pi fun j : Fin m => continuous_apply j.castSucc))
          ((isOpen_ball (x := (0 : ℂ)) (ε := ρ)).preimage
            (show Continuous (fun z : Fin (m + 1) → ℂ => z (Fin.last m)) from
              continuous_apply (Fin.last m)))
      have hU0 : (0 : Fin (m + 1) → ℂ) ∈ {z : Fin (m + 1) → ℂ |
          Fin.init z ∈ ball (0 : Fin m → ℂ) δ ∧ z (Fin.last m) ∈ ball (0 : ℂ) ρ} :=
        ⟨by have hi : Fin.init (0 : Fin (m + 1) → ℂ) = (0 : Fin m → ℂ) := by ext; simp [Fin.init]
            change Fin.init (0 : Fin (m + 1) → ℂ) ∈ ball (0 : Fin m → ℂ) δ; rw [hi]; exact mem_ball_self hδ,
          mem_ball_self hρ⟩
      let ug : HolomorphicGerm (m + 1) := mkGerm u hUopen hU0 hud
      have hug_unit : IsUnit ug :=
        (isUnit_iff_evalZero_ne_zero ug).mpr (huspec 0 hU0.1 hU0.2).1
      have heφ : e φ = Wg * ug := by
        apply Subtype.ext
        rw [← hfeq, Subring.coe_mul]
        have hWg_coe : Wg.1 = (↑(fun z : Fin (m + 1) → ℂ =>
            (z (Fin.last m)) ^ k + ∑ j : Fin k, a j (Fin.init z) * (z (Fin.last m)) ^ (j : ℕ)) :
            Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ) := by
          dsimp [Wg]; rw [AddSubmonoidClass.coe_finsetSum]
          have hsumc : ∀ s : Finset (Fin k),
              (∑ i ∈ s, (initEmbed m (ag i) * coordGerm (Fin.last m) ^ (i : ℕ)).1) =
              (↑(fun z : Fin (m + 1) → ℂ => ∑ i ∈ s, a i (Fin.init z) * z (Fin.last m) ^ (i : ℕ)) :
                Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ) := by
            intro s; induction s using Finset.induction_on with
            | empty => rfl
            | insert i s his ih =>
              rw [Finset.sum_insert his, ih]
              have hi : (initEmbed m (ag i) * coordGerm (Fin.last m) ^ (i : ℕ)).1 =
                  (↑(fun z : Fin (m + 1) → ℂ => a i (Fin.init z) * z (Fin.last m) ^ (i : ℕ)) :
                    Filter.Germ (nhds (0 : Fin (m + 1) → ℂ)) ℂ) := rfl
              rw [hi]
              exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
                exact (Finset.sum_insert (f := fun x : Fin k => a x (Fin.init z) * z (Fin.last m) ^ (x : ℕ)) his).symm)
          rw [hsumc Finset.univ]; rfl
        rw [hWg_coe]
        refine Filter.Germ.coe_eq.mpr ?_
        filter_upwards [hUopen.mem_nhds hU0] with z hz using (huspec z hz.1 hz.2).2
      have hWg_mem : Wg ∈ I' := by
        rcases hug_unit.exists_right_inv with ⟨v, hv⟩
        have h1 : e φ * v ∈ I' := Ideal.mul_mem_right v I' (Ideal.mem_map_of_mem e.toRingHom hφI)
        rwa [heφ, mul_assoc, hv, mul_one] at h1
      -- Quotient `Q = HolomorphicGerm (m+1) ⧸ span {Wg}` is finite over Noetherian `HolomorphicGerm m`!
      let : Algebra (HolomorphicGerm m) (HolomorphicGerm (m + 1)) :=
        (initEmbed m).toRingHom.toAlgebra
      let J : Ideal (HolomorphicGerm (m + 1)) := Ideal.span ({Wg} : Set _)
      let Q := HolomorphicGerm (m + 1) ⧸ J
      let mkQ : HolomorphicGerm (m + 1) →ₗ[HolomorphicGerm m] Q :=
        { toFun := Ideal.Quotient.mk J
          map_add' := map_add _
          map_smul' := fun r x => rfl }
      classical
      have hQfg : Module.Finite (HolomorphicGerm m) Q := by
        apply Module.Finite.of_fg_top
        refine ⟨Finset.univ.image fun j : Fin k =>
          mkQ ((coordGerm (Fin.last m)) ^ (j : ℕ)), ?_⟩
        rw [eq_top_iff]; intro q _
        rcases Ideal.Quotient.mk_surjective q with ⟨g, rfl⟩
        obtain ⟨qg, rg, hdiv⟩ := weierstrass_div_germ ag hag_max g
        change mkQ g ∈ _
        have hmk : mkQ g = ∑ j : Fin k, rg j • mkQ ((coordGerm (Fin.last m)) ^ (j : ℕ)) := by
          rw [hdiv, map_add]
          have h0 : mkQ (Wg * qg) = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mul_mem_right qg J (Ideal.subset_span rfl))
          change mkQ (Wg * qg) + mkQ _ = _
          rw [h0, zero_add, map_sum]
          rfl
        rw [hmk]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have : IsNoetherian (HolomorphicGerm m) Q := isNoetherian_of_isNoetherianRing_of_finite (HolomorphicGerm m) Q
      let I'Q : Submodule (HolomorphicGerm m) Q :=
        Submodule.map mkQ (I'.restrictScalars (HolomorphicGerm m))
      obtain ⟨S, hS⟩ := isNoetherian_def.mp inferInstance I'Q
      have hSlift : ∀ s : S, ∃ x ∈ I', mkQ x = s.1 := fun s => by
        have : s.1 ∈ I'Q := hS ▸ Submodule.subset_span s.2
        rcases this with ⟨x, hx, hxs⟩; exact ⟨x, hx, hxs⟩
      choose xl hxlI hxlmk using hSlift
      classical
      refine ⟨insert Wg (Finset.univ.image xl), le_antisymm ?_ ?_⟩
      · rw [Ideal.span_le]; intro y hy
        simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_insert_iff, Set.mem_range] at hy
        rcases hy with rfl | ⟨s, rfl⟩
        · exact hWg_mem
        · exact hxlI s
      · intro y hy
        have hmy : mkQ y ∈ Submodule.span (HolomorphicGerm m) (S : Set Q) := by
          rw [hS]; exact ⟨y, hy, rfl⟩
        rw [Finsupp.mem_span_iff_linearCombination] at hmy
        rcases hmy with ⟨c, hc⟩
        let y₀ : HolomorphicGerm (m + 1) := ∑ s ∈ c.support, initEmbed m (c s) * xl s
        have hdiff : y - y₀ ∈ J := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          symm; change mkQ y₀ = mkQ y
          rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum]
          change mkQ (∑ s ∈ c.support, c s • xl s) = _
          rw [map_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [map_smul, hxlmk s]
        rw [Ideal.mem_span_singleton] at hdiff
        rcases hdiff with ⟨u₀, hu₀⟩
        have hyeq : y = u₀ * Wg + y₀ := by linear_combination hu₀
        rw [hyeq]
        refine add_mem (Ideal.mul_mem_left _ u₀ (Ideal.subset_span (Finset.mem_insert_self Wg _))) ?_
        exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _
          (Ideal.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem xl (Finset.mem_univ s))))

end MO304954Part2

/-
  Part 3 of mo-304954:
  1. `isCMLocal_holomorphicGerm`: `HolomorphicGerm n` is Cohen-Macaulay of Krull dimension `n`.
  2. `finite_preparation`: Rückert-Weierstrass finite preparation over `HolomorphicGerm q`.
  3. `generic_fiber_card_ge`: separable generic fiber lower bound `∑_{P ∈ S} [Frac(𝒪/P):Frac(𝒪_q)]`.
  4. `infinite_zero_fiber_of_length_top`: non-isolated analytic zero germ has infinite fiber at `0`.
  5. Final assembly of `OMA.solution` proving Dmitri Zaitsev's holomorphic-germ Bézout theorem.
-/

namespace MO304954Part3

open Metric Filter Topology Complex Polynomial
open OMA.S_mo_304954 MO304954Part1 MO304954Part2

lemma fd_of_length_lt_top (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (h : Module.length K V < ⊤) : FiniteDimensional K V :=
  Module.finite_of_rank_eq_nat (n := (Module.length K V).toNat)
    (Cardinal.toENat_eq_natCast.mp (by rw [← Module.length_eq_rank, ENat.natCast_toNat h.ne]))

lemma length_lt_top_of_fd (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Module.length K V < ⊤ := by
  rw [Module.length_eq_rank, ← Module.finrank_eq_rank K V,
    Cardinal.toENat_eq_natCast.mpr (rfl : ((Module.finrank K V : ℕ) : Cardinal) = _)]
  exact ENat.natCast_lt_top _

lemma finite_of_inj_alg {O X Y : Type*} [CommRing O] [IsNoetherianRing O]
    [CommRing X] [CommRing Y] (fX : O →+* X) (fY : O →+* Y) (g : X →+* Y)
    (hcomp : g.comp fX = fY) (hinj : Function.Injective g)
    (hfin : letI := fY.toAlgebra; Module.Finite O Y) :
    letI := fX.toAlgebra; Module.Finite O X := by
  let _ : Algebra O X := fX.toAlgebra
  let _ : Algebra O Y := fY.toAlgebra
  have : Module.Finite O Y := hfin
  let gl : X →ₗ[O] Y :=
    { toFun := g, map_add' := map_add g,
      map_smul' := fun c x => by
        change g (fX c * x) = fY c * g x
        rw [map_mul, show g (fX c) = fY c from RingHom.congr_fun hcomp c] }
  exact Module.Finite.of_injective gl hinj

lemma finite_of_ann_quot {O A B : Type*} [CommRing O] [CommRing A] [CommRing B]
    (fA : O →+* A) (fB : O →+* B) (ι : A →+* B) (hcomp : ι.comp fA = fB)
    (J : Ideal B) (J' : Ideal A)
    (hfin_q : letI := ((Ideal.Quotient.mk J').comp fA).toAlgebra; Module.Finite O (A ⧸ J'))
    (hfin_M : letI := ((Ideal.Quotient.mk J).comp ι).toAlgebra; Module.Finite A (B ⧸ J))
    (hann : J' ≤ (letI := ((Ideal.Quotient.mk J).comp ι).toAlgebra
                  Module.annihilator A (B ⧸ J))) :
    letI := ((Ideal.Quotient.mk J).comp fB).toAlgebra; Module.Finite O (B ⧸ J) := by
  let _ : Algebra O (A ⧸ J') := ((Ideal.Quotient.mk J').comp fA).toAlgebra
  let _ : Algebra A (B ⧸ J) := ((Ideal.Quotient.mk J).comp ι).toAlgebra
  let _ : Algebra O (B ⧸ J) := ((Ideal.Quotient.mk J).comp fB).toAlgebra
  have : Module.Finite O (A ⧸ J') := hfin_q
  have : Module.Finite A (B ⧸ J) := hfin_M
  let g : (A ⧸ J') →+* (B ⧸ J) := Ideal.Quotient.lift J' ((Ideal.Quotient.mk J).comp ι)
    fun a ha => by
      have h1 := Module.mem_annihilator.mp (hann ha) (1 : B ⧸ J)
      change Ideal.Quotient.mk J (ι a) * 1 = 0 at h1
      exact (mul_one _).symm.trans h1
  let _ : Algebra (A ⧸ J') (B ⧸ J) := g.toAlgebra
  have : IsScalarTower A (A ⧸ J') (B ⧸ J) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower O (A ⧸ J') (B ⧸ J) := IsScalarTower.of_algebraMap_eq fun c => by
    change Ideal.Quotient.mk J (fB c) = Ideal.Quotient.mk J (ι (fA c))
    rw [show ι (fA c) = fB c from RingHom.congr_fun hcomp c]
  have : Module.Finite (A ⧸ J') (B ⧸ J) := Module.Finite.of_restrictScalars_finite A (A ⧸ J') (B ⧸ J)
  exact Module.Finite.trans (A ⧸ J') (B ⧸ J)

lemma finite_of_surj_alg {O X Y : Type*} [CommRing O]
    [CommRing X] [CommRing Y] (fX : O →+* X) (fY : O →+* Y) (g : X →+* Y)
    (hcomp : g.comp fX = fY) (hsurj : Function.Surjective g)
    (hfin : letI := fX.toAlgebra; Module.Finite O X) :
    letI := fY.toAlgebra; Module.Finite O Y := by
  let _ : Algebra O X := fX.toAlgebra
  let _ : Algebra O Y := fY.toAlgebra
  have : Module.Finite O X := hfin
  let gl : X →ₗ[O] Y :=
    { toFun := g, map_add' := map_add g,
      map_smul' := fun c x => by
        change g (fX c * x) = fY c * g x
        rw [map_mul, show g (fX c) = fY c from RingHom.congr_fun hcomp c] }
  exact Module.Finite.of_surjective gl hsurj

lemma finite_of_injective_over_noetherian {O X Y : Type*} [CommRing O] [IsNoetherianRing O]
    [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y] [Module.Finite O Y]
    (f : X →ₗ[O] Y) (hf : Function.Injective f) : Module.Finite O X := by
  have : IsNoetherian O Y := isNoetherian_of_isNoetherianRing_of_finite O Y
  have : IsNoetherian O X := isNoetherian_of_linearEquiv (LinearEquiv.ofInjective f hf).symm
  exact Module.Finite.of_fg_top (isNoetherian_def.mp inferInstance ⊤)

lemma finite_trans_alg {R S M : Type*} [CommRing R] [CommRing S] [CommRing M]
    (fRS : R →+* S) (fSM : S →+* M) (fRM : R →+* M) (hcomp : fSM.comp fRS = fRM)
    (h1 : letI := fRS.toAlgebra; Module.Finite R S)
    (h2 : letI := fSM.toAlgebra; Module.Finite S M) :
    letI := fRM.toAlgebra; Module.Finite R M := by
  let _ : Algebra R S := fRS.toAlgebra
  let _ : Algebra S M := fSM.toAlgebra
  let _ : Algebra R M := fRM.toAlgebra
  have : IsScalarTower R S M := IsScalarTower.of_algebraMap_eq fun r =>
    (RingHom.congr_fun hcomp r).symm
  exact @Module.Finite.trans R S M _ _ _ _ _ _ _ h1 h2

lemma cayley_hamilton_ann {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (J : Ideal B) (W : Ideal A) {k : ℕ} (e : Fin k → B)
    (hspan : ∀ g : B, ∃ r : Fin k → A, g - ∑ j : Fin k, f (r j) * e j ∈ J)
    (p : A) (hp : f p ∈ J ⊔ W.map f) :
    p ^ k ∈ (letI := ((Ideal.Quotient.mk J).comp f).toAlgebra; Module.annihilator A (B ⧸ J)) ⊔ W := by
  classical
  let _ : Algebra A (B ⧸ J) := ((Ideal.Quotient.mk J).comp f).toAlgebra
  let M := B ⧸ J
  let ev : Fin k → M := fun j => Ideal.Quotient.mk J (e j)
  have hsp : ∀ x : M, ∃ r : Fin k → A, x = ∑ j : Fin k, r j • ev j := fun x => by
    rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
    rcases hspan g with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have h1 : Ideal.Quotient.mk J g = Ideal.Quotient.mk J (∑ j : Fin k, f (r j) * e j) :=
      Ideal.Quotient.eq.mpr hr
    rw [h1, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl
  have hpmul : ∀ x : M, p • x ∈ W • (⊤ : Submodule A M) := fun x => by
    rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
    rcases Submodule.mem_sup.mp hp with ⟨hj, hhj, hw, hhw, hjw⟩
    have hpg : p • (Ideal.Quotient.mk J g : M) = Ideal.Quotient.mk J (hw * g) := by
      change Ideal.Quotient.mk J (f p * g) = _
      rw [← hjw, add_mul, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right g J hhj), zero_add]
    rw [hpg]
    have hall : ∀ w' ∈ W.map f, ∀ g' : B, Ideal.Quotient.mk J (w' * g') ∈ W • (⊤ : Submodule A M) :=
      fun w' hw' => Submodule.span_induction
        (fun _ hx g' => by
          rcases hx with ⟨a, ha, rfl⟩
          exact Submodule.smul_mem_smul ha (Submodule.mem_top : (Ideal.Quotient.mk J g' : M) ∈ ⊤))
        (fun _ => by simp)
        (fun u₁ u₂ _ _ h1 h2 g' => by rw [add_mul, map_add]; exact add_mem (h1 g') (h2 g'))
        (fun c u _ hu g' => by rw [smul_eq_mul, show c * u * g' = u * (c * g') by ring]; exact hu (c * g')) hw'
    exact hall hw hhw g
  have hmat : ∀ t : Fin k, ∃ row : Fin k → A, (∀ s, row s ∈ W) ∧ p • ev t = ∑ s : Fin k, row s • ev s :=
    fun t => Submodule.smul_induction_on (hpmul (ev t))
      (fun w hw x _ => by
        rcases hsp x with ⟨r, rfl⟩
        exact ⟨fun s => w * r s, fun s => Ideal.mul_mem_right _ _ hw, by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ => (mul_smul w (r s) (ev s)).symm⟩)
      (fun _ _ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ =>
        ⟨fun s => r₁ s + r₂ s, fun s => add_mem (hr₁ s) (hr₂ s), by
          rw [h₁, h₂, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => (add_smul _ _ _).symm⟩)
  choose C hCmem hCeq using hmat
  let Mp : Matrix (Fin k) (Fin k) A := Matrix.scalar (Fin k) p - Matrix.of C
  have hdet : Mp.det ∈ Module.annihilator A M := Module.mem_annihilator.mpr fun x => by
    rcases hsp x with ⟨r, rfl⟩
    rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun t _ => ?_
    rw [smul_comm]
    have hrow0 : ∀ u : Fin k, ∑ v : Fin k, Mp u v • ev v = 0 := fun u => by
      have : ∑ v : Fin k, Mp u v • ev v = p • ev u - ∑ v : Fin k, C u v • ev v := by
        simp only [Mp, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          Matrix.of_apply, sub_smul, Finset.sum_sub_distrib]; congr 1; simp [ite_smul]
      rw [this, hCeq u, sub_self]
    have hadj : Mp.det • ev t = ∑ u : Fin k, Mp.adjugate t u • ∑ v : Fin k, Mp u v • ev v := by
      simp_rw [Finset.smul_sum, ← smul_assoc, smul_eq_mul]; rw [Finset.sum_comm]
      have : (∑ v : Fin k, ∑ u : Fin k, (Mp.adjugate t u * Mp u v) • ev v) =
          ∑ v : Fin k, ((Mp.adjugate * Mp) t v) • ev v :=
        Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_smul]; rfl
      rw [this, Matrix.adjugate_mul]; simp [Matrix.one_apply]
    rw [hadj]; simp [hrow0]
  have hpk : p ^ k - Mp.det ∈ W := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    let mkW := Ideal.Quotient.mk W
    rw [RingHom.map_det mkW Mp]
    have hMpW : mkW.mapMatrix Mp = Matrix.diagonal (fun _ : Fin k => mkW p) := by
      ext u v
      change mkW (Matrix.diagonal (fun _ : Fin k => p) u v - C u v) =
        Matrix.diagonal (fun _ : Fin k => mkW p) u v
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hCmem u v), sub_zero]
      by_cases huv : u = v <;> simp [huv]
    rw [hMpW, Matrix.det_diagonal]; simp; rfl
  rw [show p ^ k = Mp.det + (p ^ k - Mp.det) by ring]
  exact Submodule.add_mem_sup hdet hpk

lemma finite_cyclic_of_surj {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (J : Ideal B) :
    letI := ((Ideal.Quotient.mk J).comp f).toAlgebra; Module.Finite A (B ⧸ J) := by
  let _ : Algebra A (B ⧸ J) := ((Ideal.Quotient.mk J).comp f).toAlgebra
  refine Module.Finite.of_fg_top ⟨{1}, eq_top_iff.mpr fun x _ => ?_⟩
  rcases Ideal.Quotient.mk_surjective x with ⟨b, rfl⟩
  rcases hf b with ⟨a, rfl⟩
  have : Ideal.Quotient.mk J (f a) = a • (1 : B ⧸ J) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [this]; exact Submodule.smul_mem _ a (Submodule.subset_span (Finset.mem_singleton_self 1))

lemma isWeaklyRegular_of_linearEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) {rs : List R} (h : RingTheory.Sequence.IsWeaklyRegular M rs) :
    RingTheory.Sequence.IsWeaklyRegular N rs :=
  (LinearEquiv.isWeaklyRegular_congr e rs).mp h

lemma miracle_free_and_length {A B : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [CommRing B] (f : A →+* B) (I : Ideal B) (ws : List A)
    (hmax : Ideal.ofList ws = IsLocalRing.maximalIdeal A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (B ⧸ I) (ws.map f))
    (hfin : letI := ((Ideal.Quotient.mk I).comp f).toAlgebra; Module.Finite A (B ⧸ I))
    {K : Type*} [Field K] [Algebra K A] [Algebra K B]
    (hfK : ∀ c : K, f (algebraMap K A c) = algebraMap K B c)
    (hKsurj : Function.Surjective ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)).comp (algebraMap K A)))
    {Jφ : Ideal B} (hJφ : (IsLocalRing.maximalIdeal A).map f = Jφ) :
    letI := ((Ideal.Quotient.mk I).comp f).toAlgebra
    Module.Free A (B ⧸ I) ∧
    (Module.finrank A (B ⧸ I) : ℕ∞) = Module.length K (B ⧸ (I ⊔ Jφ)) := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Algebra A (B ⧸ I) := ((Ideal.Quotient.mk I).comp f).toAlgebra
  have : Module.Finite A (B ⧸ I) := hfin
  have : IsScalarTower A B (B ⧸ I) := IsScalarTower.of_algebraMap_eq' rfl
  have hwreg : RingTheory.Sequence.IsWeaklyRegular (B ⧸ I) ws :=
    (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff B (B ⧸ I) ws).mp hreg
  have hfree : Module.Free A (B ⧸ I) :=
    miracle_free ws.length ws (B ⧸ I) rfl hmax hwreg
  refine ⟨hfree, ?_⟩
  let mA := IsLocalRing.maximalIdeal A
  let N : Submodule A (B ⧸ I) := mA • ⊤
  let Q1 := (B ⧸ I) ⧸ N
  let Q2 := B ⧸ (I ⊔ Jφ)
  have hiff : ∀ y : B, Ideal.Quotient.mk I y ∈ N ↔ y ∈ I ⊔ Jφ := fun y => by
    constructor
    · intro hm
      refine Submodule.smul_induction_on
        (p := fun v => ∀ z : B, Ideal.Quotient.mk I z = v → z ∈ I ⊔ Jφ) hm
        (fun a ha x _ z hz => by
          rcases Ideal.Quotient.mk_surjective x with ⟨b, rfl⟩
          have hd : z - f a * b ∈ I := Ideal.Quotient.eq.mp hz
          have hp : f a * b ∈ Jφ := hJφ ▸ Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem f ha)
          rw [show z = (z - f a * b) + f a * b by ring]; exact Submodule.add_mem_sup hd hp)
        (fun v₁ v₂ h1 h2 z hz => by
          rcases Ideal.Quotient.mk_surjective v₁ with ⟨z₁, rfl⟩
          rcases Ideal.Quotient.mk_surjective v₂ with ⟨z₂, rfl⟩
          have hd : z - (z₁ + z₂) ∈ I := Ideal.Quotient.eq.mp hz
          rw [show z = (z - (z₁ + z₂)) + z₁ + z₂ by ring]
          exact add_mem (add_mem (Submodule.mem_sup_left hd) (h1 z₁ rfl)) (h2 z₂ rfl)) y rfl
    · intro hm; rcases Submodule.mem_sup.mp hm with ⟨u, huI, v, hvJ, rfl⟩
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr huI, zero_add]; rw [← hJφ] at hvJ
      have hall : ∀ w ∈ mA.map f, ∀ d : B, Ideal.Quotient.mk I (d * w) ∈ N := fun w hw =>
        Submodule.span_induction
          (fun _ hx d => by
            rcases hx with ⟨s, hs, rfl⟩
            rw [mul_comm]; exact Submodule.smul_mem_smul hs (Submodule.mem_top : Ideal.Quotient.mk I d ∈ ⊤))
          (fun _ => by simp)
          (fun s₁ s₂ _ _ h1 h2 d => by rw [mul_add, map_add]; exact add_mem (h1 d) (h2 d))
          (fun d' s _ hs d => by rw [smul_eq_mul, ← mul_assoc]; exact hs (d * d')) hw
      simpa using hall v hvJ 1
  let eK : K ≃+* (A ⧸ mA) :=
    RingEquiv.ofBijective ((Ideal.Quotient.mk mA).comp (algebraMap K A)) ⟨RingHom.injective _, hKsurj⟩
  let aK : A →+* K := eK.symm.toRingHom.comp (Ideal.Quotient.mk mA)
  let _ : Algebra A K := aK.toAlgebra
  have haK_surj : Function.Surjective (algebraMap A K) :=
    eK.symm.surjective.comp Ideal.Quotient.mk_surjective
  have haK_ker : RingHom.ker (algebraMap A K) = mA := by
    ext a; change eK.symm (Ideal.Quotient.mk mA a) = 0 ↔ a ∈ mA
    rw [← map_zero eK.symm, eK.symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have haK_sec : ∀ a : A, a - algebraMap K A (aK a) ∈ mA := fun a => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact (eK.apply_symm_apply (Ideal.Quotient.mk mA a)).symm
  let _ : Algebra A Q2 := ((Ideal.Quotient.mk (I ⊔ Jφ)).comp f).toAlgebra
  have : IsScalarTower A K Q2 := ⟨fun a c q => by
    rcases Ideal.Quotient.mk_surjective q with ⟨b, rfl⟩
    have hl : a • c • Ideal.Quotient.mk (I ⊔ Jφ) b =
        Ideal.Quotient.mk (I ⊔ Jφ) (f a * (algebraMap K B c * b)) := by
      change a • Ideal.Quotient.mk (I ⊔ Jφ) (c • b) = _; rw [Algebra.smul_def]; rfl
    have hr : (a • c) • Ideal.Quotient.mk (I ⊔ Jφ) b =
        Ideal.Quotient.mk (I ⊔ Jφ) (algebraMap K B (aK a * c) * b) := by
      change Ideal.Quotient.mk (I ⊔ Jφ) ((aK a * c) • b) = _; rw [Algebra.smul_def]
    rw [hl, hr]; symm
    rw [map_mul (algebraMap K B), ← hfK (aK a), ← sub_eq_zero, ← map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right ?_)
    rw [show f a * (algebraMap K B c * b) - f (algebraMap K A (aK a)) * algebraMap K B c * b =
      f (a - algebraMap K A (aK a)) * (algebraMap K B c * b) by rw [map_sub]; ring]
    exact hJφ ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (haK_sec a))⟩
  let πQ : (B ⧸ I) →ₗ[A] Q2 :=
    { toFun := Ideal.Quotient.factor le_sup_left
      map_add' := map_add _
      map_smul' := fun a x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨b, rfl⟩; rfl }
  have hπQ_surj : Function.Surjective πQ := fun q => by
    rcases Ideal.Quotient.mk_surjective q with ⟨b, rfl⟩; exact ⟨Ideal.Quotient.mk I b, rfl⟩
  have hπQ_ker : LinearMap.ker πQ = N := by
    ext x; rcases Ideal.Quotient.mk_surjective x with ⟨b, rfl⟩
    change Ideal.Quotient.mk (I ⊔ Jφ) b = 0 ↔ Ideal.Quotient.mk I b ∈ N
    rw [Ideal.Quotient.eq_zero_iff_mem, hiff b]
  exact finrank_free_eq_quot_length A (B ⧸ I) K haK_surj haK_ker Q2 πQ hπQ_surj hπQ_ker

noncomputable def finrank_over_domain {A R : Type*} [CommRing A] [IsDomain A] [CommRing R]
    (f : A →+* R) (P : Ideal R) (hPp : P.IsPrime) (hdisj : ∀ a : A, a ≠ 0 → f a ∉ P) : ℕ :=
  haveI : P.IsPrime := hPp
  letI : Algebra A R := f.toAlgebra
  letI : Algebra (FractionRing A) (FractionRing (R ⧸ P)) :=
    (residueFieldAlgOfDisjoint A R P hdisj).toAlgebra
  Module.finrank (FractionRing A) (FractionRing (R ⧸ P))

lemma finrank_over_domain_le_one_of_surj {A R : Type*} [CommRing A] [IsDomain A] [CommRing R]
    (f : A →+* R) (hf : Function.Surjective f) (P : Ideal R) (hPp : P.IsPrime)
    (hdisj : ∀ a : A, a ≠ 0 → f a ∉ P) :
    finrank_over_domain f P hPp hdisj ≤ 1 := by
  have : P.IsPrime := hPp
  let _ : Algebra A R := f.toAlgebra
  let K := FractionRing A
  let FP := FractionRing (R ⧸ P)
  let fKFP := residueFieldAlgOfDisjoint A R P hdisj
  let _ : Algebra K FP := fKFP.toAlgebra
  have hsurj : Function.Surjective fKFP := fun y => by
    obtain ⟨⟨u, s⟩, hys⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ P)) y
    rcases Ideal.Quotient.mk_surjective u with ⟨bu, rfl⟩
    rcases Ideal.Quotient.mk_surjective s.1 with ⟨bs, hbs⟩
    rcases hf bu with ⟨au, rfl⟩
    rcases hf bs with ⟨as, rfl⟩
    have has0 : as ≠ 0 := fun h0 => nonZeroDivisors.ne_zero s.2 (by rw [← hbs, h0, map_zero, map_zero])
    have hasK : algebraMap A K as ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective A K)
        (mem_nonZeroDivisors_of_ne_zero has0)
    refine ⟨algebraMap A K au * (algebraMap A K as)⁻¹, ?_⟩
    apply mul_right_cancel₀ (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ FP) s.2)
    rw [hys]
    have hl : ∀ c : A, fKFP (algebraMap A K c) = algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P (f c)) :=
      fun c => IsLocalization.lift_eq (S := K) (M := nonZeroDivisors A) _ c
    rw [← hbs, ← hl as, ← map_mul, mul_assoc, inv_mul_cancel₀ hasK, mul_one, hl au]
  let e : K ≃ₗ[K] FP :=
    { RingEquiv.ofBijective fKFP ⟨fKFP.injective, hsurj⟩ with
      map_smul' := fun c x => by change fKFP (c * x) = fKFP c * fKFP x; exact map_mul fKFP c x }
  change Module.finrank K FP ≤ 1
  rw [← e.finrank_eq, Module.finrank_self]

lemma quot_finite_of_gen {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (I : Ideal A) (J : Ideal B) (hIJ : I ≤ J.comap f) {k : ℕ} (e : Fin k → B)
    (hspan : ∀ g : B, ∃ r : Fin k → A, g - ∑ j : Fin k, f (r j) * e j ∈ J) :
    letI : Algebra (A ⧸ I) (B ⧸ J) :=
      (Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f)
        fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx)).toAlgebra
    Module.Finite (A ⧸ I) (B ⧸ J) := by
  classical
  let _ : Algebra (A ⧸ I) (B ⧸ J) :=
    (Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f)
      fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx)).toAlgebra
  refine Module.Finite.of_fg_top ⟨Finset.univ.image fun j : Fin k => Ideal.Quotient.mk J (e j),
    eq_top_iff.mpr fun x _ => ?_⟩
  rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
  rcases hspan g with ⟨r, hr⟩
  have hmk : Ideal.Quotient.mk J g =
      ∑ j : Fin k, (Ideal.Quotient.mk I (r j)) • Ideal.Quotient.mk J (e j) := by
    have hge : Ideal.Quotient.mk J g = Ideal.Quotient.mk J (∑ j : Fin k, f (r j) * e j) := Ideal.Quotient.eq.mpr hr
    rw [hge, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl
  rw [hmk]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

lemma isRegular_of_ringEquiv_local : ∀ (n : ℕ) {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) {rs : List R},
    rs.length = n → (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) →
    RingTheory.Sequence.IsRegular S (rs.map e) → RingTheory.Sequence.IsRegular R rs
  | 0, R, _, _, _, _, _, _, rs, hlen, _, _ => by
    cases rs with
    | cons _ _ => simp at hlen
    | nil => exact (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
        (by intro _ hm; simp at hm)).mpr (RingTheory.Sequence.IsWeaklyRegular.nil R R)
  | n + 1, R, S, _, _, _, _, e, rs, hlen, hmem, h => by
    cases rs with
    | nil => simp at hlen
    | cons r tail =>
    simp only [List.map_cons] at h
    have hw_all := (RingTheory.Sequence.isWeaklyRegular_cons_iff S (e r) (tail.map e)).mp h.toIsWeaklyRegular
    have hreg_r : IsSMulRegular R r := fun x y hxy => e.injective (hw_all.1 (by
      change e r * e x = e r * e y; rw [← map_mul, ← map_mul]; exact congrArg e hxy))
    have hrm : r ∈ IsLocalRing.maximalIdeal R := hmem r List.mem_cons_self
    refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).mpr ?_
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨hreg_r, ?_⟩
    let I : Ideal R := Ideal.span ({r} : Set R)
    let J : Ideal S := Ideal.span ({e r} : Set S)
    have : IsLocalRing (R ⧸ I) := isLocalRing_quot (ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (span_singleton_le_iff.mpr hrm))
    have her : e r ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        (IsLocalRing.mem_maximalIdeal _).mp hrm (by
          rcases hu.exists_right_inv with ⟨v, hv⟩
          exact IsUnit.of_mul_eq_one (e.symm v) (e.injective (by simp [hv])))
    have : IsLocalRing (S ⧸ J) := isLocalRing_quot (ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal S).ne_top (span_singleton_le_iff.mpr her))
    let eQ : (R ⧸ I) ≃+* (S ⧸ J) := Ideal.quotientEquiv I J e (by
      simp only [I, J, Ideal.map_span, Set.image_singleton]; rfl)
    have hwS : RingTheory.Sequence.IsWeaklyRegular (S ⧸ J)
        ((tail.map e).map (Ideal.Quotient.mk J)) :=
      (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (S ⧸ J) (S ⧸ J) (tail.map e)).mpr
        (isWeaklyRegular_of_linearEquiv (quotSMulTopEquivQuot (e r)) hw_all.2)
    have hmemS : ∀ u ∈ (tail.map e).map (Ideal.Quotient.mk J), u ∈ IsLocalRing.maximalIdeal (S ⧸ J) := by
      intro u hu; rcases List.mem_map.mp hu with ⟨_, hx, rfl⟩
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      have ham : a ∈ IsLocalRing.maximalIdeal R := hmem a (List.mem_cons_of_mem r ha)
      have heam : e a ∈ IsLocalRing.maximalIdeal S :=
        (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
          (IsLocalRing.mem_maximalIdeal _).mp ham (by
            rcases hu.exists_right_inv with ⟨v, hv⟩
            exact IsUnit.of_mul_eq_one (e.symm v) (e.injective (by simp [hv])))
      exact mem_maximalIdeal_quot (span_singleton_le_iff.mpr her) (e a) heam
    have hregS : RingTheory.Sequence.IsRegular (S ⧸ J) ((tail.map e).map (Ideal.Quotient.mk J)) :=
      (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmemS).mpr hwS
    have hmemR : ∀ u ∈ tail.map (Ideal.Quotient.mk I), u ∈ IsLocalRing.maximalIdeal (R ⧸ I) := by
      intro u hu; rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
      exact mem_maximalIdeal_quot (span_singleton_le_iff.mpr hrm) a
        (hmem a (List.mem_cons_of_mem r ha))
    have hlist : (tail.map (Ideal.Quotient.mk I)).map eQ = (tail.map e).map (Ideal.Quotient.mk J) := by
      simp only [List.map_map]; congr 1
    have hregR := isRegular_of_ringEquiv_local n eQ (by simp [Nat.succ.inj hlen]) hmemR
      (by rw [hlist]; exact hregS)
    have hwR : RingTheory.Sequence.IsWeaklyRegular (R ⧸ I) tail :=
      (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R ⧸ I) (R ⧸ I) tail).mp
        hregR.toIsWeaklyRegular
    exact isWeaklyRegular_of_linearEquiv (quotSMulTopEquivQuot r).symm hwR


/-! ### 1. `HolomorphicGerm n` is a Cohen-Macaulay local ring of dimension `n` -/

lemma coordGerm_mem_maximalIdeal {n : ℕ} (i : Fin n) :
    coordGerm i ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n) :=
  (mem_maximalIdeal_holomorphicGerm (coordGerm i)).mpr rfl

lemma coordGerm_ne_zero {n : ℕ} (i : Fin n) : (coordGerm i : HolomorphicGerm n) ≠ 0 := by
  intro h0
  have hev : (fun z : Fin n → ℂ => z i) =ᶠ[nhds (0 : Fin n → ℂ)] (0 : (Fin n → ℂ) → ℂ) :=
    Filter.Germ.coe_eq.mp (congrArg Subtype.val h0)
  rcases Metric.mem_nhds_iff.mp hev with ⟨ε, hε, hs⟩
  let z : Fin n → ℂ := Pi.single i ((ε / 2 : ℝ) : ℂ)
  have hz : z ∈ ball (0 : Fin n → ℂ) ε := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε]; intro j
    by_cases hji : j = i
    · subst hji; simp [z, abs_of_pos hε]; linarith
    · simp [z, hji, hε]
  have hzi : z i = 0 := hs hz
  simp only [z, Pi.single_eq_same, Complex.ofReal_eq_zero] at hzi
  linarith

/-- Restriction `z' ↦ Fin.snoc z' 0` gives `HolomorphicGerm (m + 1) →ₐ[ℂ] HolomorphicGerm m`. -/
noncomputable def restrictLastAlgHom (m : ℕ) :
    HolomorphicGerm (m + 1) →ₐ[ℂ] HolomorphicGerm m :=
  compAlgHom (fun z' : Fin m → ℂ => (Fin.snoc z' (0 : ℂ) : Fin (m + 1) → ℂ))
    isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun i => Fin.lastCases (by simp [differentiable_const])
      (fun j => by simpa using differentiable_apply j) i).differentiableOn
    (by ext i; exact Fin.lastCases (by simp) (fun j => by simp) i)

lemma restrictLast_comp_initEmbed (m : ℕ) (φ : HolomorphicGerm m) :
    restrictLastAlgHom m (initEmbed m φ) = φ := by
  rcases exists_ball_rep φ with ⟨f, _, _, _, hfeq⟩
  apply Subtype.ext
  have h1 := compAlgHom_coe (fun z : Fin (m + 1) → ℂ => Fin.init z) isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun j => differentiable_apply j.castSucc).differentiableOn
    (by ext; simp [Fin.init]) φ f hfeq
  have h2 := compAlgHom_coe (fun z' : Fin m → ℂ => (Fin.snoc z' (0 : ℂ) : Fin (m + 1) → ℂ))
    isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun i => Fin.lastCases (by simp [differentiable_const])
      (fun j => by simpa using differentiable_apply j) i).differentiableOn
    (by ext i; exact Fin.lastCases (by simp) (fun j => by simp) i)
    (initEmbed m φ) (f ∘ Fin.init) h1.symm
  change (restrictLastAlgHom m (initEmbed m φ)).1 = φ.1
  unfold restrictLastAlgHom; rw [h2, ← hfeq]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z' => by simp [Function.comp_def])

lemma ker_restrictLast (m : ℕ) :
    RingHom.ker (restrictLastAlgHom m).toRingHom =
      Ideal.span ({coordGerm (Fin.last m)} : Set (HolomorphicGerm (m + 1))) := by
  ext φ
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton]
  have hw0 : restrictLastAlgHom m (coordGerm (Fin.last m)) = 0 := by
    apply Subtype.ext
    have hc := compAlgHom_coe (fun z' : Fin m → ℂ => (Fin.snoc z' (0 : ℂ) : Fin (m + 1) → ℂ))
      isOpen_univ (Set.mem_univ _)
      (differentiable_pi.mpr fun i => Fin.lastCases (by simp [differentiable_const])
        (fun j => by simpa using differentiable_apply j) i).differentiableOn
      (by ext i; exact Fin.lastCases (by simp) (fun j => by simp) i)
      (coordGerm (Fin.last m)) (fun z => z (Fin.last m)) rfl
    change (restrictLastAlgHom m (coordGerm (Fin.last m))).1 = 0
    unfold restrictLastAlgHom; rw [hc]; exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)
  constructor
  · intro hφ
    obtain ⟨q, r, hdiv⟩ := weierstrass_div_germ (m := m) (k := 1) (fun _ => 0)
      (fun _ => Ideal.zero_mem _) φ
    simp only [pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one,
      map_zero, zero_mul, add_zero] at hdiv
    have hr0 : r 0 = 0 := by
      have := congrArg (restrictLastAlgHom m) hdiv
      rw [hφ, map_add, map_mul, hw0, zero_mul, zero_add, restrictLast_comp_initEmbed] at this
      exact this.symm
    rw [hr0, map_zero, add_zero] at hdiv
    exact ⟨q, hdiv⟩
  · rintro ⟨q, rfl⟩
    rw [map_mul, hw0, zero_mul]

/-- Quotienting `HolomorphicGerm (m + 1)` by `coordGerm (Fin.last m)` yields `HolomorphicGerm m`. -/
noncomputable def quotLastCoordEquiv (m : ℕ) :
    (HolomorphicGerm (m + 1) ⧸
      Ideal.span ({coordGerm (Fin.last m)} : Set (HolomorphicGerm (m + 1)))) ≃+*
    HolomorphicGerm m :=
  (Ideal.quotEquivOfEq (ker_restrictLast m).symm).trans
    (RingHom.quotientKerEquivOfSurjective fun φ =>
      ⟨initEmbed m φ, restrictLast_comp_initEmbed m φ⟩)

lemma quotLastCoordEquiv_mk_initEmbed (m : ℕ) (a : HolomorphicGerm m) :
    quotLastCoordEquiv m (Ideal.Quotient.mk _ (initEmbed m a)) = a :=
  restrictLast_comp_initEmbed m a

/-- `HolomorphicGerm 0` is isomorphic to `ℂ`, hence a field of Krull dimension `0`. -/
noncomputable def holomorphicGermZeroEquiv : HolomorphicGerm 0 ≃+* ℂ :=
  RingEquiv.ofBijective (evalZeroAlgHom 0).toRingHom
    ⟨fun a b hab => Subtype.ext <| by
      rcases exists_ball_rep a with ⟨fa, _, _, _, hfa⟩
      rcases exists_ball_rep b with ⟨fb, _, _, _, hfb⟩
      have ha0 : fa 0 = evalZeroAlgHom 0 a := (evalZero_mk hfa).symm
      have hb0 : fb 0 = evalZeroAlgHom 0 b := (evalZero_mk hfb).symm
      rw [← hfa, ← hfb]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
        have hz : z = 0 := Subsingleton.elim z 0
        change fa z = fb z; rw [hz, ha0, hb0]; exact hab),
     fun c => ⟨algebraMap ℂ (HolomorphicGerm 0) c, (evalZeroAlgHom 0).commutes c⟩⟩

/-- Coordinate list `[coordGerm 0, ..., coordGerm (n - 1)]` in `HolomorphicGerm n`. -/
noncomputable def coordList : ∀ n : ℕ, List (HolomorphicGerm n)
  | 0 => []
  | m + 1 => coordGerm (Fin.last m) :: (coordList m).map (initEmbed m)

lemma coordList_length : ∀ n : ℕ, (coordList n).length = n
  | 0 => rfl
  | m + 1 => by simp [coordList, coordList_length m]

lemma coordList_mem_maximalIdeal : ∀ (n : ℕ) (x : HolomorphicGerm n),
    x ∈ coordList n → x ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)
  | 0, _, h => nomatch h
  | m + 1, _, h => by
    simp only [coordList, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨a, ha, rfl⟩
    · exact coordGerm_mem_maximalIdeal (Fin.last m)
    · have ha0 : evalZeroAlgHom m a = 0 :=
        (mem_maximalIdeal_holomorphicGerm a).mp (coordList_mem_maximalIdeal m a ha)
      rw [mem_maximalIdeal_holomorphicGerm]
      rcases exists_ball_rep a with ⟨fa, _, _, _, hfa⟩
      have hc := compAlgHom_coe (fun z : Fin (m + 1) → ℂ => Fin.init z) isOpen_univ
        (Set.mem_univ _) (differentiable_pi.mpr fun j => differentiable_apply j.castSucc).differentiableOn
        (by ext; simp [Fin.init]) a fa hfa
      exact (evalZero_mk (φ := initEmbed m a) (f := fa ∘ Fin.init) (by unfold initEmbed; exact hc.symm)).trans (by
        have h0 : Fin.init (0 : Fin (m + 1) → ℂ) = (0 : Fin m → ℂ) := by ext; simp [Fin.init]
        change fa (Fin.init (0 : Fin (m + 1) → ℂ)) = 0; rw [h0, ← evalZero_mk hfa, ha0])

lemma coordList_isRegular : ∀ n : ℕ,
    RingTheory.Sequence.IsRegular (HolomorphicGerm n) (coordList n)
  | 0 => (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
      (coordList_mem_maximalIdeal 0)).mpr
      (RingTheory.Sequence.IsWeaklyRegular.nil (HolomorphicGerm 0) (HolomorphicGerm 0))
  | m + 1 => by
    refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
      (coordList_mem_maximalIdeal (m + 1))).mpr ?_
    rw [coordList, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨fun _ _ hxy => mul_left_cancel₀ (coordGerm_ne_zero (Fin.last m)) hxy, ?_⟩
    let I := Ideal.span ({coordGerm (Fin.last m)} : Set (HolomorphicGerm (m + 1)))
    have : IsLocalRing (HolomorphicGerm (m + 1) ⧸ I) := isLocalRing_quot (ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (span_singleton_le_iff.mpr (coordGerm_mem_maximalIdeal (Fin.last m))))
    have hmemQ : ∀ u ∈ ((coordList m).map (initEmbed m)).map (Ideal.Quotient.mk I),
        u ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (m + 1) ⧸ I) := by
      intro u hu; rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
      exact mem_maximalIdeal_quot (span_singleton_le_iff.mpr
        (coordGerm_mem_maximalIdeal (Fin.last m))) a
        (coordList_mem_maximalIdeal (m + 1) a (List.mem_cons_of_mem _ ha))
    have hmap : (((coordList m).map (initEmbed m)).map (Ideal.Quotient.mk I)).map
        (quotLastCoordEquiv m) = coordList m := by
      simp only [List.map_map]
      conv_rhs => rw [← List.map_id (coordList m)]
      congr 1; funext a; exact quotLastCoordEquiv_mk_initEmbed m a
    have hregQ := isRegular_of_ringEquiv_local m (quotLastCoordEquiv m)
      (by simp [coordList_length]) hmemQ (by rw [hmap]; exact coordList_isRegular m)
    have hwQ : RingTheory.Sequence.IsWeaklyRegular (HolomorphicGerm (m + 1) ⧸ I)
        ((coordList m).map (initEmbed m)) :=
      (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
        (HolomorphicGerm (m + 1) ⧸ I) (HolomorphicGerm (m + 1) ⧸ I) _).mp hregQ.toIsWeaklyRegular
    exact isWeaklyRegular_of_linearEquiv (quotSMulTopEquivQuot (coordGerm (Fin.last m))).symm hwQ

lemma coordList_span_eq_maximalIdeal (n : ℕ) :
    Ideal.ofList (coordList n) = IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
  induction n with
  | zero =>
    apply le_antisymm (by simp [coordList, Ideal.ofList])
    intro x hx
    have hx0 : evalZeroAlgHom 0 x = 0 := (mem_maximalIdeal_holomorphicGerm x).mp hx
    have : x = 0 := holomorphicGermZeroEquiv.injective (by simpa [holomorphicGermZeroEquiv] using hx0)
    simp [this]
  | succ m ih =>
    rw [maximalIdeal_eq_span_coord]
    apply le_antisymm
    · rw [← maximalIdeal_eq_span_coord, Ideal.ofList, Ideal.span_le]
      exact fun x hx => coordList_mem_maximalIdeal (m + 1) x hx
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · exact Ideal.subset_span (by simp [coordList])
      · intro j
        have hj : coordGerm j ∈ Ideal.ofList (coordList m) := by
          rw [ih]; exact coordGerm_mem_maximalIdeal j
        have hmap : Ideal.map (initEmbed m).toRingHom (Ideal.ofList (coordList m)) ≤
            Ideal.ofList (coordList (m + 1)) := by
          rw [Ideal.map_le_iff_le_comap, Ideal.ofList, Ideal.span_le]
          intro a ha
          exact Ideal.subset_span (by simp only [coordList, List.mem_cons, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩)
        have heq : initEmbed m (coordGerm j) = coordGerm j.castSucc := Subtype.ext rfl
        rw [← heq]
        exact hmap (Ideal.mem_map_of_mem (initEmbed m).toRingHom hj)

/-- `HolomorphicGerm n` is a Cohen-Macaulay local ring of Krull dimension `n`. -/
lemma ringKrullDim_holomorphicGerm : ∀ n : ℕ,
    ringKrullDim (HolomorphicGerm n) = (n : WithBot ℕ∞)
  | 0 => by
    rw [ringKrullDim_eq_of_ringEquiv holomorphicGermZeroEquiv]
    simp [ringKrullDim_eq_zero_of_field]
  | m + 1 => by
    have hreg : IsSMulRegular (HolomorphicGerm (m + 1)) (coordGerm (Fin.last m)) :=
      fun _ _ h => mul_left_cancel₀ (coordGerm_ne_zero (Fin.last m)) h
    have hkr := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
      hreg (coordGerm_mem_maximalIdeal (Fin.last m))
    rw [ringKrullDim_eq_of_ringEquiv (quotLastCoordEquiv m),
      ringKrullDim_holomorphicGerm m] at hkr
    exact hkr.symm

theorem isCMLocal_holomorphicGerm (n : ℕ) : IsCMLocal (HolomorphicGerm n) n :=
  ⟨inferInstance, coordList n, coordList_length n, coordList_mem_maximalIdeal n,
    coordList_isRegular n, ringKrullDim_holomorphicGerm n⟩

/-! ### 2. Rückert-Weierstrass Finite Preparation Theorem -/

/-- Embedding `HolomorphicGerm q →ₐ[ℂ] HolomorphicGerm (q + m)` on the first `q` coordinates. -/
noncomputable def firstEmbed (q m : ℕ) :
    HolomorphicGerm q →ₐ[ℂ] HolomorphicGerm (q + m) :=
  compAlgHom (fun z : Fin (q + m) → ℂ => fun j : Fin q => z (Fin.castAdd m j))
    isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun j => differentiable_apply (Fin.castAdd m j)).differentiableOn
    rfl

lemma initEmbed_comp_firstEmbed (q m : ℕ) (a : HolomorphicGerm q) :
    initEmbed (q + m) (firstEmbed q m a) = firstEmbed q (m + 1) a := by
  rcases exists_ball_rep a with ⟨fa, _, _, _, hfa⟩
  apply Subtype.ext
  have h1 := compAlgHom_coe (fun z : Fin (q + m) → ℂ => fun j : Fin q => z (Fin.castAdd m j))
    isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun j => differentiable_apply (Fin.castAdd m j)).differentiableOn
    rfl a fa hfa
  have h2 := compAlgHom_coe (fun z : Fin (q + m + 1) → ℂ => Fin.init z)
    isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun i => differentiable_apply i.castSucc).differentiableOn
    (by ext; simp [Fin.init]) (firstEmbed q m a) _ h1.symm
  have h3 := compAlgHom_coe (fun z : Fin (q + (m + 1)) → ℂ =>
      fun j : Fin q => z (Fin.castAdd (m + 1) j))
    isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun j => differentiable_apply (Fin.castAdd (m + 1) j)).differentiableOn
    rfl a fa hfa
  change (initEmbed (q + m) (firstEmbed q m a)).1 = (firstEmbed q (m + 1) a).1
  unfold initEmbed; rw [h2]; unfold firstEmbed; rw [h3]; rfl

lemma firstEmbed_zero_bijective (q : ℕ) : Function.Bijective (firstEmbed q 0) := by
  let inv : HolomorphicGerm (q + 0) →ₐ[ℂ] HolomorphicGerm q :=
    compAlgHom (fun z : Fin q → ℂ => fun j : Fin (q + 0) => z ⟨j.1, j.2⟩)
      isOpen_univ (Set.mem_univ _)
      (differentiable_pi.mpr fun j : Fin (q + 0) => differentiable_apply (⟨j.1, j.2⟩ : Fin q)).differentiableOn rfl
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ h => ?_, fun ⟨b, hb⟩ => ⟨inv ⟨b, hb⟩, Subtype.ext ?_⟩⟩
  · have hc := congrArg inv h; apply Subtype.ext
    revert ha hb h hc; refine Filter.Germ.inductionOn a fun fa => Filter.Germ.inductionOn b fun fb _ _ _ hc =>
      congrArg Subtype.val hc
  · revert hb; refine Filter.Germ.inductionOn b fun _ _ => rfl

lemma firstEmbed_coordGerm (q m : ℕ) (j : Fin q) :
    firstEmbed q m (coordGerm j) = coordGerm (Fin.castAdd m j) :=
  Subtype.ext rfl

lemma firstEmbed_injective (q m : ℕ) : Function.Injective (firstEmbed q m) := by
  induction m with
  | zero => exact (firstEmbed_zero_bijective q).1
  | succ m ih =>
    intro a b hab
    apply ih
    have h1 := congrArg (restrictLastAlgHom (q + m)) hab
    rwa [← initEmbed_comp_firstEmbed, ← initEmbed_comp_firstEmbed,
      restrictLast_comp_initEmbed, restrictLast_comp_initEmbed] at h1

/-- Ideal in `HolomorphicGerm (q + m)` generated by the first `q` coordinate germs. -/
noncomputable def firstCoordIdeal (q m : ℕ) : Ideal (HolomorphicGerm (q + m)) :=
  Ideal.span (Set.range fun j : Fin q => coordGerm (Fin.castAdd m j))

/-- Evaluating any element of `firstCoordIdeal q (m + 1)` on `Fin.snoc 0 ζ` is eventually `0`. -/
lemma firstCoordIdeal_eval_snoc_zero {q m : ℕ} {u : HolomorphicGerm (q + m + 1)}
    (hu : u ∈ firstCoordIdeal q (m + 1)) {fu : (Fin (q + m + 1) → ℂ) → ℂ}
    (hfu : (↑fu : Filter.Germ (nhds (0 : Fin (q + m + 1) → ℂ)) ℂ) = u.1) :
    (fun ζ : ℂ => fu (Fin.snoc (0 : Fin (q + m) → ℂ) ζ)) =ᶠ[nhds (0 : ℂ)] 0 := by
  let snocHom : HolomorphicGerm (q + m + 1) →ₐ[ℂ] HolomorphicGerm 1 :=
    compAlgHom (fun w : Fin 1 → ℂ => (Fin.snoc (0 : Fin (q + m) → ℂ) (w 0) : Fin (q + m + 1) → ℂ))
      isOpen_univ (Set.mem_univ _)
      (differentiable_pi.mpr fun i => Fin.lastCases (by simpa using differentiable_apply 0)
        (fun _ => by simp [differentiable_const]) i).differentiableOn
      (by ext i; exact Fin.lastCases (by simp) (fun _ => by simp) i)
  have hkill : firstCoordIdeal q (m + 1) ≤ RingHom.ker snocHom.toRingHom := by
    rw [firstCoordIdeal, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    apply Subtype.ext
    have hc := compAlgHom_coe
      (fun w : Fin 1 → ℂ => (Fin.snoc (0 : Fin (q + m) → ℂ) (w 0) : Fin (q + m + 1) → ℂ))
      isOpen_univ (Set.mem_univ _)
      (differentiable_pi.mpr fun i => Fin.lastCases (by simpa using differentiable_apply 0)
        (fun _ => by simp [differentiable_const]) i).differentiableOn
      (by ext i; exact Fin.lastCases (by simp) (fun _ => by simp) i)
      (coordGerm (Fin.castAdd (m + 1) j)) (fun z => z (Fin.castAdd (m + 1) j)) rfl
    change (snocHom _).1 = 0; dsimp only [snocHom]; rw [hc]
    refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun w => ?_)
    have hlt : (Fin.castAdd (m + 1) j : Fin (q + m + 1)).1 < q + m := by simp; omega
    let idx : Fin (q + m) := ⟨j.1, hlt⟩
    have heq : (Fin.castAdd (m + 1) j : Fin (q + m + 1)) = idx.castSucc := Fin.ext rfl
    change (Fin.snoc (0 : Fin (q + m) → ℂ) (w 0) : Fin (q + m + 1) → ℂ) (Fin.castAdd (m + 1) j) = 0
    rw [heq, Fin.snoc_castSucc]; rfl
  have hu0 : snocHom u = 0 := hkill hu
  have hc := compAlgHom_coe
    (fun w : Fin 1 → ℂ => (Fin.snoc (0 : Fin (q + m) → ℂ) (w 0) : Fin (q + m + 1) → ℂ))
    isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun i => Fin.lastCases (by simpa using differentiable_apply 0)
      (fun _ => by simp [differentiable_const]) i).differentiableOn
    (by ext i; exact Fin.lastCases (by simp) (fun _ => by simp) i) u fu hfu
  rw [hu0] at hc
  have hev1 : (fun w : Fin 1 → ℂ => fu (Fin.snoc 0 (w 0))) =ᶠ[nhds (0 : Fin 1 → ℂ)] 0 :=
    Filter.Germ.coe_eq.mp hc.symm
  have ht : Tendsto (fun ζ : ℂ => (fun _ : Fin 1 => ζ)) (nhds 0) (nhds (0 : Fin 1 → ℂ)) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_id
  exact ht.eventually hev1

/-- Given `h = aeval (coordGerm (Fin.last n)) P - u` with `P : ℂ[X]`, `P ≠ 0`, and `u` vanishing
along `Fin.snoc 0 ·`, any ball representative `fh` of `h` is regular in the last variable. -/
lemma not_eventuallyEq_zero_of_aeval_sub {n : ℕ} {P : ℂ[X]} (hP : P ≠ 0)
    {u : HolomorphicGerm (n + 1)}
    (hu : ∀ (fu : (Fin (n + 1) → ℂ) → ℂ),
      (↑fu : Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) = u.1 →
      (fun ζ : ℂ => fu (Fin.snoc (0 : Fin n → ℂ) ζ)) =ᶠ[nhds (0 : ℂ)] 0)
    {fh : (Fin (n + 1) → ℂ) → ℂ}
    (hfh : (↑fh : Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) =
      (Polynomial.aeval (coordGerm (Fin.last n)) P - u).1) :
    ¬ ((fun ζ : ℂ => fh (Fin.snoc (0 : Fin n → ℂ) ζ)) =ᶠ[nhds (0 : ℂ)] 0) := by
  intro hev0
  rcases exists_ball_rep u with ⟨fu, _, _, _, hfu⟩
  have hPcoe : (Polynomial.aeval (coordGerm (Fin.last n)) P).1 =
      (↑(fun z : Fin (n + 1) → ℂ => P.eval (z (Fin.last n))) :
        Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) := by
    clear hP hfh
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Subring.coe_add, hp, hq]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => Polynomial.eval_add (p := p) (q := q) (x := z (Fin.last n)) |>.symm)
    | monomial d c =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      rfl
  have hdiff : fh =ᶠ[nhds (0 : Fin (n + 1) → ℂ)]
      fun z => P.eval (z (Fin.last n)) - fu z := by
    apply Filter.Germ.coe_eq.mp
    rw [hfh, AddSubgroupClass.coe_sub, hPcoe, ← hfu]; rfl
  have ht : Tendsto (fun ζ : ℂ => (Fin.snoc (0 : Fin n → ℂ) ζ : Fin (n + 1) → ℂ))
      (nhds 0) (nhds 0) :=
    tendsto_pi_nhds.mpr fun i => Fin.lastCases
      (by have he : (fun ζ : ℂ => (Fin.snoc (0 : Fin n → ℂ) ζ : Fin (n + 1) → ℂ) (Fin.last n)) = id :=
            funext fun _ => by simp
          rw [he]; exact tendsto_id)
      (fun j => by
          have he : (fun ζ : ℂ => (Fin.snoc (0 : Fin n → ℂ) ζ : Fin (n + 1) → ℂ) j.castSucc) = fun _ => 0 :=
            funext fun _ => by simp
          rw [he]; exact tendsto_const_nhds) i
  have h1 : (fun ζ : ℂ => fh (Fin.snoc 0 ζ)) =ᶠ[nhds (0 : ℂ)]
      fun ζ => P.eval ζ - fu (Fin.snoc 0 ζ) := by
    filter_upwards [ht.eventually hdiff] with ζ hζ
    simpa using hζ
  have hPeval : (fun ζ : ℂ => P.eval ζ) =ᶠ[nhds (0 : ℂ)] 0 := by
    filter_upwards [hev0, h1, hu fu hfu] with ζ h0 he hfu0
    change P.eval ζ = 0
    change fh (Fin.snoc 0 ζ) = 0 at h0
    change fu (Fin.snoc 0 ζ) = 0 at hfu0
    rw [h0, hfu0, sub_zero] at he
    exact he.symm
  rcases Metric.mem_nhds_iff.mp hPeval with ⟨ε, hε, hε0⟩
  have hinf : (ball (0 : ℂ) ε).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((ε / ((k : ℝ) + 2) : ℝ) : ℂ))
        (fun a b hab => ?_) (fun k => ?_)
      · have hre : ε / ((a : ℝ) + 2) = ε / ((b : ℝ) + 2) := Complex.ofReal_injective hab
        have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
        rw [div_eq_div_iff ha.ne' hb.ne'] at hre
        have : (a : ℝ) = (b : ℝ) := by nlinarith
        exact_mod_cast this
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact hinf ((Polynomial.finite_setOfPred_isRoot hP).subset fun ζ hζ => hε0 hζ)

/-- Helper: extract a Weierstrass polynomial `W ∈ J` whenever `aeval z_last P ∈ J ⊔ firstCoordIdeal`
for a nonzero `P : ℂ[X]`. -/
lemma exists_weierstrass_mem_of_aeval_mem {q m : ℕ} {J : Ideal (HolomorphicGerm (q + m + 1))}
    {P : ℂ[X]} (hP : P ≠ 0)
    (hmem : Polynomial.aeval (coordGerm (Fin.last (q + m))) P ∈ J ⊔ firstCoordIdeal q (m + 1)) :
    ∃ (k : ℕ) (a : Fin k → HolomorphicGerm (q + m)),
      (∀ j, a j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (q + m))) ∧
      (coordGerm (Fin.last (q + m)) ^ k +
        ∑ j : Fin k, initEmbed (q + m) (a j) * coordGerm (Fin.last (q + m)) ^ (j : ℕ)) ∈ J := by
  rcases Submodule.mem_sup.mp hmem with ⟨h, hhJ, u, huW, hhu⟩
  have hheq : h = Polynomial.aeval (coordGerm (Fin.last (q + m))) P - u := eq_sub_of_add_eq hhu
  rcases exists_ball_rep h with ⟨fh, R, hR, hfhd, hfheq⟩
  have hreg : ¬ ((fun ζ : ℂ => fh (Fin.snoc (0 : Fin (q + m) → ℂ) ζ)) =ᶠ[nhds (0 : ℂ)] 0) :=
    not_eventuallyEq_zero_of_aeval_sub hP
      (fun fu hfu => firstCoordIdeal_eval_snoc_zero huW hfu) (hheq ▸ hfheq)
  obtain ⟨k, δ, ρ, a, u₀, hδ, hρ, _, _, ha, hud, huspec⟩ := weierstrass_prep hR hfhd hreg
  let ag : Fin k → HolomorphicGerm (q + m) := fun j =>
    mkGerm (a j) isOpen_ball (mem_ball_self hδ) (ha j).1
  have hag : ∀ j, ag j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (q + m)) := fun j =>
    (mem_maximalIdeal_holomorphicGerm (ag j)).mpr (ha j).2
  let Wg : HolomorphicGerm (q + m + 1) :=
    coordGerm (Fin.last (q + m)) ^ k +
      ∑ j : Fin k, initEmbed (q + m) (ag j) * coordGerm (Fin.last (q + m)) ^ (j : ℕ)
  have hUo : IsOpen {z : Fin (q + m + 1) → ℂ |
      Fin.init z ∈ ball (0 : Fin (q + m) → ℂ) δ ∧ z (Fin.last (q + m)) ∈ ball (0 : ℂ) ρ} :=
    IsOpen.inter
      ((isOpen_ball (x := (0 : Fin (q + m) → ℂ)) (ε := δ)).preimage
        (show Continuous (fun z : Fin (q + m + 1) → ℂ => Fin.init z) from
          continuous_pi fun j => continuous_apply j.castSucc))
      ((isOpen_ball (x := (0 : ℂ)) (ε := ρ)).preimage
        (show Continuous (fun z : Fin (q + m + 1) → ℂ => z (Fin.last (q + m))) from
          continuous_apply (Fin.last (q + m))))
  have hU0 : (0 : Fin (q + m + 1) → ℂ) ∈ {z : Fin (q + m + 1) → ℂ |
      Fin.init z ∈ ball (0 : Fin (q + m) → ℂ) δ ∧ z (Fin.last (q + m)) ∈ ball (0 : ℂ) ρ} :=
    ⟨by have hi : Fin.init (0 : Fin (q + m + 1) → ℂ) = 0 := by ext; simp [Fin.init]
        change Fin.init (0 : Fin (q + m + 1) → ℂ) ∈ ball 0 δ; rw [hi]; exact mem_ball_self hδ,
     mem_ball_self hρ⟩
  let ug : HolomorphicGerm (q + m + 1) := mkGerm u₀ hUo hU0 hud
  have huu : IsUnit ug := (isUnit_iff_evalZero_ne_zero ug).mpr ((huspec 0 hU0.1 hU0.2).1)
  have hfac : h = Wg * ug := by
    apply Subtype.ext
    rw [← hfheq, Subring.coe_mul]
    have hWc : Wg.1 = (↑(fun z : Fin (q + m + 1) → ℂ =>
        z (Fin.last (q + m)) ^ k +
          ∑ j : Fin k, a j (Fin.init z) * z (Fin.last (q + m)) ^ (j : ℕ)) :
        Filter.Germ (nhds (0 : Fin (q + m + 1) → ℂ)) ℂ) := by
      dsimp [Wg]; rw [AddSubmonoidClass.coe_finsetSum]
      have hs : ∀ s : Finset (Fin k),
          (∑ i ∈ s, (initEmbed (q + m) (ag i) * coordGerm (Fin.last (q + m)) ^ (i : ℕ)).1) =
          (↑(fun z : Fin (q + m + 1) → ℂ =>
            ∑ i ∈ s, a i (Fin.init z) * z (Fin.last (q + m)) ^ (i : ℕ)) :
            Filter.Germ (nhds (0 : Fin (q + m + 1) → ℂ)) ℂ) := by
        intro s; induction s using Finset.induction_on with
        | empty => rfl
        | insert i s his ih =>
          rw [Finset.sum_insert his, ih]
          have hi : (initEmbed (q + m) (ag i) * coordGerm (Fin.last (q + m)) ^ (i : ℕ)).1 =
              (↑(fun z : Fin (q + m + 1) → ℂ =>
                a i (Fin.init z) * z (Fin.last (q + m)) ^ (i : ℕ)) :
                Filter.Germ (nhds (0 : Fin (q + m + 1) → ℂ)) ℂ) := rfl
          rw [hi]
          exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
            exact (Finset.sum_insert (f := fun x : Fin k => a x (Fin.init z) * z (Fin.last (q + m)) ^ (x : ℕ)) his).symm)
      rw [hs Finset.univ]; rfl
    rw [hWc]
    exact Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (hUo.mem_nhds hU0) fun z hz =>
      (huspec z hz.1 hz.2).2)
  rcases huu.exists_right_inv with ⟨v, hv⟩
  refine ⟨k, ag, hag, ?_⟩
  have h1 : h * v ∈ J := Ideal.mul_mem_right v J hhJ
  rwa [hfac, mul_assoc, hv, mul_one] at h1

/-- If an ideal `L ≤ HolomorphicGerm (q + m)` contains `firstCoordIdeal q m` and a nonzero
`ℂ`-polynomial in each remaining coordinate `coordGerm (Fin.natAdd q i)`, then
`HolomorphicGerm (q + m) ⧸ L` is finite-dimensional over `ℂ`. -/
lemma finiteDimensional_of_coord_polys : ∀ (m : ℕ) {q : ℕ}
    (L : Ideal (HolomorphicGerm (q + m))),
    firstCoordIdeal q m ≤ L →
    (∀ i : Fin m, ∃ P : ℂ[X], P ≠ 0 ∧ Polynomial.aeval (coordGerm (Fin.natAdd q i)) P ∈ L) →
    FiniteDimensional ℂ (HolomorphicGerm (q + m) ⧸ L)
  | 0, q, L, hW, _ => by
    have hmax : IsLocalRing.maximalIdeal (HolomorphicGerm (q + 0)) ≤ L := by
      rw [maximalIdeal_eq_span_coord, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hW (Ideal.subset_span ⟨⟨i.1, i.2⟩, rfl⟩)
    refine ⟨⟨{1}, eq_top_iff.mpr fun x _ => ?_⟩⟩
    rcases Ideal.Quotient.mk_surjective x with ⟨φ, rfl⟩
    let c : ℂ := evalZeroAlgHom (q + 0) φ
    have hmem : φ - algebraMap ℂ (HolomorphicGerm (q + 0)) c ∈ L :=
      hmax ((mem_maximalIdeal_holomorphicGerm _).mpr (by simp [c]))
    have heq : (Ideal.Quotient.mk L) φ = c • (1 : HolomorphicGerm (q + 0) ⧸ L) := by
      rw [Algebra.smul_def, mul_one]
      exact eq_of_sub_eq_zero ((Ideal.Quotient.eq_zero_iff_mem).mpr hmem)
    rw [heq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Finset.mem_singleton_self 1))
  | m + 1, q, L, hW, hpoly => by
    classical
    rcases hpoly (Fin.last m) with ⟨Pl, hPl, hPlm⟩
    have hlast : Fin.natAdd q (Fin.last m) = Fin.last (q + m) := Fin.ext (by simp)
    rw [hlast] at hPlm
    obtain ⟨k, a, ha, hWL⟩ := exists_weierstrass_mem_of_aeval_mem (q := q) (m := m) hPl
      (Submodule.mem_sup_left hPlm)
    let L' : Ideal (HolomorphicGerm (q + m)) := L.comap (initEmbed (q + m)).toRingHom
    have hW' : firstCoordIdeal q m ≤ L' := by
      rw [firstCoordIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩
      change initEmbed (q + m) (coordGerm (Fin.castAdd m j)) ∈ L
      have : initEmbed (q + m) (coordGerm (Fin.castAdd m j)) =
          coordGerm (Fin.castAdd (m + 1) j) := Subtype.ext rfl
      rw [this]; exact hW (Ideal.subset_span ⟨j, rfl⟩)
    have hpoly' : ∀ i : Fin m, ∃ P : ℂ[X], P ≠ 0 ∧
        Polynomial.aeval (coordGerm (Fin.natAdd q i)) P ∈ L' := by
      intro i
      rcases hpoly i.castSucc with ⟨Pi, hPi, hPim⟩
      refine ⟨Pi, hPi, ?_⟩
      change initEmbed (q + m) (Polynomial.aeval (coordGerm (Fin.natAdd q i)) Pi) ∈ L
      rw [← Polynomial.aeval_algHom_apply (initEmbed (q + m))]
      have hc : initEmbed (q + m) (coordGerm (Fin.natAdd q i)) =
          coordGerm (Fin.natAdd q i.castSucc) := Subtype.ext rfl
      simpa [hc] using hPim
    have hfd' : FiniteDimensional ℂ (HolomorphicGerm (q + m) ⧸ L') :=
      finiteDimensional_of_coord_polys m L' hW' hpoly'
    have hfinQ := quot_finite_of_gen (initEmbed (q + m)).toRingHom L' L le_rfl
      (fun j : Fin k => coordGerm (Fin.last (q + m)) ^ (j : ℕ)) fun g => by
        obtain ⟨qg, rg, hdiv⟩ := weierstrass_div_germ a ha g
        exact ⟨rg, by
          change g - ∑ j, initEmbed (q + m) (rg j) * coordGerm (Fin.last (q + m)) ^ (j : ℕ) ∈ L
          rw [sub_eq_of_eq_add hdiv]; exact Ideal.mul_mem_right qg L hWL⟩
    exact finite_trans_alg (algebraMap ℂ (HolomorphicGerm (q + m) ⧸ L'))
      (Ideal.Quotient.lift L' ((Ideal.Quotient.mk L).comp (initEmbed (q + m)).toRingHom)
        fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
      (algebraMap ℂ (HolomorphicGerm (q + (m + 1)) ⧸ L))
      (RingHom.ext fun c => by
        change Ideal.Quotient.mk L (initEmbed (q + m) (algebraMap ℂ _ c)) = _
        rw [AlgHom.commutes]; rfl)
      hfd' hfinQ

/-- Every element of a finite-dimensional `ℂ`-algebra is annihilated by a nonzero `P : ℂ[X]`. -/
lemma exists_nonzero_poly_aeval_eq_zero {Q : Type*} [CommRing Q] [Algebra ℂ Q]
    [FiniteDimensional ℂ Q] (x : Q) : ∃ P : ℂ[X], P ≠ 0 ∧ Polynomial.aeval x P = 0 := by
  have hni : ¬ LinearIndependent ℂ (fun d : ℕ => x ^ d) := fun hli =>
    by have : Finite ℕ := Module.Finite.finite_basis (Module.Basis.span hli); exact not_finite ℕ
  rw [linearIndependent_iff] at hni; push Not at hni
  rcases hni with ⟨l, hl0, hlnz⟩
  let P : ℂ[X] := l.sum fun d c => Polynomial.monomial d c
  have hPnz : P ≠ 0 := by
    rcases Finsupp.support_nonempty_iff.mpr hlnz with ⟨d, hd'⟩
    have hd : l d ≠ 0 := Finsupp.mem_support_iff.mp hd'
    intro h0
    have := congrArg (fun p : ℂ[X] => p.coeff d) h0
    simp only [P, Polynomial.coeff_zero, Finsupp.sum, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial] at this
    rw [Finset.sum_ite_eq', if_pos hd'] at this
    exact hd this
  refine ⟨P, hPnz, ?_⟩
  simp only [P, Finsupp.sum, map_sum, Polynomial.aeval_monomial]
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl0
  rw [← hl0]; exact Finset.sum_congr rfl fun d _ => by rw [Algebra.smul_def]

/-- **Coordinate Rückert-Weierstrass Finite Preparation**:
if `Module.length ℂ (𝒪_{q+m} ⧸ (J ⊔ firstCoordIdeal q m)) < ⊤`, then `𝒪_{q+m} ⧸ J` is a finite
module over `𝒪_q` (via `firstEmbed q m`). -/
theorem finite_over_firstEmbed (m : ℕ) : ∀ {q : ℕ} (J : Ideal (HolomorphicGerm (q + m))),
    Module.length ℂ (HolomorphicGerm (q + m) ⧸ (J ⊔ firstCoordIdeal q m)) < ⊤ →
    (letI : Algebra (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ J) :=
       ((Ideal.Quotient.mk J).comp (firstEmbed q m).toRingHom).toAlgebra
     Module.Finite (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ J)) := by
  induction m with
  | zero =>
    intro q J _
    exact finite_cyclic_of_surj (firstEmbed q 0).toRingHom (firstEmbed_zero_bijective q).2 J
  | succ m ih_foe =>
    intro q J hlen
    classical
    let A := HolomorphicGerm (q + m)
    let B := HolomorphicGerm (q + m + 1)
    let M := B ⧸ J
    let _ : Algebra A M := ((Ideal.Quotient.mk J).comp (initEmbed (q + m)).toRingHom).toAlgebra
    let _ : Algebra (HolomorphicGerm q) A := (firstEmbed q m).toRingHom.toAlgebra
    let _ : Algebra (HolomorphicGerm q) M :=
      ((Ideal.Quotient.mk J).comp (firstEmbed q (m + 1)).toRingHom).toAlgebra
    have : IsScalarTower (HolomorphicGerm q) A M := IsScalarTower.of_algebraMap_eq fun c => by
      change Ideal.Quotient.mk J (firstEmbed q (m + 1) c) =
        Ideal.Quotient.mk J (initEmbed (q + m) (firstEmbed q m c))
      rw [initEmbed_comp_firstEmbed]
    have hfd0 : FiniteDimensional ℂ (B ⧸ (J ⊔ firstCoordIdeal q (m + 1))) :=
      fd_of_length_lt_top ℂ _ hlen
    -- Step 1: `M` is finite over `A` via Weierstrass preparation + division in `z_{q+m}`!
    obtain ⟨Pl, hPl, hPl0⟩ := exists_nonzero_poly_aeval_eq_zero
      (Ideal.Quotient.mk (J ⊔ firstCoordIdeal q (m + 1)) (coordGerm (Fin.last (q + m))))
    have hPlm : Polynomial.aeval (coordGerm (Fin.last (q + m))) Pl ∈
        J ⊔ firstCoordIdeal q (m + 1) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have : Ideal.Quotient.mk (J ⊔ firstCoordIdeal q (m + 1))
          (Polynomial.aeval (coordGerm (Fin.last (q + m))) Pl) =
          Polynomial.aeval (Ideal.Quotient.mk (J ⊔ firstCoordIdeal q (m + 1))
            (coordGerm (Fin.last (q + m)))) Pl := by
        exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (J ⊔ firstCoordIdeal q (m + 1)))
          (coordGerm (Fin.last (q + m))) Pl).symm
      rwa [this]
    obtain ⟨k, ag, hag, hWJ⟩ := exists_weierstrass_mem_of_aeval_mem hPl hPlm
    let e : Fin k → M := fun j => Ideal.Quotient.mk J (coordGerm (Fin.last (q + m)) ^ (j : ℕ))
    have hspan_e : ∀ x : M, ∃ r : Fin k → A, x = ∑ j : Fin k, r j • e j := fun x => by
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      obtain ⟨qg, rg, hdiv⟩ := weierstrass_div_germ ag hag g
      refine ⟨rg, ?_⟩
      rw [hdiv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right qg J hWJ),
        zero_add, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl
    have hMfinA : Module.Finite A M := Module.Finite.of_fg_top ⟨Finset.univ.image e, eq_top_iff.mpr fun x _ => by
      rcases hspan_e x with ⟨r, rfl⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem e (Finset.mem_univ j)))⟩
    -- Step 2: `J' := Module.annihilator A M` has `Module.length ℂ (A ⧸ (J' ⊔ firstCoordIdeal q m)) < ⊤`
    -- via Nakayama/Cayley-Hamilton determinant trick (`Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul`)!
    let J' : Ideal A := Module.annihilator A M
    have hpoly' : ∀ i : Fin m, ∃ Q : ℂ[X], Q ≠ 0 ∧
        Polynomial.aeval (coordGerm (Fin.natAdd q i)) Q ∈ J' ⊔ firstCoordIdeal q m := by
      intro i
      obtain ⟨Pi, hPi, hPi0⟩ := exists_nonzero_poly_aeval_eq_zero
        (Ideal.Quotient.mk (J ⊔ firstCoordIdeal q (m + 1))
          (initEmbed (q + m) (coordGerm (Fin.natAdd q i))))
      let p : A := Polynomial.aeval (coordGerm (Fin.natAdd q i)) Pi
      have hp_mem : initEmbed (q + m) p ∈ J ⊔ firstCoordIdeal q (m + 1) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have : Ideal.Quotient.mk (J ⊔ firstCoordIdeal q (m + 1)) (initEmbed (q + m) p) =
            Polynomial.aeval (Ideal.Quotient.mk (J ⊔ firstCoordIdeal q (m + 1))
              (initEmbed (q + m) (coordGerm (Fin.natAdd q i)))) Pi :=
          (Polynomial.aeval_algHom_apply
            ((Ideal.Quotient.mkₐ ℂ (J ⊔ firstCoordIdeal q (m + 1))).comp (initEmbed (q + m)))
            (coordGerm (Fin.natAdd q i)) Pi).symm
        rwa [this]
      -- Note `firstCoordIdeal q (m + 1) = (firstCoordIdeal q m).map (initEmbed (q + m))`!
      have hWB_eq : firstCoordIdeal q (m + 1) =
          (firstCoordIdeal q m).map (initEmbed (q + m)).toRingHom := by
        simp only [firstCoordIdeal, Ideal.map_span]
        congr 1; ext x; simp only [Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨coordGerm (Fin.castAdd m j), ⟨j, rfl⟩, Subtype.ext rfl⟩
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, Subtype.ext rfl⟩
      refine ⟨Pi ^ k, pow_ne_zero k hPi, ?_⟩
      have hpk := cayley_hamilton_ann (initEmbed (q + m)).toRingHom J (firstCoordIdeal q m)
        (fun j : Fin k => coordGerm (Fin.last (q + m)) ^ (j : ℕ))
        (fun g => by
          obtain ⟨qg, rg, hdiv⟩ := weierstrass_div_germ ag hag g
          exact ⟨rg, by
            change g - ∑ j, initEmbed (q + m) (rg j) * coordGerm (Fin.last (q + m)) ^ (j : ℕ) ∈ J
            rw [sub_eq_of_eq_add hdiv]; exact Ideal.mul_mem_right qg J hWJ⟩)
        p (hWB_eq ▸ hp_mem)
      rwa [map_pow]

    have hfd' : FiniteDimensional ℂ (A ⧸ (J' ⊔ firstCoordIdeal q m)) :=
      finiteDimensional_of_coord_polys m (J' ⊔ firstCoordIdeal q m) le_sup_right hpoly'
    have hlen' : Module.length ℂ (A ⧸ (J' ⊔ firstCoordIdeal q m)) < ⊤ := length_lt_top_of_fd ℂ _
    have hIH := ih_foe J' hlen'
    exact finite_of_ann_quot (firstEmbed q m).toRingHom (firstEmbed q (m + 1)).toRingHom
      (initEmbed (q + m)).toRingHom (RingHom.ext fun c => initEmbed_comp_firstEmbed q m c)
      J J' hIH hMfinA le_rfl

/-- Pullback `HolomorphicGerm q →ₐ[ℂ] HolomorphicGerm n` along a tuple `φ : Fin q → HolomorphicGerm n`
in the maximal ideal. -/
noncomputable def tuplePullback {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)) :
    HolomorphicGerm q →ₐ[ℂ] HolomorphicGerm n := by
  choose f r hr hfd hfeq using fun j => exists_ball_rep (φ j)
  let W : Set (Fin n → ℂ) := ⋂ j : Fin q, ball (0 : Fin n → ℂ) (r j)
  have hWo : IsOpen W := isOpen_iInter_of_finite fun j => isOpen_ball
  have hW0 : (0 : Fin n → ℂ) ∈ W := Set.mem_iInter.mpr fun j => mem_ball_self (hr j)
  have hf0 : ∀ j, f j 0 = 0 := fun j => by
    rw [← evalZero_mk (hfeq j)]; exact (mem_maximalIdeal_holomorphicGerm (φ j)).mp (hφ j)
  exact compAlgHom (fun z : Fin n → ℂ => fun j : Fin q => f j z) hWo hW0
    (differentiableOn_pi.mpr fun j => (hfd j).mono (Set.iInter_subset _ j))
    (funext hf0)

lemma tuplePullback_coordGerm {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)) (j : Fin q) :
    tuplePullback φ hφ (coordGerm j) = φ j := by
  unfold tuplePullback; dsimp only
  apply Subtype.ext
  have hspec := Classical.choose_spec (exists_ball_rep (φ j))
  rcases hspec with ⟨_, _, _, hfeq⟩
  exact hfeq

lemma tuplePullback_isLocalHom {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)) :
    IsLocalHom (tuplePullback φ hφ).toRingHom := by
  refine ⟨fun a hu => ?_⟩
  rw [isUnit_iff_evalZero_ne_zero] at hu ⊢
  intro ha0
  have ham : a ∈ IsLocalRing.maximalIdeal (HolomorphicGerm q) :=
    (mem_maximalIdeal_holomorphicGerm a).mpr ha0
  rw [maximalIdeal_eq_span_coord] at ham
  have hmap : (tuplePullback φ hφ) a ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
    have hle : (IsLocalRing.maximalIdeal (HolomorphicGerm q)).map (tuplePullback φ hφ).toRingHom ≤
        IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
      rw [maximalIdeal_eq_span_coord, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      change tuplePullback φ hφ (coordGerm j) ∈ _
      rw [tuplePullback_coordGerm]; exact hφ j
    exact hle (Ideal.mem_map_of_mem (tuplePullback φ hφ).toRingHom (by rwa [maximalIdeal_eq_span_coord]))
  exact hu ((mem_maximalIdeal_holomorphicGerm _).mp hmap)

/-- Graph evaluation `HolomorphicGerm (q + n) →ₐ[ℂ] HolomorphicGerm n` sending `(w, z) ↦ (φ(z), z)`. -/
noncomputable def graphEvalAlgHom {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)) :
    HolomorphicGerm (q + n) →ₐ[ℂ] HolomorphicGerm n := by
  choose f r hr hfd hfeq using fun j => exists_ball_rep (φ j)
  let W : Set (Fin n → ℂ) := ⋂ j : Fin q, ball (0 : Fin n → ℂ) (r j)
  have hWo : IsOpen W := isOpen_iInter_of_finite fun j => isOpen_ball
  have hW0 : (0 : Fin n → ℂ) ∈ W := Set.mem_iInter.mpr fun j => mem_ball_self (hr j)
  have hf0 : ∀ j, f j 0 = 0 := fun j => by
    rw [← evalZero_mk (hfeq j)]; exact (mem_maximalIdeal_holomorphicGerm (φ j)).mp (hφ j)
  exact compAlgHom (fun z : Fin n → ℂ => Fin.addCases (fun j => f j z) (fun i => z i)) hWo hW0
    (differentiableOn_pi.mpr fun k => Fin.addCases
      (fun j => by simpa using (hfd j).mono (Set.iInter_subset _ j))
      (fun i => by simpa using (differentiable_apply i).differentiableOn) k)
    (by ext k; exact Fin.addCases (fun j => by simp [hf0 j]) (fun i => by simp) k)

lemma graphEval_comp_firstEmbed {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)) (a : HolomorphicGerm q) :
    graphEvalAlgHom φ hφ (firstEmbed q n a) = tuplePullback φ hφ a := by
  rcases exists_ball_rep a with ⟨fa, _, _, _, hfa⟩
  unfold graphEvalAlgHom tuplePullback
  apply Subtype.ext
  have h1 := compAlgHom_coe (fun z : Fin (q + n) → ℂ => fun j : Fin q => z (Fin.castAdd n j))
    isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun j => differentiable_apply (Fin.castAdd n j)).differentiableOn
    rfl a fa hfa
  dsimp only
  rw [compAlgHom_coe _ _ _ _ _ (firstEmbed q n a) _ h1.symm,
      compAlgHom_coe _ _ _ _ _ a fa hfa]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
    simp [Function.comp_def])

lemma graphEval_surjective {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)) :
    Function.Surjective (graphEvalAlgHom φ hφ) := by
  let sec : HolomorphicGerm n →ₐ[ℂ] HolomorphicGerm (q + n) :=
    compAlgHom (fun u : Fin (q + n) → ℂ => fun i : Fin n => u (Fin.natAdd q i))
      isOpen_univ (Set.mem_univ _)
      (differentiable_pi.mpr fun i => differentiable_apply (Fin.natAdd q i)).differentiableOn rfl
  intro b
  refine ⟨sec b, ?_⟩
  rcases exists_ball_rep b with ⟨fb, _, _, _, hfb⟩
  unfold graphEvalAlgHom; dsimp only
  apply Subtype.ext
  have h1 := compAlgHom_coe _ isOpen_univ (Set.mem_univ _)
    (differentiable_pi.mpr fun i : Fin n => differentiable_apply (Fin.natAdd q i)).differentiableOn
    rfl b fb hfb
  rw [compAlgHom_coe _ _ _ _ _ (sec b) _ h1.symm, ← hfb]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by simp [Function.comp_def])

lemma graphEval_secondCoord {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)) (i : Fin n) :
    graphEvalAlgHom φ hφ (coordGerm (Fin.natAdd q i)) = coordGerm i := by
  unfold graphEvalAlgHom; dsimp only
  apply Subtype.ext
  rw [compAlgHom_coe _ _ _ _ _ (coordGerm (Fin.natAdd q i)) (fun u => u (Fin.natAdd q i)) rfl]
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)

lemma graphEval_ker_contains_graph {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)) :
    let sec : HolomorphicGerm n →ₐ[ℂ] HolomorphicGerm (q + n) :=
      compAlgHom (fun u : Fin (q + n) → ℂ => fun i : Fin n => u (Fin.natAdd q i))
        isOpen_univ (Set.mem_univ _)
        (differentiable_pi.mpr fun i => differentiable_apply (Fin.natAdd q i)).differentiableOn rfl
    (∀ j : Fin q, coordGerm (Fin.castAdd n j) - sec (φ j) ∈
      RingHom.ker (graphEvalAlgHom φ hφ).toRingHom) ∧
    (∀ b : HolomorphicGerm n, graphEvalAlgHom φ hφ (sec b) = b) := by
  intro sec
  have hsec : ∀ b : HolomorphicGerm n, graphEvalAlgHom φ hφ (sec b) = b := fun b => by
    rcases exists_ball_rep b with ⟨fb, _, _, _, hfb⟩
    unfold graphEvalAlgHom; dsimp only; apply Subtype.ext
    have h1 := compAlgHom_coe _ isOpen_univ (Set.mem_univ _)
      (differentiable_pi.mpr fun i : Fin n => differentiable_apply (Fin.natAdd q i)).differentiableOn
      rfl b fb hfb
    rw [compAlgHom_coe _ _ _ _ _ (sec b) _ h1.symm, ← hfb]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp [Function.comp_def])
  refine ⟨fun j => ?_, hsec⟩
  change graphEvalAlgHom φ hφ (coordGerm (Fin.castAdd n j) - sec (φ j)) = 0
  rw [map_sub, ← firstEmbed_coordGerm, graphEval_comp_firstEmbed, tuplePullback_coordGerm,
    hsec (φ j), sub_self]

/-- **General Rückert-Weierstrass Finite Preparation Theorem**:
if `φ : Fin q → 𝔪_n` and `Module.length ℂ (𝒪_n ⧸ (I ⊔ span (range φ))) < ⊤`, then `𝒪_n ⧸ I` is a
finite `𝒪_q`-module via `tuplePullback φ hφ`. -/
theorem finite_preparation {q n : ℕ} (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n))
    (I : Ideal (HolomorphicGerm n))
    (hlen : Module.length ℂ (HolomorphicGerm n ⧸ (I ⊔ Ideal.span (Set.range φ))) < ⊤) :
    letI : Algebra (HolomorphicGerm q) (HolomorphicGerm n ⧸ I) :=
      ((Ideal.Quotient.mk I).comp (tuplePullback φ hφ).toRingHom).toAlgebra
    Module.Finite (HolomorphicGerm q) (HolomorphicGerm n ⧸ I) := by
  let _ : Algebra (HolomorphicGerm q) (HolomorphicGerm n ⧸ I) :=
    ((Ideal.Quotient.mk I).comp (tuplePullback φ hφ).toRingHom).toAlgebra
  let gr := graphEvalAlgHom φ hφ
  let π : HolomorphicGerm (q + n) →ₐ[ℂ] (HolomorphicGerm n ⧸ I) :=
    (Ideal.Quotient.mkₐ ℂ I).comp gr
  let J : Ideal (HolomorphicGerm (q + n)) := RingHom.ker π.toRingHom
  have hπ_surj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp (graphEval_surjective φ hφ)
  -- `HolomorphicGerm (q + n) ⧸ (J ⊔ firstCoordIdeal q n) ≃ₗ[ℂ] HolomorphicGerm n ⧸ (I ⊔ span (range φ))`!
  let π0 : HolomorphicGerm (q + n) →ₐ[ℂ]
      (HolomorphicGerm n ⧸ (I ⊔ Ideal.span (Set.range φ))) :=
    (Ideal.Quotient.mkₐ ℂ (I ⊔ Ideal.span (Set.range φ))).comp gr
  have hker0 : J ⊔ firstCoordIdeal q n = RingHom.ker π0.toRingHom := by
    apply le_antisymm
    · refine sup_le (fun x hx => ?_) ?_
      · have hI : gr x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left hI)
      · rw [firstCoordIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩
        change Ideal.Quotient.mk _ (gr (coordGerm (Fin.castAdd n j))) = 0
        rw [← firstEmbed_coordGerm, graphEval_comp_firstEmbed, tuplePullback_coordGerm]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Submodule.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    · intro x hx
      have hmem : gr x ∈ I ⊔ Ideal.span (Set.range φ) := Ideal.Quotient.eq_zero_iff_mem.mp hx
      rcases Submodule.mem_sup.mp hmem with ⟨u, huI, v, hvφ, huv⟩
      -- Lift `v ∈ span (range φ)` to `v' ∈ firstCoordIdeal q n` with `gr v' = v`!
      have hv_lift : ∃ v' ∈ firstCoordIdeal q n, gr v' = v := by
        refine Submodule.span_induction
          (p := fun y _ => ∃ v' ∈ firstCoordIdeal q n, gr v' = y)
          (fun _ hy => ?_) ⟨0, Ideal.zero_mem _, map_zero gr⟩
          (fun a b _ _ ⟨a', ha', hae⟩ ⟨b', hb', hbe⟩ =>
            ⟨a' + b', add_mem ha' hb', by rw [map_add, hae, hbe]⟩)
          (fun c a _ ⟨a', ha', hae⟩ => by
            rcases graphEval_surjective φ hφ c with ⟨c', rfl⟩
            exact ⟨c' * a', Ideal.mul_mem_left _ c' ha', by rw [map_mul, hae]; rfl⟩) hvφ
        rcases hy with ⟨j, rfl⟩
        exact ⟨coordGerm (Fin.castAdd n j), Ideal.subset_span ⟨j, rfl⟩, by
          rw [← firstEmbed_coordGerm, graphEval_comp_firstEmbed, tuplePullback_coordGerm]⟩
      rcases hv_lift with ⟨v', hv'W, hv'eq⟩
      have hxv : x - v' ∈ J := by
        change Ideal.Quotient.mk I (gr (x - v')) = 0
        rw [map_sub, hv'eq, ← huv, add_sub_cancel_right]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr huI
      have : x = (x - v') + v' := (sub_add_cancel x v').symm
      rw [this]; exact Submodule.add_mem_sup hxv hv'W
  have hπ0_surj : Function.Surjective π0 :=
    Ideal.Quotient.mk_surjective.comp (graphEval_surjective φ hφ)
  let e0 : (HolomorphicGerm (q + n) ⧸ (J ⊔ firstCoordIdeal q n)) ≃ₗ[ℂ]
      (HolomorphicGerm n ⧸ (I ⊔ Ideal.span (Set.range φ))) :=
    { (Ideal.quotEquivOfEq hker0).trans (RingHom.quotientKerEquivOfSurjective hπ0_surj) with
      map_smul' := fun c x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨y, rfl⟩
        change π0 (c • y) = c • π0 y; exact map_smul π0 c y }
  have hlenJ : Module.length ℂ (HolomorphicGerm (q + n) ⧸ (J ⊔ firstCoordIdeal q n)) < ⊤ := by
    rwa [LinearEquiv.length_eq e0]
  exact finite_of_surj_alg
    ((Ideal.Quotient.mk J).comp (firstEmbed q n).toRingHom)
    ((Ideal.Quotient.mk I).comp (tuplePullback φ hφ).toRingHom)
    (Ideal.Quotient.lift J π.toRingHom fun _ hx => hx)
    (RingHom.ext fun a => congrArg (Ideal.Quotient.mk I)
      (graphEval_comp_firstEmbed φ hφ a))
    (fun z => by rcases hπ_surj z with ⟨y, rfl⟩; exact ⟨Ideal.Quotient.mk J y, rfl⟩)
    (finite_over_firstEmbed n J hlenJ)

end MO304954Part3

namespace MO304954Part3

open Metric Filter Topology Complex Polynomial
open OMA.S_mo_304954 MO304954Part1 MO304954Part2

/-! ### 3. Generic Separable Fiber Counting over `HolomorphicGerm q` -/

/-- Helper: every finite set of elements in `HolomorphicGerm n` can be represented on a common
ball `ball (0 : Fin n → ℂ) r` with `0 < r ≤ r₀`. -/
lemma exists_common_ball_rep {n : ℕ} {ι : Type*} [Finite ι] (g : ι → HolomorphicGerm n)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (r : ℝ) (fg : ι → (Fin n → ℂ) → ℂ),
      0 < r ∧ r ≤ r₀ ∧
      (∀ i, DifferentiableOn ℂ (fg i) (ball 0 r) ∧
        (↑(fg i) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = (g i).1) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose fg rg hrg hfgd hfgeq using fun i => exists_ball_rep (g i)
  let r : ℝ := (Finset.univ : Finset ι).fold min r₀ rg
  have hr : 0 < r := by
    dsimp [r]; induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => exact hr₀
    | insert i s _ ih => simp [lt_min (hrg i) ih]
  have hr0 : r ≤ r₀ := by
    dsimp [r]; induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => exact le_rfl
    | insert i s _ ih => simp only [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
  have hri : ∀ i : ι, r ≤ rg i := by
    intro i; have hm := Finset.mem_univ i; dsimp [r]; revert hm
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert j s _ ih =>
      intro hm; simp only [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hm with rfl | hs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hs)
  exact ⟨r, fg, hr, hr0, fun i => ⟨(hfgd i).mono (ball_subset_ball (hri i)), hfgeq i⟩⟩

/-- Clear denominators of a polynomial `p : (FractionRing D)[X]` over a domain `D`:
find `s ∈ D \ {0}` and `P : D[X]` such that `P.map (algebraMap D (FractionRing D)) = C (algebraMap D _ s) * p`
and `P.natDegree ≤ p.natDegree` (with `P.coeff p.natDegree = s` when `p.Monic`). -/
lemma clear_denom_poly {D : Type*} [CommRing D] [IsDomain D] (p : (FractionRing D)[X]) :
    ∃ (s : D) (P : D[X]),
      s ≠ 0 ∧
      P.map (algebraMap D (FractionRing D)) = Polynomial.C (algebraMap D (FractionRing D) s) * p ∧
      (∀ d, (algebraMap D (FractionRing D)) (P.coeff d) =
        algebraMap D (FractionRing D) s * p.coeff d) ∧
      (p.Monic → P.coeff p.natDegree = s ∧ P.natDegree = p.natDegree) := by
  let K := FractionRing D
  obtain ⟨s, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors D)
    (fun j : Fin (p.natDegree + 1) => p.coeff j.1)
  have hs0 : (s : D) ≠ 0 := nonZeroDivisors.ne_zero s.2
  let P : D[X] := ∑ j : Fin (p.natDegree + 1),
    Polynomial.monomial j.1 (Classical.choose (ha j))
  have hcoeff : ∀ d : ℕ, algebraMap D K (P.coeff d) = algebraMap D K s.1 * p.coeff d := by
    intro d
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hd : d < p.natDegree + 1
    · have : (∑ j : Fin (p.natDegree + 1),
          if j.1 = d then Classical.choose (ha j) else 0) =
          Classical.choose (ha ⟨d, hd⟩) := by
        have hif : ∀ j : Fin (p.natDegree + 1),
            (if j.1 = d then Classical.choose (ha j) else 0) =
            (if j = ⟨d, hd⟩ then Classical.choose (ha j) else 0) := fun j => by
          by_cases h : j = ⟨d, hd⟩
          · subst h; simp
          · have : j.1 ≠ d := fun hv => h (Fin.ext hv)
            simp [h, this]
        simp_rw [hif]; simp
      rw [this, Classical.choose_spec (ha ⟨d, hd⟩), Algebra.smul_def]
    · have hgt : p.natDegree < d := by omega
      have h0 : (∑ j : Fin (p.natDegree + 1),
          if j.1 = d then Classical.choose (ha j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (by omega)
      rw [h0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  have hmap : P.map (algebraMap D K) = Polynomial.C (algebraMap D K s.1) * p := by
    ext d; rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hcoeff d]
  refine ⟨s.1, P, hs0, hmap, hcoeff, fun hmon => ?_⟩
  have hlead : P.coeff p.natDegree = s.1 := by
    apply IsFractionRing.injective D K
    rw [hcoeff p.natDegree, show p.coeff p.natDegree = 1 from hmon.leadingCoeff, mul_one]
  have hle : P.natDegree ≤ p.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
    apply IsFractionRing.injective D K
    rw [map_zero, hcoeff d, Polynomial.coeff_eq_zero_of_natDegree_lt hd, mul_zero]
  have hge : p.natDegree ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hlead.symm ▸ hs0)
  exact ⟨hlead, le_antisymm hle hge⟩

/-- Lift any polynomial `P : (R ⧸ Q)[X]` to `P̃ : R[X]` with `P̃.map (mk Q) = P` and
`∀ d > P.natDegree, P̃.coeff d = 0`. -/
noncomputable def liftQuotPoly {R : Type*} [CommRing R] (Q : Ideal R) (P : (R ⧸ Q)[X]) : R[X] :=
  ∑ j : Fin (P.natDegree + 1),
    Polynomial.monomial j.1 (Classical.choose (Ideal.Quotient.mk_surjective (P.coeff j.1)))

lemma liftQuotPoly_map {R : Type*} [CommRing R] (Q : Ideal R) (P : (R ⧸ Q)[X]) :
    (liftQuotPoly Q P).map (Ideal.Quotient.mk Q) = P := by
  ext d
  simp only [liftQuotPoly, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hd : d < P.natDegree + 1
  · have hsum : (∑ j : Fin (P.natDegree + 1),
        if j.1 = d then Classical.choose (Ideal.Quotient.mk_surjective (P.coeff j.1)) else 0) =
        Classical.choose (Ideal.Quotient.mk_surjective (P.coeff d)) := by
      have hif : ∀ j : Fin (P.natDegree + 1),
          (if j.1 = d then Classical.choose (Ideal.Quotient.mk_surjective (P.coeff j.1)) else 0) =
          (if j = ⟨d, hd⟩ then Classical.choose (Ideal.Quotient.mk_surjective (P.coeff j.1)) else 0) :=
        fun j => by
          by_cases h : j = ⟨d, hd⟩
          · subst h; simp
          · simp [h, show j.1 ≠ d from fun hv => h (Fin.ext hv)]
      simp_rw [hif]; simp
    rw [hsum, Classical.choose_spec (Ideal.Quotient.mk_surjective (P.coeff d))]
  · rw [Finset.sum_eq_zero fun j _ => if_neg (by omega), map_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

lemma liftQuotPoly_natDegree_le {R : Type*} [CommRing R] (Q : Ideal R) (P : (R ⧸ Q)[X]) :
    (liftQuotPoly Q P).natDegree ≤ P.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
  simp only [liftQuotPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

/-- A polynomial `q : ℂ[X]` satisfying `a * q + b * q.derivative = c` with `c ≠ 0` has
`q.natDegree` distinct roots in `ℂ`. -/
lemma card_roots_toFinset_of_bezout_deriv {q a b : ℂ[X]} {c : ℂ} (hc : c ≠ 0)
    (hbez : a * q + b * q.derivative = Polynomial.C c) :
    q.roots.toFinset.card = q.natDegree := by
  classical
  have hcop : IsCoprime q q.derivative :=
    ⟨Polynomial.C c⁻¹ * a, Polynomial.C c⁻¹ * b, by
      calc Polynomial.C c⁻¹ * a * q + Polynomial.C c⁻¹ * b * q.derivative
          = Polynomial.C c⁻¹ * (a * q + b * q.derivative) := by ring
        _ = Polynomial.C c⁻¹ * Polynomial.C c := by rw [hbez]
        _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]⟩
  have hsep : q.Separable := hcop
  have hnodup : q.roots.Nodup := Polynomial.nodup_roots hsep
  rw [Multiset.toFinset_card_of_nodup hnodup]
  exact (IsAlgClosed.splits q).natDegree_eq_card_roots.symm

/-- Convert any `M : (HolomorphicGerm n)[X]` and `x : Fin n → ℂ` via the ring hom
`evalAt : HolomorphicGerm n →+* ℂ` on the subring of germs represented on `ball 0 r`! -/
def BallHolomorphic (n : ℕ) (r : ℝ) : Subring ((Fin n → ℂ) → ℂ) where
  carrier := {f | DifferentiableOn ℂ f (ball 0 r)}
  mul_mem' hf hg := hf.mul hg
  one_mem' := differentiableOn_const 1
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiableOn_const 0
  neg_mem' hf := hf.neg

def ballEvalRingHom {n : ℕ} {r : ℝ} (x : Fin n → ℂ) : BallHolomorphic n r →+* ℂ where
  toFun f := f.1 x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def ballToGermRingHom {n : ℕ} {r : ℝ} (hr : 0 < r) :
    BallHolomorphic n r →+* HolomorphicGerm n where
  toFun f := mkGerm f.1 isOpen_ball (mem_ball_self hr) f.2
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

lemma ballToGermRingHom_val {m : ℕ} {r : ℝ} (hr : 0 < r) (h : BallHolomorphic m r) :
    (ballToGermRingHom hr h).1 = (↑h.1 : Filter.Germ (nhds (0 : Fin m → ℂ)) ℂ) := rfl

lemma coordGerm_val {m : ℕ} (k : Fin m) :
    (coordGerm k).1 = (↑(fun u : Fin m → ℂ => u k) : Filter.Germ (nhds (0 : Fin m → ℂ)) ℂ) := rfl

lemma mkGerm'_val {m : ℕ} (g : (Fin m → ℂ) → ℂ) {U : Set (Fin m → ℂ)}
    (hUo : IsOpen U) (hU0 : (0 : Fin m → ℂ) ∈ U) (hg : DifferentiableOn ℂ g U) :
    (mkGerm g hUo hU0 hg).1 = (↑g : Filter.Germ (nhds (0 : Fin m → ℂ)) ℂ) := rfl

lemma exists_common_ball_lift_polys {n : ℕ} {ι : Type*} [Finite ι]
    (M : ι → (HolomorphicGerm n)[X]) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (r : ℝ) (hr : 0 < r) (_ : r ≤ r₀) (M' : ι → (BallHolomorphic n r)[X]),
      ∀ i, (M' i).map (ballToGermRingHom hr) = M i ∧ (M' i).natDegree = (M i).natDegree := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let Idx := Σ i : ι, Fin ((M i).natDegree + 1)
  obtain ⟨r, fc, hr, hr0, hfc⟩ :=
    exists_common_ball_rep (fun p : Idx => (M p.1).coeff p.2.1) hr₀
  let M' : ι → (BallHolomorphic n r)[X] := fun i =>
    ∑ j : Fin ((M i).natDegree + 1),
      Polynomial.monomial j.1 ⟨fc ⟨i, j⟩, (hfc ⟨i, j⟩).1⟩
  refine ⟨r, hr, hr0, M', fun i => ?_⟩
  have hmap : (M' i).map (ballToGermRingHom hr) = M i := by
    ext d
    simp only [M', Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hd : d < (M i).natDegree + 1
    · have hif : ∀ j : Fin ((M i).natDegree + 1),
          (if j.1 = d then (⟨fc ⟨i, j⟩, (hfc ⟨i, j⟩).1⟩ : BallHolomorphic n r) else 0) =
          (if j = ⟨d, hd⟩ then ⟨fc ⟨i, j⟩, (hfc ⟨i, j⟩).1⟩ else 0) := fun j => by
        by_cases h : j = ⟨d, hd⟩
        · subst h; simp
        · simp [h, show j.1 ≠ d from fun hv => h (Fin.ext hv)]
      simp_rw [hif]; simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact (hfc ⟨i, ⟨d, hd⟩⟩).2
    · rw [Finset.sum_eq_zero fun j _ => if_neg (by omega), map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨hmap, le_antisymm ?_ ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
    simp only [M', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  · rw [← hmap]; exact Polynomial.natDegree_map_le

/-- Degree `[Frac(𝒪_{q+m} ⧸ P) : Frac(𝒪_q)]` for a prime `P` disjoint from `firstEmbed q m (𝒪_q \ {0})`. -/
lemma finrank_over_domain_pos {A R : Type*} [CommRing A] [IsDomain A] [CommRing R]
    (f : A →+* R) (P : Ideal R) (hPp : P.IsPrime) (hdisj : ∀ a : A, a ≠ 0 → f a ∉ P)
    (hfin : letI : Algebra A (R ⧸ P) := ((Ideal.Quotient.mk P).comp f).toAlgebra
            Module.Finite A (R ⧸ P))
    (hnorm : ∀ D : R, D ∉ P → ∃ (ψ : A) (y : R), ψ ≠ 0 ∧ f ψ + D * y ∈ P) :
    0 < finrank_over_domain f P hPp hdisj := by
  classical
  have : P.IsPrime := hPp
  let _ : Algebra A R := f.toAlgebra
  let _ : Algebra A (R ⧸ P) := ((Ideal.Quotient.mk P).comp f).toAlgebra
  have : Module.Finite A (R ⧸ P) := hfin
  let K := FractionRing A
  let FP := FractionRing (R ⧸ P)
  let _ : Algebra K FP := (residueFieldAlgOfDisjoint A R P hdisj).toAlgebra
  have hcompat : ∀ a : A, algebraMap K FP (algebraMap A K a) =
      algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P (f a)) := fun a => by
    change residueFieldAlgOfDisjoint A R P hdisj (algebraMap A K a) = _
    exact IsLocalization.lift_eq (M := nonZeroDivisors A) _ a
  obtain ⟨Sgen, hSgen⟩ := hfin.fg_top
  have : FiniteDimensional K FP := Module.Finite.of_fg_top
    ⟨Sgen.image (algebraMap (R ⧸ P) FP), eq_top_iff.mpr fun x _ => by
      obtain ⟨⟨u, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ P)) x
      rcases Ideal.Quotient.mk_surjective s.1 with ⟨ds, hds⟩
      have hdsP : ds ∉ P := fun hm => nonZeroDivisors.ne_zero s.2
        (hds ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      obtain ⟨ψ, y, hψ0, hny⟩ := hnorm ds hdsP
      have hψK : algebraMap A K ψ ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective A K)
          (mem_nonZeroDivisors_of_ne_zero hψ0)
      have hxeq : x = (-(algebraMap A K ψ)⁻¹) • algebraMap (R ⧸ P) FP (u * Ideal.Quotient.mk P y) := by
        have hs_nz : algebraMap (R ⧸ P) FP s.1 ≠ 0 :=
          map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ FP) s.2
        apply mul_right_cancel₀ hs_nz
        have hprod : algebraMap (R ⧸ P) FP (u * Ideal.Quotient.mk P y) * algebraMap (R ⧸ P) FP s.1 =
            -(algebraMap (R ⧸ P) FP u * algebraMap K FP (algebraMap A K ψ)) := by
          rw [← map_mul, mul_assoc, ← hds, ← map_mul (Ideal.Quotient.mk P),
            show Ideal.Quotient.mk P (y * ds) = -Ideal.Quotient.mk P (f ψ) from
              eq_neg_of_add_eq_zero_right (by rw [mul_comm]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hny),
            mul_neg, map_neg, map_mul]
          congr 2
          exact (hcompat ψ).symm
        rw [hxs, Algebra.smul_def, mul_assoc, hprod, map_neg, map_inv₀]
        have hψF : algebraMap K FP (algebraMap A K ψ) ≠ 0 := (map_ne_zero (algebraMap K FP)).mpr hψK
        rw [mul_neg, neg_mul, neg_neg, mul_comm (algebraMap (R ⧸ P) FP u), ← mul_assoc,
          inv_mul_cancel₀ hψF, one_mul]
      rw [hxeq]; refine Submodule.smul_mem _ _ ?_
      have hmem : u * Ideal.Quotient.mk P y ∈ Submodule.span A (Sgen : Set (R ⧸ P)) :=
        hSgen ▸ Submodule.mem_top
      rw [Finsupp.mem_span_iff_linearCombination] at hmem; rcases hmem with ⟨c, hc⟩
      rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun v _ => ?_
      have hsm : algebraMap (R ⧸ P) FP (c v • v.1) =
          (algebraMap A K (c v)) • algebraMap (R ⧸ P) FP v.1 := by
        change algebraMap (R ⧸ P) FP (Ideal.Quotient.mk P (f (c v)) * v.1) = _
        rw [map_mul, Algebra.smul_def, hcompat (c v)]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ v.2))⟩
  exact Module.finrank_pos

noncomputable def primeDeg {q m : ℕ} (P : Ideal (HolomorphicGerm (q + m)))
    (hPp : P.IsPrime)
    (hdisj : ∀ a : HolomorphicGerm q, a ≠ 0 → firstEmbed q m a ∉ P) : ℕ :=
  finrank_over_domain (firstEmbed q m).toRingHom P hPp hdisj

/-- Split `z : Fin (q + m) → ℂ` into `Fin.addCases w y` with `w : Fin q → ℂ`, `y : Fin m → ℂ`. -/
lemma addCases_mem_ball {q m : ℕ} {w : Fin q → ℂ} {y : Fin m → ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ ball (0 : Fin q → ℂ) r) (hy : y ∈ ball (0 : Fin m → ℂ) r) :
    (Fin.addCases w y : Fin (q + m) → ℂ) ∈ ball 0 r := by
  rw [mem_ball_zero_iff] at hw hy ⊢
  rw [pi_norm_lt_iff hr]; intro k
  refine Fin.addCases (fun j => by simpa using (norm_le_pi_norm w j).trans_lt hw)
    (fun i => by simpa using (norm_le_pi_norm y i).trans_lt hy) k

/-- Norm down `D ∈ 𝒪_{q+m} \ Q` to a nonzero `ψ ∈ 𝒪_q \ {0}` with `firstEmbed q m ψ + D * y ∈ Q`,
assuming `Q` is prime, disjoint from `firstEmbed q m (𝒪_q \ {0})`, and `𝒪_{q+m} ⧸ Q` is finite over `𝒪_q`. -/
lemma norm_down_to_base {q m : ℕ} (Q : Ideal (HolomorphicGerm (q + m)))
    (hQp : Q.IsPrime)
    (_hdisj : ∀ a : HolomorphicGerm q, a ≠ 0 → firstEmbed q m a ∉ Q)
    (hfin : letI : Algebra (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ Q) :=
              ((Ideal.Quotient.mk Q).comp (firstEmbed q m).toRingHom).toAlgebra
            Module.Finite (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ Q))
    {D : HolomorphicGerm (q + m)} (hDQ : D ∉ Q) :
    ∃ (ψ : HolomorphicGerm q) (y : HolomorphicGerm (q + m)),
      ψ ≠ 0 ∧ firstEmbed q m ψ + D * y ∈ Q := by
  have : Q.IsPrime := hQp
  let _ : Algebra (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ Q) :=
    ((Ideal.Quotient.mk Q).comp (firstEmbed q m).toRingHom).toAlgebra
  have : Module.Finite (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ Q) := hfin
  have hint : IsIntegral (HolomorphicGerm q) (Ideal.Quotient.mk Q D) :=
    Algebra.IsIntegral.isIntegral _
  rcases hint with ⟨p, hpmon, hp0⟩
  -- Pick a polynomial of minimal degree among nonzero `p : (𝒪_q)[X]` with `eval₂ _ (mk Q D) p = 0`!
  have hex : ∃ n : ℕ, ∃ r : (HolomorphicGerm q)[X],
      r ≠ 0 ∧ r.natDegree = n ∧ Polynomial.aeval (Ideal.Quotient.mk Q D) r = 0 :=
    ⟨p.natDegree, p, hpmon.ne_zero, rfl, hp0⟩
  classical
  let n₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨r, hr0, hrdeg, hrev⟩
  have hc0 : r.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ r := Polynomial.X_dvd_iff.mpr h0
    rcases hdvd with ⟨r₁, hr₁⟩
    have hr₁0 : r₁ ≠ 0 := fun h => hr0 (by simp [hr₁, h])
    have hD0 : (Ideal.Quotient.mk Q D) ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    have hr₁ev : Polynomial.aeval (Ideal.Quotient.mk Q D) r₁ = 0 := by
      rw [hr₁, map_mul, Polynomial.aeval_X] at hrev
      exact (mul_eq_zero.mp hrev).resolve_left hD0
    have hlt : r₁.natDegree < n₀ := by
      have := Polynomial.natDegree_X_mul hr₁0
      rw [← hr₁, hrdeg] at this; omega
    exact Nat.find_min hex hlt ⟨r₁, hr₁0, rfl, hr₁ev⟩
  -- Write `r = C (r.coeff 0) + X * r₁`!
  let r₁ : (HolomorphicGerm q)[X] := r.divX
  have hr_eq : r = Polynomial.X * r₁ + Polynomial.C (r.coeff 0) := (Polynomial.X_mul_divX_add r).symm
  let yq : HolomorphicGerm (q + m) ⧸ Q :=
    Polynomial.eval₂ ((Ideal.Quotient.mk Q).comp (firstEmbed q m).toRingHom) (Ideal.Quotient.mk Q D) r₁
  rcases Ideal.Quotient.mk_surjective yq with ⟨y, hy⟩
  refine ⟨r.coeff 0, y, hc0, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, hy]
  have hrev' : Polynomial.eval₂ ((Ideal.Quotient.mk Q).comp (firstEmbed q m).toRingHom)
      (Ideal.Quotient.mk Q D) r = 0 := hrev
  have hrev'' := (congrArg (Polynomial.eval₂ ((Ideal.Quotient.mk Q).comp (firstEmbed q m).toRingHom) (Ideal.Quotient.mk Q D)) hr_eq).symm.trans hrev'
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hrev''
  exact (add_comm _ _).trans hrev''

/-- Reindex `Fin.addCases w (Fin.snoc z' ζ)` as `Fin.snoc (Fin.addCases w z') ζ`. -/
lemma addCases_snoc_eq {q m : ℕ} (w : Fin q → ℂ) (z' : Fin m → ℂ) (ζ : ℂ) :
    (Fin.addCases w (Fin.snoc z' ζ : Fin (m + 1) → ℂ) : Fin (q + (m + 1)) → ℂ) =
    (Fin.snoc (Fin.addCases w z' : Fin (q + m) → ℂ) ζ : Fin ((q + m) + 1) → ℂ) := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · have hlast : (Fin.last (q + m) : Fin (q + (m + 1))) = Fin.natAdd q (Fin.last m) :=
      Fin.ext (by simp)
    change (Fin.addCases w (Fin.snoc z' ζ) : Fin (q + (m + 1)) → ℂ) (Fin.last (q + m)) =
      (Fin.snoc (Fin.addCases w z') ζ : Fin ((q + m) + 1) → ℂ) (Fin.last (q + m))
    rw [Fin.snoc_last, hlast]; exact (Fin.addCases_right (Fin.last m)).trans (Fin.snoc_last _ _)
  · intro i
    simp only [Fin.snoc_castSucc]
    by_cases hi : i.1 < q
    · let j : Fin q := ⟨i.1, hi⟩
      have h1 : (i.castSucc : Fin (q + (m + 1))) = Fin.castAdd (m + 1) j := Fin.ext rfl
      have h2 : i = Fin.castAdd m j := Fin.ext rfl
      rw [h1, h2, Fin.addCases_left, Fin.addCases_left]
    · let j : Fin m := ⟨i.1 - q, by have hi2 : i.1 < q + m := i.2; omega⟩
      have h1 : (i.castSucc : Fin (q + (m + 1))) = Fin.natAdd q j.castSucc :=
        Fin.ext (by simp [j]; omega)
      have h2 : i = Fin.natAdd q j := Fin.ext (by simp [j]; omega)
      rw [h1, h2, Fin.addCases_right, Fin.addCases_right, Fin.snoc_castSucc]

/-- **Generic Separable Fiber Lower Bound**:
for any finite set `S` of proper prime ideals `P` of `𝒪_{q+m}` disjoint from `firstEmbed q m (𝒪_q \ {0})`
with `𝒪_{q+m} ⧸ P` finite over `𝒪_q`, any finite sets of holomorphic functions `gen P` on `ball 0 r`
whose germs lie in `P`, and any nonzero holomorphic germ `Φ` on `ball 0 δ` (`0 < δ ≤ r`), there exist
`w ∈ ball 0 δ` with `Φ w ≠ 0` and pairwise disjoint finsets `Z P ⊆ ball (0 : Fin m → ℂ) r` (`P ∈ S`)
with `(Z P).card = primeDeg P` and `∀ z ∈ Z P, ∀ h ∈ gen P, h (Fin.addCases w z) = 0`. -/
lemma exists_cleared_minpoly_gen {O A B : Type}
    [CommRing O] [IsDomain O] [Algebra ℂ O]
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (fOA : O →ₐ[ℂ] A) (fOB : O →ₐ[ℂ] B) (ι : A →ₐ[ℂ] B)
    (hcomp_O : ∀ a : O, ι (fOA a) = fOB a) (zlast : B)
    (P : Ideal B) (hPp : P.IsPrime)
    (hdisjP : ∀ a : O, a ≠ 0 → fOB a ∉ P)
    (hQp : (P.comap ι.toRingHom).IsPrime)
    (hproj_disjP : ∀ a : O, a ≠ 0 → fOA a ∉ P.comap ι.toRingHom)
    (kW : ℕ) (aW : Fin kW → A)
    (hWP_mem : zlast ^ kW + ∑ j : Fin kW, ι (aW j) * zlast ^ (j : ℕ) ∈ P)
    (hdiv_fn : ∀ g : B, ∃ (qg : B) (rg : Fin kW → A),
      g = (zlast ^ kW + ∑ j : Fin kW, ι (aW j) * zlast ^ (j : ℕ)) * qg +
        ∑ j : Fin kW, ι (rg j) * zlast ^ (j : ℕ)) :
    let Q : Ideal A := P.comap ι.toRingHom
    let WP : A[X] := Polynomial.X ^ kW + ∑ j : Fin kW, Polynomial.monomial (j : ℕ) (aW j)
    letI : Algebra O A := fOA.toRingHom.toAlgebra
    letI : Algebra O B := fOB.toRingHom.toAlgebra
    letI : Algebra (FractionRing O) (FractionRing (A ⧸ Q)) :=
      (residueFieldAlgOfDisjoint O A Q hproj_disjP).toAlgebra
    letI : Algebra (FractionRing O) (FractionRing (B ⧸ P)) :=
      (residueFieldAlgOfDisjoint O B P hdisjP).toAlgebra
    ∃ (e : ℕ) (M Asep Bsep U : A[X]) (d cSep cW : A),
      d ∉ Q ∧ cSep ∉ Q ∧ cW ∉ Q ∧
      M.natDegree = e ∧ M.coeff e = d ∧
      Module.finrank (FractionRing O) (FractionRing (B ⧸ P)) =
        Module.finrank (FractionRing O) (FractionRing (A ⧸ Q)) * e ∧
      Irreducible ((M.map (Ideal.Quotient.mk Q)).map
        (algebraMap (A ⧸ Q) (FractionRing (A ⧸ Q)))) ∧
      (∀ t, (Asep * M + Bsep * M.derivative - Polynomial.C cSep).coeff t ∈ Q) ∧
      (∀ t, (Polynomial.C cW * WP - M * U).coeff t ∈ Q) ∧
      (∀ H : A[X], Polynomial.eval₂ ι.toRingHom zlast H ∈ P ↔
        (∃ (V : A[X]) (cH : A), cH ∉ Q ∧
          ∀ t, (Polynomial.C cH * H - M * V).coeff t ∈ Q)) := by
  classical
  let K := FractionRing O
  let Q : Ideal A := P.comap ι.toRingHom
  let WP : A[X] := Polynomial.X ^ kW + ∑ j : Fin kW, Polynomial.monomial (j : ℕ) (aW j)
  have hWP_eval : Polynomial.eval₂ ι.toRingHom zlast WP =
      zlast ^ kW + ∑ j : Fin kW, ι (aW j) * zlast ^ (j : ℕ) := by
    simp [WP, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_monomial]
  have hPp_inst : P.IsPrime := hPp
  have hQp_inst : Q.IsPrime := hQp
  have : IsDomain (A ⧸ Q) := Ideal.Quotient.isDomain Q
  have : IsDomain (B ⧸ P) := Ideal.Quotient.isDomain P
  let LQ := FractionRing (A ⧸ Q)
  let FP := FractionRing (B ⧸ P)
  let iAB : (A ⧸ Q) →+* (B ⧸ P) :=
    Ideal.Quotient.lift Q ((Ideal.Quotient.mk P).comp ι.toRingHom)
      fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hiAB_inj : Function.Injective iAB := fun x y hxy => by
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
    have hxy' : Ideal.Quotient.mk P (ι a) = Ideal.Quotient.mk P (ι b) := hxy
    have hsub : ι (a - b) ∈ P := by rw [map_sub]; exact Ideal.Quotient.eq.mp hxy'
    exact Ideal.Quotient.eq.mpr hsub
  let fLQFP : LQ →+* FP :=
    IsLocalization.lift (M := nonZeroDivisors (A ⧸ Q))
      (g := (algebraMap (B ⧸ P) FP).comp iAB) fun y : nonZeroDivisors (A ⧸ Q) =>
      isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors (algebraMap (B ⧸ P) FP)
        (IsFractionRing.injective (B ⧸ P) FP)
        (mem_nonZeroDivisors_of_ne_zero (fun h0 => nonZeroDivisors.ne_zero y.2
          (hiAB_inj (h0.trans (map_zero iAB).symm)))))
  let _ : Algebra LQ FP := fLQFP.toAlgebra
  -- Characteristic zero on `LQ` (since `ℂ ↪ A ⧸ Q ↪ LQ` because `Q` is a proper ideal!)
  have hchar0 : CharZero LQ :=
    ⟨fun a b hab => by
      let fC : ℂ →+* LQ :=
        (algebraMap (A ⧸ Q) LQ).comp ((Ideal.Quotient.mk Q).comp (algebraMap ℂ A))
      have hC : fC (a : ℂ) = fC (b : ℂ) := by rw [map_natCast, map_natCast]; exact hab
      exact Nat.cast_injective (R := ℂ) (fC.injective hC)⟩
  let ζ : FP := algebraMap (B ⧸ P) FP (Ideal.Quotient.mk P zlast)
  -- Helper: for any `H : A[X]`, `Polynomial.aeval ζ ((H.map (mk Q)).map (algebraMap _ LQ)) = algebraMap _ FP (mk P (eval₂ ι zlast H))`!
  have haeval_H : ∀ H : A[X],
      Polynomial.aeval ζ ((H.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)) =
        algebraMap (B ⧸ P) FP (Ideal.Quotient.mk P
          (Polynomial.eval₂ ι.toRingHom zlast H)) := by
    intro H
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map]
    have hcomp : ((algebraMap LQ FP).comp (algebraMap (A ⧸ Q) LQ)).comp (Ideal.Quotient.mk Q) =
        (algebraMap (B ⧸ P) FP).comp ((Ideal.Quotient.mk P).comp ι.toRingHom) := by
      ext a
      change fLQFP (algebraMap (A ⧸ Q) LQ (Ideal.Quotient.mk Q a)) = _
      exact IsLocalization.lift_eq (M := nonZeroDivisors (A ⧸ Q)) _ _
    rw [hcomp]
    exact (Polynomial.hom_eval₂ H ι.toRingHom
      ((algebraMap (B ⧸ P) FP).comp (Ideal.Quotient.mk P)) zlast).symm
  -- `ζ` is integral over `LQ` (killed by the monic polynomial `WP`)!
  let wLQ : LQ[X] := ((WP).map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)
  have hwLQ_mon : wLQ.Monic := by
    have hWP_mon : (WP).Monic := by
      refine Polynomial.monic_X_pow_add ?_
      exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe (kW))).mpr fun j _ =>
          (Polynomial.degree_monomial_le (j : ℕ) (aW j)).trans_lt
            (WithBot.coe_lt_coe.mpr j.2))
    exact (hWP_mon.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)
  have hWP_P : Polynomial.eval₂ ι.toRingHom zlast WP ∈ P := by
    rw [hWP_eval]; exact hWP_mem
  have hwLQ_0 : Polynomial.aeval ζ wLQ = 0 := by
    rw [haeval_H WP, (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hWP_P, map_zero]
  have hζ_int : IsIntegral LQ ζ := ⟨wLQ, hwLQ_mon, hwLQ_0⟩
  -- `IntermediateField.adjoin LQ {ζ} = ⊤`!
  have hadj_top : IntermediateField.adjoin LQ ({ζ} : Set FP) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨⟨u, s⟩, hys⟩ := IsLocalization.surj (nonZeroDivisors (B ⧸ P)) y
    have hmem_B : ∀ v : B ⧸ P,
        algebraMap (B ⧸ P) FP v ∈ IntermediateField.adjoin LQ ({ζ} : Set FP) := by
      intro v; rcases Ideal.Quotient.mk_surjective v with ⟨g, rfl⟩
      obtain ⟨qg, rg, hdiv⟩ := hdiv_fn g
      have hWmul0 : Ideal.Quotient.mk P
          ((zlast ^ kW + ∑ j : Fin kW, ι (aW j) * zlast ^ (j : ℕ)) * qg) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr (Ideal.mul_mem_right qg P hWP_mem)
      have hgv : Ideal.Quotient.mk P g =
          ∑ j : Fin kW, Ideal.Quotient.mk P (ι (rg j)) * (Ideal.Quotient.mk P zlast) ^ (j : ℕ) := by
        have hdiv' : g = (zlast ^ kW + ∑ j : Fin kW, ι (aW j) * zlast ^ (j : ℕ)) * qg +
          ∑ j : Fin kW, ι (rg j) * zlast ^ (j : ℕ) := hdiv
        rw [hdiv', map_add (Ideal.Quotient.mk P), hWmul0, zero_add, map_sum (Ideal.Quotient.mk P)]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_mul (Ideal.Quotient.mk P), map_pow (Ideal.Quotient.mk P)]
      rw [hgv, map_sum (algebraMap (B ⧸ P) FP)]
      refine sum_mem fun j _ => ?_
      rw [map_mul (algebraMap (B ⧸ P) FP), map_pow (algebraMap (B ⧸ P) FP)]
      have hcoef : algebraMap (B ⧸ P) FP (Ideal.Quotient.mk P (ι (rg j))) =
          fLQFP (algebraMap (A ⧸ Q) LQ (Ideal.Quotient.mk Q (rg j))) :=
        (IsLocalization.lift_eq (M := nonZeroDivisors (A ⧸ Q))
          (g := (algebraMap (B ⧸ P) FP).comp iAB) _ (Ideal.Quotient.mk Q (rg j))).symm
      rw [hcoef]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (IntermediateField.mem_adjoin_simple_self LQ ζ) (j : ℕ))
    have hs_nz : algebraMap (B ⧸ P) FP s.1 ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ FP) s.2
    have hy_eq : y = algebraMap (B ⧸ P) FP u * (algebraMap (B ⧸ P) FP s.1)⁻¹ :=
      (eq_div_iff hs_nz).mpr hys
    rw [hy_eq]; exact mul_mem (hmem_B u) (inv_mem (hmem_B s.1))
  let μ : LQ[X] := minpoly LQ ζ
  have hμ_mon : μ.Monic := minpoly.monic hζ_int
  have hμ_irr : Irreducible μ := minpoly.irreducible hζ_int
  have hμ_sep : μ.Separable := hμ_irr.separable
  let e : ℕ := μ.natDegree
  -- Tower law: `primeDeg P = primeDeg Q * e`!
  have hdeg_tower :
      letI : Algebra O A := fOA.toRingHom.toAlgebra
      letI : Algebra O B := fOB.toRingHom.toAlgebra
      letI : Algebra K LQ := (residueFieldAlgOfDisjoint O A Q hproj_disjP).toAlgebra
      letI : Algebra K FP := (residueFieldAlgOfDisjoint O B P hdisjP).toAlgebra
      Module.finrank K FP = Module.finrank K LQ * e := by
    let _ : Algebra O A := fOA.toRingHom.toAlgebra
    let _ : Algebra O B := fOB.toRingHom.toAlgebra
    let _ : Algebra K LQ :=
      (residueFieldAlgOfDisjoint O A Q (hproj_disjP)).toAlgebra
    let _ : Algebra K FP :=
      (residueFieldAlgOfDisjoint O B P (hdisjP)).toAlgebra
    have : IsScalarTower K LQ FP := IsScalarTower.of_algebraMap_eq fun c => by
      have heq : fLQFP.comp (algebraMap K LQ) = algebraMap K FP := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors O)
        ext a
        change fLQFP (residueFieldAlgOfDisjoint O A Q (hproj_disjP) (algebraMap O K a)) =
          residueFieldAlgOfDisjoint O B P (hdisjP) (algebraMap O K a)
        dsimp only [residueFieldAlgOfDisjoint]
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
        change fLQFP (algebraMap (A ⧸ Q) LQ (Ideal.Quotient.mk Q (fOA a))) = _
        rw [IsLocalization.lift_eq]
        change algebraMap (B ⧸ P) FP (Ideal.Quotient.mk P (ι (fOA a))) = _
        rw [hcomp_O a]; rfl
      exact (RingHom.congr_fun heq c).symm
    have hfin_e : Module.finrank LQ FP = e := by
      have h1 := IntermediateField.adjoin.finrank hζ_int
      have h2 : Module.finrank LQ (IntermediateField.adjoin LQ ({ζ} : Set FP)) =
          Module.finrank LQ FP :=
        (IntermediateField.equivOfEq hadj_top).toLinearEquiv.finrank_eq.trans
          (IntermediateField.topEquiv (F := LQ) (E := FP)).toLinearEquiv.finrank_eq
      exact h2.symm.trans h1
    change Module.finrank K FP = Module.finrank K LQ * e
    rw [← hfin_e, (Module.finrank_mul_finrank K LQ FP).symm]
  -- Clear denominators of `μ` into `(A ⧸ Q)[X]` and lift to `A[X]`!
  obtain ⟨sq, Mq, hsq0, hMq_map, _, hMq_mon⟩ := clear_denom_poly μ
  rcases hMq_mon hμ_mon with ⟨hMq_lead, hMq_deg⟩
  rcases Ideal.Quotient.mk_surjective sq with ⟨d0, hd0⟩
  let M0 : A[X] := liftQuotPoly Q Mq
  -- Adjust top coeff so `M.coeff e = d0` and `M.natDegree = e` with `M.map (mk Q) = Mq`!
  have hd0Q : d0 ∉ Q := fun hm => hsq0 (hd0 ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  let M : A[X] := M0 + Polynomial.monomial e (d0 - M0.coeff e)
  have hM_map : M.map (Ideal.Quotient.mk Q) = Mq := by
    rw [Polynomial.map_add, liftQuotPoly_map, Polynomial.map_monomial]
    have : Ideal.Quotient.mk Q (d0 - M0.coeff e) = 0 := by
      rw [map_sub, hd0, ← Polynomial.coeff_map, liftQuotPoly_map, hMq_lead, sub_self]
    rw [this, Polynomial.monomial_zero_right, add_zero]
  have hM_lead : M.coeff e = d0 := by simp [M]
  have hM_deg : M.natDegree = e := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => ?_
      have h1 : M0.coeff t = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        ((liftQuotPoly_natDegree_le Q Mq).trans_lt (hMq_deg.symm ▸ ht))
      dsimp only [M]; rw [Polynomial.coeff_add, h1, zero_add, Polynomial.coeff_monomial,
        if_neg (by omega)]
    · exact Polynomial.le_natDegree_of_ne_zero (fun h0 => hd0Q (by rw [← hM_lead, h0]; exact Ideal.zero_mem Q))
  -- Helper to clear any divisibility `μ ∣ H_LQ` for `H : A[X]`!
  have hclear_dvd : ∀ H : A[X],
      μ ∣ ((H.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)) →
      ∃ (V : A[X]) (cH : A), cH ∉ Q ∧
        ∀ t, (Polynomial.C cH * H - M * V).coeff t ∈ Q := by
    intro H ⟨u, hu⟩
    obtain ⟨su, Uq, hsu0, hUq_map, _, _⟩ := clear_denom_poly u
    rcases Ideal.Quotient.mk_surjective (sq * su) with ⟨cH, hcH⟩
    have hcHQ : cH ∉ Q := fun hm =>
      mul_ne_zero hsq0 hsu0 (hcH ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    let V : A[X] := liftQuotPoly Q Uq
    refine ⟨V, cH, hcHQ, fun t => ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map]
    suffices hpoly : (Polynomial.C cH * H - M * V).map (Ideal.Quotient.mk Q) = 0 by
      rw [hpoly, Polynomial.coeff_zero]
    apply Polynomial.map_injective (algebraMap (A ⧸ Q) LQ) (IsFractionRing.injective _ LQ)
    have hV_map : V.map (Ideal.Quotient.mk Q) = Uq := liftQuotPoly_map Q Uq
    simp only [Polynomial.map_zero, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      hcH, hM_map, hV_map, map_mul, hu]
    rw [hMq_map, hUq_map]; ring
  -- Separable Bézout `Asep * M + Bsep * M' ≡ C cSep (mod Q)`!
  rcases hμ_sep with ⟨aL, bL, habL⟩
  obtain ⟨sa, Aq, hsa0, hAq_map, _, _⟩ := clear_denom_poly aL
  obtain ⟨sb, Bq, hsb0, hBq_map, _, _⟩ := clear_denom_poly bL
  let Asep : A[X] := liftQuotPoly Q (Polynomial.C sb * Aq)
  let Bsep : A[X] := liftQuotPoly Q (Polynomial.C sa * Bq)
  rcases Ideal.Quotient.mk_surjective (sa * sb * sq) with ⟨cSep, hcSep⟩
  have hcSepQ : cSep ∉ Q := fun hm =>
    mul_ne_zero (mul_ne_zero hsa0 hsb0) hsq0 (hcSep ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have hsep_mod : ∀ t, (Asep * M + Bsep * M.derivative - Polynomial.C cSep).coeff t ∈ Q := by
    intro t; rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map]
    suffices hp : (Asep * M + Bsep * M.derivative - Polynomial.C cSep).map (Ideal.Quotient.mk Q) = 0 by
      rw [hp, Polynomial.coeff_zero]
    apply Polynomial.map_injective (algebraMap (A ⧸ Q) LQ) (IsFractionRing.injective _ LQ)
    have hder : (M.derivative.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ) =
        Polynomial.C (algebraMap (A ⧸ Q) LQ sq) * μ.derivative := by
      rw [← Polynomial.derivative_map, hM_map, ← Polynomial.derivative_map, hMq_map,
        Polynomial.derivative_C_mul]
    have hAs_map : Asep.map (Ideal.Quotient.mk Q) = Polynomial.C sb * Aq :=
      liftQuotPoly_map Q _
    have hBs_map : Bsep.map (Ideal.Quotient.mk Q) = Polynomial.C sa * Bq :=
      liftQuotPoly_map Q _
    simp only [Polynomial.map_zero, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, hAs_map, hBs_map, hM_map, hder, hcSep, map_mul]
    rw [hMq_map, hAq_map, hBq_map]
    have hkey :
        Polynomial.C (algebraMap (A ⧸ Q) LQ sb) * (Polynomial.C (algebraMap (A ⧸ Q) LQ sa) * aL) *
            (Polynomial.C (algebraMap (A ⧸ Q) LQ sq) * μ) +
          Polynomial.C (algebraMap (A ⧸ Q) LQ sa) * (Polynomial.C (algebraMap (A ⧸ Q) LQ sb) * bL) *
            (Polynomial.C (algebraMap (A ⧸ Q) LQ sq) * μ.derivative) -
          Polynomial.C (algebraMap (A ⧸ Q) LQ sa) * Polynomial.C (algebraMap (A ⧸ Q) LQ sb) *
            Polynomial.C (algebraMap (A ⧸ Q) LQ sq)
        = Polynomial.C (algebraMap (A ⧸ Q) LQ sa) * Polynomial.C (algebraMap (A ⧸ Q) LQ sb) *
            Polynomial.C (algebraMap (A ⧸ Q) LQ sq) * (aL * μ + bL * μ.derivative - 1) := by ring
    rw [hkey, habL, sub_self, mul_zero]
  -- Divisibility of `WP` and general characterization!
  obtain ⟨U, cW, hcWQ, hW_mod⟩ := hclear_dvd (WP) (minpoly.dvd LQ ζ hwLQ_0)
  have hM_irr : Irreducible ((M.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)) := by
    rw [hM_map, hMq_map]
    have hsq_u : IsUnit (Polynomial.C (algebraMap (A ⧸ Q) LQ sq)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        (map_ne_zero_of_mem_nonZeroDivisors (algebraMap (A ⧸ Q) LQ)
          (IsFractionRing.injective (A ⧸ Q) LQ) (mem_nonZeroDivisors_of_ne_zero hsq0)))
    exact (associated_unit_mul_left μ _ hsq_u).symm.irreducible hμ_irr
  refine ⟨e, M, Asep, Bsep, U, d0, cSep, cW, hd0Q, hcSepQ, hcWQ, hM_deg, hM_lead,
    hdeg_tower, hM_irr, hsep_mod, hW_mod, fun H => ⟨fun hHP => ?_, fun ⟨V, cH, hcHQ, hHmod⟩ => ?_⟩⟩
  · refine hclear_dvd H (minpoly.dvd LQ ζ ?_)
    rw [haeval_H, Ideal.Quotient.eq_zero_iff_mem.mpr hHP, map_zero]
  · have hpoly : (Polynomial.C cH * H).map (Ideal.Quotient.mk Q) =
        Mq * V.map (Ideal.Quotient.mk Q) := by
      rw [← sub_eq_zero, ← hM_map, ← Polynomial.map_mul, ← Polynomial.map_sub]
      ext t; rw [Polynomial.coeff_map, Polynomial.coeff_zero,
        Ideal.Quotient.eq_zero_iff_mem]; exact hHmod t
    have hev : Polynomial.aeval ζ (((Polynomial.C cH * H).map (Ideal.Quotient.mk Q)).map
          (algebraMap (A ⧸ Q) LQ)) =
        Polynomial.aeval ζ ((Mq * V.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)) :=
      congrArg (fun p : (A ⧸ Q)[X] => Polynomial.aeval ζ (p.map (algebraMap (A ⧸ Q) LQ))) hpoly
    rw [haeval_H (Polynomial.C cH * H), Polynomial.eval₂_mul, Polynomial.eval₂_C,
      map_mul, map_mul, Polynomial.map_mul, hMq_map, map_mul, map_mul,
      show Polynomial.aeval ζ μ = 0 from minpoly.aeval LQ ζ, mul_zero, zero_mul] at hev
    have hcH_nz : algebraMap (B ⧸ P) FP (Ideal.Quotient.mk P (ι cH)) ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ FP)
        (mem_nonZeroDivisors_of_ne_zero (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]))
    have h0 := (IsFractionRing.injective (B ⧸ P) FP)
      (((mul_eq_zero.mp hev).resolve_left hcH_nz).trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0


lemma exists_cleared_coprime_gen {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (ι : A →ₐ[ℂ] B) (zlast : B)
    (P₁ P₂ : Ideal B) (hP₁p : P₁.IsPrime) (hP₂p : P₂.IsPrime) (hne : P₁ ≠ P₂)
    (hQp : (P₁.comap ι.toRingHom).IsPrime)
    (hsame : P₁.comap ι.toRingHom = P₂.comap ι.toRingHom)
    (WP₁ WP₂ : A[X])
    (hWP₁ : Polynomial.eval₂ ι.toRingHom zlast WP₁ ∈ P₁)
    (hWP₂ : Polynomial.eval₂ ι.toRingHom zlast WP₂ ∈ P₂)
    (hdiv₁ : ∀ g : B, ∃ (qg : B) (Rg : A[X]),
      g = Polynomial.eval₂ ι.toRingHom zlast WP₁ * qg + Polynomial.eval₂ ι.toRingHom zlast Rg)
    (hdiv₂ : ∀ g : B, ∃ (qg : B) (Rg : A[X]),
      g = Polynomial.eval₂ ι.toRingHom zlast WP₂ * qg + Polynomial.eval₂ ι.toRingHom zlast Rg)
    (M₁ M₂ : A[X])
    (hirr₁ : Irreducible ((M₁.map (Ideal.Quotient.mk (P₁.comap ι.toRingHom))).map
      (algebraMap (A ⧸ P₁.comap ι.toRingHom) (FractionRing (A ⧸ P₁.comap ι.toRingHom)))))
    (hirr₂ : Irreducible ((M₂.map (Ideal.Quotient.mk (P₂.comap ι.toRingHom))).map
      (algebraMap (A ⧸ P₂.comap ι.toRingHom) (FractionRing (A ⧸ P₂.comap ι.toRingHom)))))
    (hiff₁ : ∀ H : A[X], Polynomial.eval₂ ι.toRingHom zlast H ∈ P₁ ↔
      ∃ (V : A[X]) (cH : A), cH ∉ P₁.comap ι.toRingHom ∧
        ∀ t, (Polynomial.C cH * H - M₁ * V).coeff t ∈ P₁.comap ι.toRingHom)
    (hiff₂ : ∀ H : A[X], Polynomial.eval₂ ι.toRingHom zlast H ∈ P₂ ↔
      ∃ (V : A[X]) (cH : A), cH ∉ P₂.comap ι.toRingHom ∧
        ∀ t, (Polynomial.C cH * H - M₂ * V).coeff t ∈ P₂.comap ι.toRingHom) :
    ∃ (C₁ C₂ : A[X]) (cC : A), cC ∉ P₁.comap ι.toRingHom ∧
      ∀ t, (C₁ * M₁ + C₂ * M₂ - Polynomial.C cC).coeff t ∈ P₁.comap ι.toRingHom := by
  classical
  have _ := hP₁p; have _ := hP₂p
  let Q : Ideal A := P₁.comap ι.toRingHom
  have : IsDomain (A ⧸ Q) := Ideal.Quotient.isDomain Q
  let LQ := FractionRing (A ⧸ Q)
  have hirr₂' : Irreducible ((M₂.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)) := by
    have haux : ∀ I : Ideal A, I = P₂.comap ι.toRingHom →
        Irreducible ((M₂.map (Ideal.Quotient.mk I)).map
          (algebraMap (A ⧸ I) (FractionRing (A ⧸ I)))) := by
      rintro _ rfl; exact hirr₂
    exact haux Q hsame
  have hiff₂' : ∀ H : A[X], Polynomial.eval₂ ι.toRingHom zlast H ∈ P₂ ↔
      ∃ (V : A[X]) (cH : A), cH ∉ Q ∧ ∀ t, (Polynomial.C cH * H - M₂ * V).coeff t ∈ Q := by
    intro H; dsimp only [Q]; rw [hsame]; exact hiff₂ H
  let p₁ : LQ[X] := (M₁.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)
  let p₂ : LQ[X] := (M₂.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)
  have hle_of_dvd : ∀ (Pa Pb : Ideal B) (Ma Mb Wb : A[X]),
      Polynomial.eval₂ ι.toRingHom zlast Wb ∈ Pb →
      (∀ g : B, ∃ (qg : B) (Rg : A[X]),
        g = Polynomial.eval₂ ι.toRingHom zlast Wb * qg + Polynomial.eval₂ ι.toRingHom zlast Rg) →
      (∀ H : A[X], Polynomial.eval₂ ι.toRingHom zlast H ∈ Pa ↔
        ∃ (V : A[X]) (cH : A), cH ∉ Q ∧ ∀ t, (Polynomial.C cH * H - Ma * V).coeff t ∈ Q) →
      (∀ H : A[X], Polynomial.eval₂ ι.toRingHom zlast H ∈ Pb ↔
        ∃ (V : A[X]) (cH : A), cH ∉ Q ∧ ∀ t, (Polynomial.C cH * H - Mb * V).coeff t ∈ Q) →
      ((Ma.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)) ∣
        ((Mb.map (Ideal.Quotient.mk Q)).map (algebraMap (A ⧸ Q) LQ)) →
      Pb ≤ Pa := by
    intro Pa Pb Ma Mb Wb hWb hdivb hiffa hiffb ⟨u, hu⟩
    obtain ⟨su, Uq, hsu0, hUq, _, _⟩ := clear_denom_poly u
    rcases Ideal.Quotient.mk_surjective su with ⟨cu, hcu⟩
    have hcuQ : cu ∉ Q := fun hm => hsu0 (hcu ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    let U : A[X] := liftQuotPoly Q Uq
    have hUmap : U.map (Ideal.Quotient.mk Q) = Uq := liftQuotPoly_map Q Uq
    have hMb_eq : (Polynomial.C cu * Mb).map (Ideal.Quotient.mk Q) =
        Ma.map (Ideal.Quotient.mk Q) * Uq :=
      Polynomial.map_injective (algebraMap (A ⧸ Q) LQ) (IsFractionRing.injective (A ⧸ Q) LQ) (by
        simp only [Polynomial.map_mul, Polynomial.map_C, hcu, hu]; rw [hUq]; ring)
    have htrans : ∀ H : A[X], Polynomial.eval₂ ι.toRingHom zlast H ∈ Pb →
        Polynomial.eval₂ ι.toRingHom zlast H ∈ Pa := fun H hH => by
      obtain ⟨V, cH, hcHQ, hmod⟩ := (hiffb H).mp hH
      have hcH_eq : (Polynomial.C cH * H).map (Ideal.Quotient.mk Q) =
          Mb.map (Ideal.Quotient.mk Q) * V.map (Ideal.Quotient.mk Q) := by
        rw [← sub_eq_zero, ← Polynomial.map_mul, ← Polynomial.map_sub]
        ext t; rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact hmod t
      refine (hiffa H).mpr ⟨U * V, cu * cH, fun hm => (hQp.mem_or_mem hm).elim hcuQ hcHQ,
        fun t => ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map]
      suffices hz : (Polynomial.C (cu * cH) * H - Ma * (U * V)).map (Ideal.Quotient.mk Q) = 0 by
        rw [hz, Polynomial.coeff_zero]
      rw [Polynomial.C_mul, mul_assoc, Polynomial.map_sub, Polynomial.map_mul, hcH_eq,
        ← mul_assoc, ← Polynomial.map_mul, hMb_eq, Polynomial.map_mul, Polynomial.map_mul,
        hUmap, mul_assoc, sub_self]
    intro g hg
    obtain ⟨qg, Rg, hdiv⟩ := hdivb g
    have hRg : Polynomial.eval₂ ι.toRingHom zlast Rg ∈ Pb := by
      have heq : Polynomial.eval₂ ι.toRingHom zlast Rg =
          g - Polynomial.eval₂ ι.toRingHom zlast Wb * qg := eq_sub_of_add_eq' hdiv.symm
      rw [heq]; exact Pb.sub_mem hg (Pb.mul_mem_right qg hWb)
    rw [hdiv]
    exact Pa.add_mem (Pa.mul_mem_right qg (htrans Wb hWb)) (htrans Rg hRg)
  have hcop : IsCoprime p₁ p₂ := (Irreducible.coprime_iff_not_dvd hirr₁).mpr fun hdvd =>
    hne (le_antisymm
      (hle_of_dvd P₂ P₁ M₂ M₁ WP₁ hWP₁ hdiv₁ hiff₂' hiff₁
        (hirr₁.associated_of_dvd hirr₂' hdvd).symm.dvd)
      (hle_of_dvd P₁ P₂ M₁ M₂ WP₂ hWP₂ hdiv₂ hiff₁ hiff₂' hdvd))
  rcases hcop with ⟨c₁L, c₂L, hc12⟩
  obtain ⟨s₁, C₁q, hs₁0, hC₁m, _, _⟩ := clear_denom_poly c₁L
  obtain ⟨s₂, C₂q, hs₂0, hC₂m, _, _⟩ := clear_denom_poly c₂L
  let C₁ : A[X] := liftQuotPoly Q (Polynomial.C s₂ * C₁q)
  let C₂ : A[X] := liftQuotPoly Q (Polynomial.C s₁ * C₂q)
  rcases Ideal.Quotient.mk_surjective (s₁ * s₂) with ⟨cC, hcC⟩
  have hcCQ : cC ∉ Q := fun hm =>
    mul_ne_zero hs₁0 hs₂0 (hcC ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  refine ⟨C₁, C₂, cC, hcCQ, fun t => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map]
  suffices hp : (C₁ * M₁ + C₂ * M₂ - Polynomial.C cC).map (Ideal.Quotient.mk Q) = 0 by
    rw [hp, Polynomial.coeff_zero]
  apply Polynomial.map_injective (algebraMap (A ⧸ Q) LQ) (IsFractionRing.injective (A ⧸ Q) LQ)
  have hC₁map : C₁.map (Ideal.Quotient.mk Q) = Polynomial.C s₂ * C₁q := liftQuotPoly_map Q _
  have hC₂map : C₂.map (Ideal.Quotient.mk Q) = Polynomial.C s₁ * C₂q := liftQuotPoly_map Q _
  simp only [Polynomial.map_zero, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, hC₁map, hC₂map, hcC, map_mul]
  rw [hC₁m, hC₂m]
  have hkey : Polynomial.C (algebraMap (A ⧸ Q) LQ s₂) *
        (Polynomial.C (algebraMap (A ⧸ Q) LQ s₁) * c₁L) * p₁ +
      Polynomial.C (algebraMap (A ⧸ Q) LQ s₁) *
        (Polynomial.C (algebraMap (A ⧸ Q) LQ s₂) * c₂L) * p₂ -
      Polynomial.C (algebraMap (A ⧸ Q) LQ s₁) * Polynomial.C (algebraMap (A ⧸ Q) LQ s₂) =
      Polynomial.C (algebraMap (A ⧸ Q) LQ s₁) * Polynomial.C (algebraMap (A ⧸ Q) LQ s₂) *
        (c₁L * p₁ + c₂L * p₂ - 1) := by ring
  rw [hkey, hc12, sub_self, mul_zero]

lemma weierstrass_div_poly_germ {n k : ℕ} (a : Fin k → HolomorphicGerm n)
    (ha : ∀ j : Fin k, a j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n))
    (g : HolomorphicGerm (n + 1)) :
    ∃ (qg : HolomorphicGerm (n + 1)) (Rg : (HolomorphicGerm n)[X]),
      g = Polynomial.eval₂ (initEmbed n).toRingHom (coordGerm (Fin.last n))
            (Polynomial.X ^ k + ∑ j : Fin k, Polynomial.monomial (j : ℕ) (a j)) * qg +
          Polynomial.eval₂ (initEmbed n).toRingHom (coordGerm (Fin.last n)) Rg := by
  obtain ⟨qg, rg, hdiv⟩ := weierstrass_div_germ a ha g
  refine ⟨qg, ∑ j : Fin k, Polynomial.monomial (j : ℕ) (rg j), ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_monomial]
  exact hdiv

lemma exists_weierstrass_mem_of_mod_finite {q m : ℕ}
    (P : Ideal (HolomorphicGerm (q + (m + 1))))
    (hfin :
      letI : Algebra (HolomorphicGerm q) (HolomorphicGerm (q + (m + 1)) ⧸ P) :=
        ((Ideal.Quotient.mk P).comp (firstEmbed q (m + 1)).toRingHom).toAlgebra
      Module.Finite (HolomorphicGerm q) (HolomorphicGerm (q + (m + 1)) ⧸ P)) :
    ∃ (k : ℕ) (a : Fin k → HolomorphicGerm (q + m)),
      (∀ j, a j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (q + m))) ∧
      (coordGerm (Fin.last (q + m)) ^ k +
        ∑ j : Fin k, initEmbed (q + m) (a j) * coordGerm (Fin.last (q + m)) ^ (j : ℕ)) ∈ P := by
  let O := HolomorphicGerm q
  let B := HolomorphicGerm (q + (m + 1))
  let zlast : B := coordGerm (Fin.last (q + m))
  let _ : Algebra O (B ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (firstEmbed q (m + 1)).toRingHom).toAlgebra
  have : Module.Finite O (B ⧸ P) := hfin
  obtain ⟨p, hpmon, hpev⟩ :=
    Algebra.IsIntegral.isIntegral (R := O) (Ideal.Quotient.mk P zlast)
  let P0 : ℂ[X] := p.map (evalZeroAlgHom q).toRingHom
  have hP0_mon : P0.Monic := hpmon.map (evalZeroAlgHom q).toRingHom
  let F : B := Polynomial.eval₂ (firstEmbed q (m + 1)).toRingHom zlast p
  have hFP : F ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have : Ideal.Quotient.mk P F = Polynomial.aeval (Ideal.Quotient.mk P zlast) p :=
      Polynomial.hom_eval₂ p (firstEmbed q (m + 1)).toRingHom (Ideal.Quotient.mk P) zlast
    rwa [this]
  have hdiff_W : Polynomial.aeval zlast P0 - F ∈ firstCoordIdeal q (m + 1) := by
    let g0 : O →+* B := (algebraMap ℂ B).comp (evalZeroAlgHom q).toRingHom
    let g1 : O →+* B := (firstEmbed q (m + 1)).toRingHom
    have haux : ∀ r : O[X],
        Polynomial.eval₂ g0 zlast r - Polynomial.eval₂ g1 zlast r ∈
          firstCoordIdeal q (m + 1) := fun r =>
      Polynomial.induction_on' r
        (fun p₁ p₂ h1 h2 => by
          have hs : Polynomial.eval₂ g0 zlast (p₁ + p₂) - Polynomial.eval₂ g1 zlast (p₁ + p₂) =
              (Polynomial.eval₂ g0 zlast p₁ - Polynomial.eval₂ g1 zlast p₁) +
              (Polynomial.eval₂ g0 zlast p₂ - Polynomial.eval₂ g1 zlast p₂) := by
            rw [Polynomial.eval₂_add, Polynomial.eval₂_add]; ring
          rw [hs]
          exact Submodule.add_mem (firstCoordIdeal q (m + 1)) h1 h2)
        (fun d c => by
          rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, ← sub_mul]
          refine Ideal.mul_mem_right _ _ ?_
          have hcm : algebraMap ℂ O (evalZeroAlgHom q c) - c ∈ IsLocalRing.maximalIdeal O :=
            (mem_maximalIdeal_holomorphicGerm _).mpr
              (by rw [map_sub, (evalZeroAlgHom q).commutes]; exact sub_self _)
          rw [maximalIdeal_eq_span_coord] at hcm
          have hmap_le : (Ideal.span (Set.range (coordGerm : Fin q → O))).map g1 ≤
              firstCoordIdeal q (m + 1) := by
            rw [Ideal.map_span, Ideal.span_le]
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            change firstEmbed q (m + 1) (coordGerm j) ∈ _
            rw [firstEmbed_coordGerm]; exact Ideal.subset_span ⟨j, rfl⟩
          have himg : g0 c - g1 c = g1 (algebraMap ℂ O (evalZeroAlgHom q c) - c) := by
            dsimp only [g0, g1]
            rw [RingHom.comp_apply, map_sub]
            exact congrArg (· - (firstEmbed q (m + 1)).toRingHom c)
              ((firstEmbed q (m + 1)).commutes (evalZeroAlgHom q c)).symm
          rw [himg]
          exact hmap_le (Ideal.mem_map_of_mem g1 hcm))
    dsimp only [P0, F]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact haux p
  have haev_mem : Polynomial.aeval zlast P0 ∈ P ⊔ firstCoordIdeal q (m + 1) := by
    rw [show Polynomial.aeval zlast P0 = F + (Polynomial.aeval zlast P0 - F) by ring]
    exact Submodule.add_mem_sup hFP hdiff_W
  exact exists_weierstrass_mem_of_aeval_mem hP0_mon.ne_zero haev_mem

lemma weierstrass_small_root_ball {n k : ℕ} {r₃ ρroot : ℝ}
    (hr₃ : 0 < r₃) (hρ : 0 < ρroot) (hρ_le : ρroot ≤ r₃)
    (a : Fin k → HolomorphicGerm n)
    (ha : ∀ j, a j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n))
    (Wb : (BallHolomorphic n r₃)[X])
    (hWmap : Wb.map (ballToGermRingHom hr₃) =
      Polynomial.X ^ k + ∑ j : Fin k, Polynomial.monomial (j : ℕ) (a j))
    (hWdeg : Wb.natDegree = (Polynomial.X ^ k + ∑ j : Fin k, Polynomial.monomial (j : ℕ) (a j)).natDegree) :
    ∃ rP > (0 : ℝ), rP ≤ ρroot ∧
      ∀ x ∈ ball (0 : Fin n → ℂ) rP, ∀ ζ : ℂ,
        Polynomial.eval ζ (Wb.map (ballEvalRingHom (r := r₃) x)) = 0 → ‖ζ‖ < ρroot := by
  classical
  let WP : (HolomorphicGerm n)[X] :=
    Polynomial.X ^ k + ∑ j : Fin k, Polynomial.monomial (j : ℕ) (a j)
  have hlt_deg : (∑ j : Fin k, Polynomial.monomial (j : ℕ) (a j)).degree < (k : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j _ =>
        (Polynomial.degree_monomial_le (j : ℕ) (a j)).trans_lt (WithBot.coe_lt_coe.mpr j.2))
  have hWP_deg : WP.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some (by
    dsimp only [WP]
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow])
  have hWb_deg : Wb.natDegree = k := hWdeg.trans hWP_deg
  have hlead1 : ∀ x ∈ ball (0 : Fin n → ℂ) r₃, (Wb.coeff k).1 x = 1 := by
    have hg1 : ballToGermRingHom hr₃ (Wb.coeff k) = 1 := by
      rw [← Polynomial.coeff_map, hWmap]
      have hmon : WP.Monic := Polynomial.monic_X_pow_add hlt_deg
      have hlc : WP.coeff WP.natDegree = 1 := hmon.leadingCoeff
      rw [hWP_deg] at hlc
      exact hlc
    have hev : (fun x => (Wb.coeff k).1 x - 1) =ᶠ[nhds (0 : Fin n → ℂ)] 0 := by
      filter_upwards [Filter.Germ.coe_eq.mp (congrArg Subtype.val hg1)] with x hx
      exact sub_eq_zero.mpr hx
    exact fun x hx => sub_eq_zero.mp (eqOn_zero_ball_of_eventuallyEq_zero_at (mem_ball_self hr₃)
      ((Wb.coeff k).2.sub (differentiableOn_const 1)) hev hx)
  have hlow_small : ∀ j : Fin k, ∃ rj > (0 : ℝ), rj ≤ ρroot ∧
      ∀ x ∈ ball (0 : Fin n → ℂ) rj,
        ‖(Wb.coeff j.1).1 x‖ * (ρroot / 2) ^ j.1 < (ρroot / 2) ^ k / ((k : ℝ) + 1) := fun j => by
    have h0 : (Wb.coeff j.1).1 0 = 0 := by
      have hgj : ballToGermRingHom hr₃ (Wb.coeff j.1) = a j := by
        rw [← Polynomial.coeff_map, hWmap]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg j.2.ne, zero_add,
          Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        have hif : ∀ i : Fin k, (if i.1 = j.1 then a i else 0) = (if i = j then a i else 0) :=
          fun i => by
            by_cases h : i = j
            · subst h; simp
            · rw [if_neg (Fin.val_ne_of_ne h), if_neg h]
        simp_rw [hif]; simp
      exact (mem_maximalIdeal_holomorphicGerm _).mp (hgj.symm ▸ ha j)
    have hc : ContinuousAt (fun x => ‖(Wb.coeff j.1).1 x‖ * (ρroot / 2) ^ j.1) 0 :=
      (((Wb.coeff j.1).2.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hr₃))).continuousAt.norm).mul continuousAt_const
    have heps : 0 < (ρroot / 2) ^ k / ((k : ℝ) + 1) := by positivity
    have h0v : ‖(Wb.coeff j.1).1 0‖ * (ρroot / 2) ^ j.1 = 0 := by simp [h0]
    rcases Metric.mem_nhds_iff.mp (hc.eventually (gt_mem_nhds (h0v.symm ▸ heps))) with ⟨ε, hε, hs⟩
    exact ⟨min ε ρroot, lt_min hε hρ, min_le_right _ _,
      fun x hx => hs (ball_subset_ball (min_le_left _ _) hx)⟩
  choose rj hrj _ hrjs using hlow_small
  let rP : ℝ := (Finset.univ : Finset (Fin k)).fold min ρroot rj
  have hrP : 0 < rP := by
    dsimp [rP]; induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => exact hρ
    | insert j s _ ih => simp [lt_min (hrj j) ih]
  have hrP_le : rP ≤ ρroot := by
    dsimp [rP]; induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => exact le_rfl
    | insert j s _ ih => simp only [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
  have hrP_j : ∀ j : Fin k, rP ≤ rj j := by
    intro j; have hm := Finset.mem_univ j; dsimp [rP]; revert hm
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      intro hm; simp only [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hm with rfl | hs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hs)
  refine ⟨rP, hrP, hrP_le, fun x hx ζ hζ0 => ?_⟩
  by_contra hge; push Not at hge
  have hζ_ge : ρroot / 2 ≤ ‖ζ‖ := by linarith
  have hζ_pos : 0 < ‖ζ‖ := by linarith
  have hx3 : x ∈ ball (0 : Fin n → ℂ) r₃ := ball_subset_ball (hrP_le.trans hρ_le) hx
  have heval : Polynomial.eval ζ (Wb.map (ballEvalRingHom (r := r₃) x)) =
      ζ ^ k + ∑ j : Fin k, (Wb.coeff j.1).1 x * ζ ^ j.1 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hWb_deg, Finset.sum_range_succ,
      add_comm, ← Fin.sum_univ_eq_sum_range]
    congr 1; change (Wb.coeff k).1 x * ζ ^ k = ζ ^ k; rw [hlead1 x hx3, one_mul]
  rw [heval] at hζ0
  have hpow_eq : ‖ζ‖ ^ k = ‖∑ j : Fin k, (Wb.coeff j.1).1 x * ζ ^ j.1‖ := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left hζ0); rwa [norm_pow, norm_neg] at this
  have hlt : ‖∑ j : Fin k, (Wb.coeff j.1).1 x * ζ ^ j.1‖ < ‖ζ‖ ^ k := by
    calc ‖∑ j : Fin k, (Wb.coeff j.1).1 x * ζ ^ j.1‖
        ≤ ∑ j : Fin k, ‖(Wb.coeff j.1).1 x‖ * ‖ζ‖ ^ j.1 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul, norm_pow])
      _ ≤ ∑ j : Fin k, (‖(Wb.coeff j.1).1 x‖ * (ρroot / 2) ^ j.1) *
            (‖ζ‖ ^ k / (ρroot / 2) ^ k) := Finset.sum_le_sum fun j _ => by
          have hratio : (ρroot / 2) ^ (k - j.1) ≤ ‖ζ‖ ^ (k - j.1) :=
            pow_le_pow_left₀ (by positivity) hζ_ge _
          have hpk : 0 < (ρroot / 2) ^ k := by positivity
          rw [mul_assoc, mul_div_assoc', ← mul_div_assoc, le_div_iff₀ hpk]
          have h1 : (ρroot / 2) ^ k = (ρroot / 2) ^ j.1 * (ρroot / 2) ^ (k - j.1) := by
            rw [← pow_add, Nat.add_sub_of_le j.2.le]
          have h2 : ‖ζ‖ ^ k = ‖ζ‖ ^ j.1 * ‖ζ‖ ^ (k - j.1) := by
            rw [← pow_add, Nat.add_sub_of_le j.2.le]
          rw [h1, h2]
          calc ‖(Wb.coeff j.1).1 x‖ * ‖ζ‖ ^ j.1 * ((ρroot / 2) ^ j.1 * (ρroot / 2) ^ (k - j.1))
              = (‖(Wb.coeff j.1).1 x‖ * ‖ζ‖ ^ j.1 * (ρroot / 2) ^ j.1) * (ρroot / 2) ^ (k - j.1) := by ring
            _ ≤ (‖(Wb.coeff j.1).1 x‖ * ‖ζ‖ ^ j.1 * (ρroot / 2) ^ j.1) * ‖ζ‖ ^ (k - j.1) :=
                mul_le_mul_of_nonneg_left hratio (by positivity)
            _ = ‖(Wb.coeff j.1).1 x‖ * ((ρroot / 2) ^ j.1 * (‖ζ‖ ^ j.1 * ‖ζ‖ ^ (k - j.1))) := by ring
      _ ≤ ∑ _j : Fin k, ((ρroot / 2) ^ k / ((k : ℝ) + 1)) * (‖ζ‖ ^ k / (ρroot / 2) ^ k) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (hrjs j x (ball_subset_ball (hrP_j j) hx)).le (by positivity)
      _ = ((k : ℝ) / ((k : ℝ) + 1)) * ‖ζ‖ ^ k := by
          have : (ρroot / 2) ^ k ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ < 1 * ‖ζ‖ ^ k := mul_lt_mul_of_pos_right
          (by rw [div_lt_one (by positivity)]; linarith) (pow_pos hζ_pos _)
      _ = ‖ζ‖ ^ k := one_mul _
  linarith

lemma prime_prod_notMem {R α : Type*} [CommRing R] {Q : Ideal R} (hQp : Q.IsPrime)
    (s : Finset α) (f : α → R) (hf : ∀ x ∈ s, f x ∉ Q) : (∏ x ∈ s, f x) ∉ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun h1 => hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact fun hm => (hQp.mem_or_mem hm).elim (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma finset_fold_min_spec {α : Type*} [Fintype α] {r₀ : ℝ} (hr₀ : 0 < r₀)
    (f : α → ℝ) (hf : ∀ a, 0 < f a) :
    0 < (Finset.univ : Finset α).fold min r₀ f ∧
    (Finset.univ : Finset α).fold min r₀ f ≤ r₀ ∧
    ∀ a : α, (Finset.univ : Finset α).fold min r₀ f ≤ f a := by
  classical
  refine ⟨?_, ?_, fun a => ?_⟩
  · induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => exact hr₀
    | insert x s _ ih => simp [lt_min (hf x) ih]
  · induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => exact le_rfl
    | insert x s _ ih => simp only [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
  · have hm : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
    revert hm
    induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => simp
    | insert x s _ ih =>
      intro hm; simp only [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hm with rfl | hs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hs)

lemma pointwise_div_on_ball {n : ℕ} {r r₃ r₅ : ℝ} (hr : 0 < r) (hr₃ : 0 < r₃) (hr₅ : 0 < r₅)
    (h : BallHolomorphic (n + 1) r) (fq : (Fin (n + 1) → ℂ) → ℂ) (qg : HolomorphicGerm (n + 1))
    (hfq : (↑fq : Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) = qg.1)
    (Wb Rb : (BallHolomorphic n r₃)[X]) (WP RP : (HolomorphicGerm n)[X])
    (hWb : Wb.map (ballToGermRingHom hr₃) = WP) (hRb : Rb.map (ballToGermRingHom hr₃) = RP)
    (hdiv : ballToGermRingHom hr h =
      Polynomial.eval₂ (initEmbed n).toRingHom (coordGerm (Fin.last n)) WP * qg +
        Polynomial.eval₂ (initEmbed n).toRingHom (coordGerm (Fin.last n)) RP) :
    ∃ rg > (0 : ℝ), rg ≤ r₅ ∧ ∀ z ∈ ball (0 : Fin (n + 1) → ℂ) rg,
      h.1 z = Polynomial.eval (z (Fin.last n)) (Wb.map (ballEvalRingHom (r := r₃) (Fin.init z))) *
          fq z +
        Polynomial.eval (z (Fin.last n)) (Rb.map (ballEvalRingHom (r := r₃) (Fin.init z))) := by
  have hpg : ∀ Qp : (BallHolomorphic n r₃)[X],
      (Polynomial.eval₂ (initEmbed n).toRingHom (coordGerm (Fin.last n))
        (Qp.map (ballToGermRingHom hr₃))).1 =
      (↑(fun z : Fin (n + 1) → ℂ =>
        Polynomial.eval (z (Fin.last n)) (Qp.map (ballEvalRingHom (r := r₃) (Fin.init z)))) :
        Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) := fun Qp => by
    induction Qp using Polynomial.induction_on' with
    | add p₁ p₂ h1 h2 =>
      rw [Polynomial.map_add, Polynomial.eval₂_add, Subring.coe_add, h1, h2]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
        change Polynomial.eval _ _ + Polynomial.eval _ _ = Polynomial.eval _ _
        rw [Polynomial.map_add, Polynomial.eval_add])
    | monomial d c =>
      simp only [Polynomial.map_monomial, Polynomial.eval₂_monomial, Polynomial.eval_monomial]; rfl
  have heq := congrArg Subtype.val hdiv
  rw [← hWb, ← hRb, Subring.coe_add, Subring.coe_mul, hpg, hpg, ← hfq] at heq
  rcases Metric.mem_nhds_iff.mp (Filter.Germ.coe_eq.mp heq) with ⟨ε, hε, hεs⟩
  exact ⟨min ε r₅, lt_min hε hr₅, min_le_right _ _,
    fun z hz => hεs (ball_subset_ball (min_le_left _ _) hz)⟩

lemma ballPoly_eval_zero_of_mul_sub {n : ℕ} {r' r₃ : ℝ} (res3 : BallHolomorphic n r₃ →+* BallHolomorphic n r')
    (hres : ∀ (f : BallHolomorphic n r₃) (x : Fin n → ℂ), (res3 f).1 x = f.1 x)
    (c : BallHolomorphic n r') (P₀ : (BallHolomorphic n r₃)[X])
    (M U : (BallHolomorphic n r')[X]) (x : Fin n → ℂ) (ζ : ℂ)
    (hc : c.1 x ≠ 0)
    (hE : (Polynomial.C c * P₀.map res3 - M * U).map (ballEvalRingHom (r := r') x) = 0)
    (hM : Polynomial.eval ζ (M.map (ballEvalRingHom (r := r') x)) = 0) :
    Polynomial.eval ζ (P₀.map (ballEvalRingHom (r := r₃) x)) = 0 := by
  have hmap : (P₀.map res3).map (ballEvalRingHom (r := r') x) =
      P₀.map (ballEvalRingHom (r := r₃) x) := by
    rw [Polynomial.map_map]; congr 1; ext f; exact hres f x
  have hev := congrArg (Polynomial.eval ζ) hE
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero, hmap] at hev
  change c.1 x * Polynomial.eval ζ (P₀.map (ballEvalRingHom (r := r₃) x)) -
    Polynomial.eval ζ (M.map (ballEvalRingHom (r := r') x)) * _ = 0 at hev
  rw [hM, zero_mul, sub_zero] at hev
  exact (mul_eq_zero.mp hev).resolve_left hc

lemma generic_fiber_alg_data {q m : ℕ}
    (S : Finset (Ideal (HolomorphicGerm (q + (m + 1)))))
    (hprime : ∀ P ∈ S, P.IsPrime)
    (hdisj : ∀ P ∈ S, ∀ a : HolomorphicGerm q, a ≠ 0 → firstEmbed q (m + 1) a ∉ P)
    (hfin : ∀ P ∈ S,
      letI : Algebra (HolomorphicGerm q) (HolomorphicGerm (q + (m + 1)) ⧸ P) :=
        ((Ideal.Quotient.mk P).comp (firstEmbed q (m + 1)).toRingHom).toAlgebra
      Module.Finite (HolomorphicGerm q) (HolomorphicGerm (q + (m + 1)) ⧸ P))
    {r : ℝ} (hr : 0 < r)
    (gen : ∀ P ∈ S, Finset (BallHolomorphic (q + (m + 1)) r))
    (hgen : ∀ P (hP : P ∈ S), ∀ h ∈ gen P hP, ballToGermRingHom hr h ∈ P) :
    letI := Classical.decEq (Ideal (HolomorphicGerm (q + m)))
    let proj : Ideal (HolomorphicGerm (q + (m + 1))) → Ideal (HolomorphicGerm (q + m)) :=
      fun P => P.comap (initEmbed (q + m)).toRingHom
    let S' : Finset (Ideal (HolomorphicGerm (q + m))) := S.image proj
    let GenIdx := Σ P : S, gen P.1 P.2
    let PairIdx := {p : S × S // p.1 ≠ p.2 ∧ proj p.1.1 = proj p.2.1}
    (∀ P (_ : P ∈ S), (proj P).IsPrime ∧
      (∀ a : HolomorphicGerm q, a ≠ 0 → firstEmbed q m a ∉ proj P)) ∧
    (∀ Q ∈ S', Q.IsPrime) ∧
    (∀ Q ∈ S', ∀ a : HolomorphicGerm q, a ≠ 0 → firstEmbed q m a ∉ Q) ∧
    (∀ Q ∈ S',
      letI : Algebra (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ Q) :=
        ((Ideal.Quotient.mk Q).comp (firstEmbed q m).toRingHom).toAlgebra
      Module.Finite (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ Q)) ∧
    ∃ (kP eP : S → ℕ)
      (aP : ∀ P : S, Fin (kP P) → HolomorphicGerm (q + m))
      (qGen : GenIdx → HolomorphicGerm (q + (m + 1)))
      (RGen VGen : GenIdx → (HolomorphicGerm (q + m))[X])
      (MP AsepP BsepP UP : S → (HolomorphicGerm (q + m))[X])
      (C1Pair C2Pair : PairIdx → (HolomorphicGerm (q + m))[X])
      (dP cSepP cWP : S → HolomorphicGerm (q + m))
      (cRGen : GenIdx → HolomorphicGerm (q + m))
      (cCPair : PairIdx → HolomorphicGerm (q + m))
      (ψQ : S' → HolomorphicGerm q)
      (yQ : S' → HolomorphicGerm (q + m)),
      (∀ P : S, ∀ j, aP P j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (q + m))) ∧
      (∀ g : GenIdx, ballToGermRingHom hr g.2.1 =
        Polynomial.eval₂ (initEmbed (q + m)).toRingHom (coordGerm (Fin.last (q + m)))
          (Polynomial.X ^ (kP g.1) + ∑ j : Fin (kP g.1), Polynomial.monomial (j : ℕ) (aP g.1 j)) *
          qGen g +
        Polynomial.eval₂ (initEmbed (q + m)).toRingHom (coordGerm (Fin.last (q + m))) (RGen g)) ∧
      (∀ P : S, (MP P).natDegree = eP P) ∧
      (∀ P : S, (MP P).coeff (eP P) = dP P) ∧
      (∀ (P : S) (hQp : (proj P.1).IsPrime)
        (hQd : ∀ a : HolomorphicGerm q, a ≠ 0 → firstEmbed q m a ∉ proj P.1),
        primeDeg P.1 (hprime P.1 P.2) (hdisj P.1 P.2) = primeDeg (proj P.1) hQp hQd * eP P) ∧
      (∀ (P : S) (t : ℕ),
        (AsepP P * MP P + BsepP P * (MP P).derivative - Polynomial.C (cSepP P)).coeff t ∈ proj P.1) ∧
      (∀ (P : S) (t : ℕ),
        (Polynomial.C (cWP P) *
          (Polynomial.X ^ (kP P) + ∑ j : Fin (kP P), Polynomial.monomial (j : ℕ) (aP P j)) -
          MP P * UP P).coeff t ∈ proj P.1) ∧
      (∀ (g : GenIdx) (t : ℕ),
        (Polynomial.C (cRGen g) * RGen g - MP g.1 * VGen g).coeff t ∈ proj g.1.1) ∧
      (∀ (p : PairIdx) (t : ℕ),
        (C1Pair p * MP p.1.1 + C2Pair p * MP p.1.2 - Polynomial.C (cCPair p)).coeff t ∈ proj p.1.1.1) ∧
      (∀ Q : S', ψQ Q ≠ 0) ∧
      (∀ Q : S', firstEmbed q m (ψQ Q) +
        ((∏ P : S, if proj P.1 = Q.1 then dP P * cSepP P * cWP P else 1) *
         (∏ g : GenIdx, if proj g.1.1 = Q.1 then cRGen g else 1) *
         (∏ p : PairIdx, if proj p.1.1.1 = Q.1 then cCPair p else 1)) * yQ Q ∈ Q.1) := by
  classical
  let O := HolomorphicGerm q
  let A := HolomorphicGerm (q + m)
  let B := HolomorphicGerm (q + (m + 1))
  let ι : A →ₐ[ℂ] B := initEmbed (q + m)
  let zlast : B := coordGerm (Fin.last (q + m))
  let proj : Ideal B → Ideal A := fun P => P.comap ι.toRingHom
  have hproj_prime : ∀ P ∈ S, (proj P).IsPrime := fun P hP => by
    have := hprime P hP; exact Ideal.IsPrime.comap ι.toRingHom
  have hproj_disj : ∀ P ∈ S, ∀ a : O, a ≠ 0 → firstEmbed q m a ∉ proj P := fun P hP a ha hm => by
    change ι (firstEmbed q m a) ∈ P at hm
    rw [initEmbed_comp_firstEmbed] at hm; exact hdisj P hP a ha hm
  have hproj_fin : ∀ P ∈ S,
      letI : Algebra O (A ⧸ proj P) :=
        ((Ideal.Quotient.mk (proj P)).comp (firstEmbed q m).toRingHom).toAlgebra
      Module.Finite O (A ⧸ proj P) := fun P hP =>
    finite_of_inj_alg
      ((Ideal.Quotient.mk (proj P)).comp (firstEmbed q m).toRingHom)
      ((Ideal.Quotient.mk P).comp (firstEmbed q (m + 1)).toRingHom)
      (Ideal.Quotient.lift (proj P) ((Ideal.Quotient.mk P).comp ι.toRingHom)
        fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
      (RingHom.ext fun c => congrArg (Ideal.Quotient.mk P) (initEmbed_comp_firstEmbed q m c))
      (fun x y hxy => by
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
        exact Ideal.Quotient.eq.mpr (by
          change ι (a - b) ∈ P; rw [map_sub]; exact Ideal.Quotient.eq.mp hxy))
      (hfin P hP)
  let S' : Finset (Ideal A) := S.image proj
  have hS'_prime : ∀ Q ∈ S', Q.IsPrime := fun Q hQ => by
    rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩; exact hproj_prime P hP
  have hS'_disj : ∀ Q ∈ S', ∀ a : O, a ≠ 0 → firstEmbed q m a ∉ Q := fun Q hQ => by
    rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩; exact hproj_disj P hP
  have hS'_fin : ∀ Q ∈ S',
      letI : Algebra O (A ⧸ Q) := ((Ideal.Quotient.mk Q).comp (firstEmbed q m).toRingHom).toAlgebra
      Module.Finite O (A ⧸ Q) := fun Q hQ => by
    rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩; exact hproj_fin P hP
  choose kP aP haP hWP_mem using fun P : S => exists_weierstrass_mem_of_mod_finite P.1 (hfin P.1 P.2)
  let WP_poly : S → A[X] := fun P =>
    Polynomial.X ^ (kP P) + ∑ j : Fin (kP P), Polynomial.monomial (j : ℕ) (aP P j)
  have hWP_ev : ∀ P : S, Polynomial.eval₂ ι.toRingHom zlast (WP_poly P) ∈ P.1 := fun P => by
    have heq : Polynomial.eval₂ ι.toRingHom zlast (WP_poly P) =
        zlast ^ (kP P) + ∑ j : Fin (kP P), ι (aP P j) * zlast ^ (j : ℕ) := by
      simp [WP_poly, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_monomial]
    rw [heq]; exact hWP_mem P
  let GenIdx := Σ P : S, gen P.1 P.2
  have hdiv_gen : ∀ g : GenIdx, ∃ (qg : B) (Rg : A[X]),
      ballToGermRingHom hr g.2.1 =
        Polynomial.eval₂ ι.toRingHom zlast (WP_poly g.1) * qg +
          Polynomial.eval₂ ι.toRingHom zlast Rg ∧
      Polynomial.eval₂ ι.toRingHom zlast Rg ∈ g.1.1 := fun ⟨P, ⟨h, hh⟩⟩ => by
    obtain ⟨qg, Rg, hdiv⟩ := weierstrass_div_poly_germ (aP P) (haP P) (ballToGermRingHom hr h)
    refine ⟨qg, Rg, hdiv, (Ideal.add_mem_iff_right P.1
      (Ideal.mul_mem_right qg P.1 (hWP_ev P))).mp (by rw [← hdiv]; exact hgen P.1 P.2 h hh)⟩
  choose qGen RGen hdivGen hRGen_mem using hdiv_gen
  choose eP MP AsepP BsepP UP dP cSepP cWP hdP hcSepP hcWP hMP_deg hMP_lead
    hdeg_tower hMP_irr hsep_mod hW_mod hH_iff using fun P : S =>
      exists_cleared_minpoly_gen (O := O) (A := A) (B := B)
        (firstEmbed q m) (firstEmbed q (m + 1)) ι (initEmbed_comp_firstEmbed q m) zlast
        P.1 (hprime P.1 P.2) (hdisj P.1 P.2) (hproj_prime P.1 P.2) (hproj_disj P.1 P.2)
        (kP P) (aP P) (hWP_mem P) (weierstrass_div_germ (aP P) (haP P))
  choose VGen cRGen hcRGen hRGen_mod using fun g : GenIdx => (hH_iff g.1 (RGen g)).mp (hRGen_mem g)
  let PairIdx := {p : S × S // p.1 ≠ p.2 ∧ proj p.1.1 = proj p.2.1}
  choose C1Pair C2Pair cCPair hcCPair hpair_mod using fun p : PairIdx =>
    exists_cleared_coprime_gen (A := A) (B := B) ι zlast p.1.1.1 p.1.2.1
      (hprime p.1.1.1 p.1.1.2) (hprime p.1.2.1 p.1.2.2) (fun h => p.2.1 (Subtype.ext h))
      (hproj_prime p.1.1.1 p.1.1.2) p.2.2 (WP_poly p.1.1) (WP_poly p.1.2)
      (hWP_ev p.1.1) (hWP_ev p.1.2)
      (weierstrass_div_poly_germ (aP p.1.1) (haP p.1.1))
      (weierstrass_div_poly_germ (aP p.1.2) (haP p.1.2))
      (MP p.1.1) (MP p.1.2) (hMP_irr p.1.1) (hMP_irr p.1.2)
      (hH_iff p.1.1) (hH_iff p.1.2)
  let DQ : S' → A := fun Q =>
    (∏ P : S, if proj P.1 = Q.1 then dP P * cSepP P * cWP P else 1) *
    (∏ g : GenIdx, if proj g.1.1 = Q.1 then cRGen g else 1) *
    (∏ p : PairIdx, if proj p.1.1.1 = Q.1 then cCPair p else 1)
  have hDQ : ∀ Q : S', DQ Q ∉ Q.1 := fun Q => by
    have hQp := hS'_prime Q.1 Q.2
    have h1not : (1 : A) ∉ Q.1 := fun h1 => hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q.1 h1 isUnit_one)
    have hp1 := prime_prod_notMem hQp (Finset.univ : Finset S)
      (fun P => if proj P.1 = Q.1 then dP P * cSepP P * cWP P else 1) fun P _ => by
        split_ifs with h
        · rw [← h]; intro hm
          rcases (hproj_prime P.1 P.2).mem_or_mem hm with h12 | h3
          · exact ((hproj_prime P.1 P.2).mem_or_mem h12).elim (hdP P) (hcSepP P)
          · exact hcWP P h3
        · exact h1not
    have hp2 := prime_prod_notMem hQp (Finset.univ : Finset GenIdx)
      (fun g => if proj g.1.1 = Q.1 then cRGen g else 1) fun g _ => by
        by_cases h : proj g.1.1 = Q.1
        · rw [if_pos h, ← h]; exact hcRGen g
        · rw [if_neg h]; exact h1not
    have hp3 := prime_prod_notMem hQp (Finset.univ : Finset PairIdx)
      (fun p => if proj p.1.1.1 = Q.1 then cCPair p else 1) fun p _ => by
        by_cases h : proj p.1.1.1 = Q.1
        · rw [if_pos h, ← h]; exact hcCPair p
        · rw [if_neg h]; exact h1not
    exact fun hm => (hQp.mem_or_mem hm).elim (fun h12 => (hQp.mem_or_mem h12).elim hp1 hp2) hp3
  choose ψQ yQ hψQ hnormQ using fun Q : S' =>
    norm_down_to_base Q.1 (hS'_prime Q.1 Q.2) (hS'_disj Q.1 Q.2) (hS'_fin Q.1 Q.2) (hDQ Q)
  exact ⟨fun P hP => ⟨hproj_prime P hP, hproj_disj P hP⟩,
    hS'_prime, hS'_disj, hS'_fin,
    kP, eP, aP, qGen, RGen, VGen, MP, AsepP, BsepP, UP, C1Pair, C2Pair,
    dP, cSepP, cWP, cRGen, cCPair, ψQ, yQ,
    haP, hdivGen, hMP_deg, hMP_lead, fun P _ _ => hdeg_tower P,
    hsep_mod, hW_mod, hRGen_mod, hpair_mod, hψQ, hnormQ⟩

lemma ball_mul_prod_lift {q : ℕ} {δ r' r₅ : ℝ} {ι : Type*} [Fintype ι]
    (hδ : 0 < δ) (hr' : 0 < r') (hr'δ : r' ≤ δ) (hr'5 : r' ≤ r₅)
    (Φ : BallHolomorphic q δ) (hΦ : ballToGermRingHom hδ Φ ≠ 0)
    (ψ : ι → HolomorphicGerm q) (hψ : ∀ i, ψ i ≠ 0)
    (fψ : ι → (Fin q → ℂ) → ℂ)
    (hfψ_d : ∀ i, DifferentiableOn ℂ (fψ i) (ball 0 r₅))
    (hfψ_g : ∀ i, (fψ i : Filter.Germ (nhds (0 : Fin q → ℂ)) ℂ) = (ψ i).1) :
    ∃ Φ' : BallHolomorphic q r',
      (∀ w : Fin q → ℂ, Φ'.1 w = Φ.1 w * ∏ i : ι, fψ i w) ∧
      ballToGermRingHom hr' Φ' ≠ 0 := by
  classical
  let g : ι → BallHolomorphic q r' := fun i => ⟨fψ i, (hfψ_d i).mono (ball_subset_ball hr'5)⟩
  let Φ' : BallHolomorphic q r' := ⟨Φ.1, Φ.2.mono (ball_subset_ball hr'δ)⟩ * ∏ i : ι, g i
  refine ⟨Φ', fun w => ?_, ?_⟩
  · change (ballEvalRingHom (r := r') w) Φ' = _
    simp only [Φ', map_mul, map_prod]
    rfl
  · simp only [Φ', map_mul, map_prod]
    have h1 : ballToGermRingHom hr' ⟨Φ.1, Φ.2.mono (ball_subset_ball hr'δ)⟩ =
        ballToGermRingHom hδ Φ := Subtype.ext rfl
    rw [h1]
    refine mul_ne_zero hΦ ?_
    have heq : (∏ i : ι, ballToGermRingHom hr' (g i)) = ∏ i : ι, ψ i :=
      Finset.prod_congr rfl fun i _ => Subtype.ext (hfψ_g i)
    rw [heq]
    have hpr : ∀ s : Finset ι, (∏ i ∈ s, ψ i) ≠ 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih => rw [Finset.prod_insert his]; exact mul_ne_zero (hψ i) ih
    exact hpr Finset.univ

noncomputable def ballCoeffSet {n : ℕ} {r : ℝ}
    (E : (BallHolomorphic n r)[X]) : Finset (BallHolomorphic n r) := by
  classical
  exact (Finset.range (E.natDegree + 1)).image fun t => E.coeff t

lemma ballCoeffSet_mem {n : ℕ} {r : ℝ} (hr : 0 < r)
    (E : (BallHolomorphic n r)[X]) (Q : Ideal (HolomorphicGerm n))
    (hall : ∀ t, (E.map (ballToGermRingHom hr)).coeff t ∈ Q) :
    ∀ h ∈ ballCoeffSet E, ballToGermRingHom hr h ∈ Q := by
  classical
  intro h hh
  unfold ballCoeffSet at hh
  rcases Finset.mem_image.mp hh with ⟨t, _, rfl⟩
  rw [← Polynomial.coeff_map]; exact hall t

lemma ballCoeffSet_eval_zero {n : ℕ} {r : ℝ}
    (E : (BallHolomorphic n r)[X]) (x : Fin n → ℂ)
    (hall : ∀ h ∈ ballCoeffSet E, h.1 x = 0) :
    E.map (ballEvalRingHom (r := r) x) = 0 := by
  classical
  ext t
  rw [Polynomial.coeff_map, Polynomial.coeff_zero]
  by_cases ht : t < E.natDegree + 1
  · refine hall (E.coeff t) ?_
    unfold ballCoeffSet
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl

lemma ball_eq_pt_of_germ_eq {n : ℕ} {r : ℝ} (hr : 0 < r)
    (a b : BallHolomorphic n r)
    (h : ballToGermRingHom hr a = ballToGermRingHom hr b)
    {x : Fin n → ℂ} (hx : x ∈ ball 0 r) : a.1 x = b.1 x := by
  have hev : (fun u => a.1 u - b.1 u) =ᶠ[nhds 0] 0 := by
    filter_upwards [Filter.Germ.coe_eq.mp (congrArg Subtype.val h)] with u hu
    exact sub_eq_zero.mpr hu
  exact sub_eq_zero.mp
    (eqOn_zero_ball_of_eventuallyEq_zero_at (mem_ball_self hr) (a.2.sub b.2) hev hx)

lemma ball_prod3_eval_eq {n : ℕ} {r : ℝ} {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (pa : α → Prop) [DecidablePred pa] (fa : α → BallHolomorphic n r)
    (pb : β → Prop) [DecidablePred pb] (fb : β → BallHolomorphic n r)
    (pc : γ → Prop) [DecidablePred pc] (fc : γ → BallHolomorphic n r)
    (x : Fin n → ℂ) :
    (((∏ a : α, if pa a then fa a else 1) *
      (∏ b : β, if pb b then fb b else 1) *
      (∏ c : γ, if pc c then fc c else 1) : BallHolomorphic n r)).1 x =
    (∏ a : α, if pa a then (fa a).1 x else 1) *
    (∏ b : β, if pb b then (fb b).1 x else 1) *
    (∏ c : γ, if pc c then (fc c).1 x else 1) := by
  let φ := ballEvalRingHom (r := r) x
  have hφ : ∀ f : BallHolomorphic n r, f.1 x = φ f := fun _ => rfl
  rw [hφ, map_mul, map_mul, map_prod, map_prod, map_prod]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      by_cases h : pa a
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h, map_one]
    · refine Finset.prod_congr rfl fun b _ => ?_
      by_cases h : pb b
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h, map_one]
  · refine Finset.prod_congr rfl fun c _ => ?_
    by_cases h : pc c
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, map_one]

lemma ball_prod3_germ_eq {n : ℕ} {r : ℝ} (hr : 0 < r)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (pa : α → Prop) [DecidablePred pa] (fa : α → BallHolomorphic n r) (ga : α → HolomorphicGerm n)
    (ha : ∀ a, pa a → ballToGermRingHom hr (fa a) = ga a)
    (pb : β → Prop) [DecidablePred pb] (fb : β → BallHolomorphic n r) (gb : β → HolomorphicGerm n)
    (hb : ∀ b, pb b → ballToGermRingHom hr (fb b) = gb b)
    (pc : γ → Prop) [DecidablePred pc] (fc : γ → BallHolomorphic n r) (gc : γ → HolomorphicGerm n)
    (hc : ∀ c, pc c → ballToGermRingHom hr (fc c) = gc c) :
    ballToGermRingHom hr
      ((∏ a : α, if pa a then fa a else 1) *
       (∏ b : β, if pb b then fb b else 1) *
       (∏ c : γ, if pc c then fc c else 1)) =
    (∏ a : α, if pa a then ga a else 1) *
    (∏ b : β, if pb b then gb b else 1) *
    (∏ c : γ, if pc c then gc c else 1) := by
  simp only [map_mul, map_prod]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      split_ifs with h
      · exact ha a h
      · exact map_one _
    · refine Finset.prod_congr rfl fun b _ => ?_
      split_ifs with h
      · exact hb b h
      · exact map_one _
  · refine Finset.prod_congr rfl fun c _ => ?_
    split_ifs with h
    · exact hc c h
    · exact map_one _

lemma ball_esep_mk {n : ℕ} {r : ℝ} (hr : 0 < r)
    (pA pM pB : (BallHolomorphic n r)[X]) (sc : BallHolomorphic n r)
    {A M B : (HolomorphicGerm n)[X]} {c : HolomorphicGerm n}
    (hA : pA.map (ballToGermRingHom hr) = A) (hM : pM.map (ballToGermRingHom hr) = M)
    (hB : pB.map (ballToGermRingHom hr) = B) (hc : ballToGermRingHom hr sc = c)
    {Q : Ideal (HolomorphicGerm n)}
    (hmod : ∀ t, (A * M + B * M.derivative - Polynomial.C c).coeff t ∈ Q) :
    ∃ E : (BallHolomorphic n r)[X],
      (∀ x : Fin n → ℂ, E.map (ballEvalRingHom (r := r) x) = 0 →
        pA.map (ballEvalRingHom (r := r) x) * pM.map (ballEvalRingHom (r := r) x) +
        pB.map (ballEvalRingHom (r := r) x) * (pM.map (ballEvalRingHom (r := r) x)).derivative =
        Polynomial.C (sc.1 x)) ∧
      (∀ t, (E.map (ballToGermRingHom hr)).coeff t ∈ Q) := by
  refine ⟨pA * pM + pB * pM.derivative - Polynomial.C sc, fun x hx => ?_, fun t => ?_⟩
  · apply sub_eq_zero.mp
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, ← Polynomial.derivative_map] at hx
    exact hx
  · have hm : (pA * pM + pB * pM.derivative - Polynomial.C sc).map (ballToGermRingHom hr) =
        A * M + B * M.derivative - Polynomial.C c := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_C, ← Polynomial.derivative_map, hA, hM, hB, hc]
    rw [hm]; exact hmod t

lemma ball_ediv_mk {n : ℕ} {r r₃ : ℝ} (hr : 0 < r)
    (res : BallHolomorphic n r₃ →+* BallHolomorphic n r)
    (hres : ∀ (f : BallHolomorphic n r₃) (x : Fin n → ℂ), (res f).1 x = f.1 x)
    (sc : BallHolomorphic n r) (pW : (BallHolomorphic n r₃)[X])
    (pM pU : (BallHolomorphic n r)[X])
    {c : HolomorphicGerm n} {W M U : (HolomorphicGerm n)[X]}
    (hc : ballToGermRingHom hr sc = c) (hW : (pW.map res).map (ballToGermRingHom hr) = W)
    (hM : pM.map (ballToGermRingHom hr) = M) (hU : pU.map (ballToGermRingHom hr) = U)
    {Q : Ideal (HolomorphicGerm n)}
    (hmod : ∀ t, (Polynomial.C c * W - M * U).coeff t ∈ Q) :
    ∃ E : (BallHolomorphic n r)[X],
      (∀ (x : Fin n → ℂ) (ζ : ℂ), sc.1 x ≠ 0 →
        E.map (ballEvalRingHom (r := r) x) = 0 →
        Polynomial.eval ζ (pM.map (ballEvalRingHom (r := r) x)) = 0 →
        Polynomial.eval ζ (pW.map (ballEvalRingHom (r := r₃) x)) = 0) ∧
      (∀ t, (E.map (ballToGermRingHom hr)).coeff t ∈ Q) := by
  refine ⟨Polynomial.C sc * pW.map res - pM * pU,
    fun x ζ hc0 hE hm => ballPoly_eval_zero_of_mul_sub res hres sc pW pM pU x ζ hc0 hE hm,
    fun t => ?_⟩
  have hm : (Polynomial.C sc * pW.map res - pM * pU).map (ballToGermRingHom hr) =
      Polynomial.C c * W - M * U := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hc, hW, hM, hU]
  rw [hm]; exact hmod t

lemma ball_epair_mk {n : ℕ} {r : ℝ} (hr : 0 < r)
    (pC₁ pM₁ pC₂ pM₂ : (BallHolomorphic n r)[X]) (sc : BallHolomorphic n r)
    {C₁ M₁ C₂ M₂ : (HolomorphicGerm n)[X]} {c : HolomorphicGerm n}
    (hC₁ : pC₁.map (ballToGermRingHom hr) = C₁) (hM₁ : pM₁.map (ballToGermRingHom hr) = M₁)
    (hC₂ : pC₂.map (ballToGermRingHom hr) = C₂) (hM₂ : pM₂.map (ballToGermRingHom hr) = M₂)
    (hc : ballToGermRingHom hr sc = c)
    {Q : Ideal (HolomorphicGerm n)}
    (hmod : ∀ t, (C₁ * M₁ + C₂ * M₂ - Polynomial.C c).coeff t ∈ Q) :
    ∃ E : (BallHolomorphic n r)[X],
      (∀ (x : Fin n → ℂ) (ζ : ℂ), sc.1 x ≠ 0 →
        E.map (ballEvalRingHom (r := r) x) = 0 →
        Polynomial.eval ζ (pM₁.map (ballEvalRingHom (r := r) x)) = 0 →
        Polynomial.eval ζ (pM₂.map (ballEvalRingHom (r := r) x)) = 0 → False) ∧
      (∀ t, (E.map (ballToGermRingHom hr)).coeff t ∈ Q) := by
  refine ⟨pC₁ * pM₁ + pC₂ * pM₂ - Polynomial.C sc, fun x ζ hc0 hE h1 h2 => ?_, fun t => ?_⟩
  · have hev := congrArg (Polynomial.eval ζ) hE
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, h1, h2, mul_zero, add_zero, zero_sub, neg_eq_zero] at hev
    exact hc0 hev
  · have hm : (pC₁ * pM₁ + pC₂ * pM₂ - Polynomial.C sc).map (ballToGermRingHom hr) =
        C₁ * M₁ + C₂ * M₂ - Polynomial.C c := by
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        hC₁, hM₁, hC₂, hM₂, hc]
    rw [hm]; exact hmod t

lemma ball_gen4_mem {n : ℕ} {r : ℝ} (hr : 0 < r)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq (BallHolomorphic n r)]
    (Q : Ideal (HolomorphicGerm n))
    (u₀ : BallHolomorphic n r) (hu₀ : ballToGermRingHom hr u₀ ∈ Q)
    (pa : α → Prop) [DecidablePred pa] (Ea₁ Ea₂ : α → (BallHolomorphic n r)[X])
    (ha₁ : ∀ a, pa a → ∀ t, ((Ea₁ a).map (ballToGermRingHom hr)).coeff t ∈ Q)
    (ha₂ : ∀ a, pa a → ∀ t, ((Ea₂ a).map (ballToGermRingHom hr)).coeff t ∈ Q)
    (pb : β → Prop) [DecidablePred pb] (Eb : β → (BallHolomorphic n r)[X])
    (hb : ∀ b, pb b → ∀ t, ((Eb b).map (ballToGermRingHom hr)).coeff t ∈ Q)
    (pc : γ → Prop) [DecidablePred pc] (Ec : γ → (BallHolomorphic n r)[X])
    (hc : ∀ c, pc c → ∀ t, ((Ec c).map (ballToGermRingHom hr)).coeff t ∈ Q) :
    ∀ h ∈ ({u₀} ∪
      (Finset.univ.filter pa).biUnion (fun a => ballCoeffSet (Ea₁ a) ∪ ballCoeffSet (Ea₂ a)) ∪
      (Finset.univ.filter pb).biUnion (fun b => ballCoeffSet (Eb b)) ∪
      (Finset.univ.filter pc).biUnion (fun c => ballCoeffSet (Ec c))),
      ballToGermRingHom hr h ∈ Q := by
  intro h hh
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and] at hh
  rcases hh with ((rfl | ⟨a, hpa, h1 | h2⟩) | ⟨b, hpb, h3⟩) | ⟨c, hpc, h4⟩
  · exact hu₀
  · exact ballCoeffSet_mem hr (Ea₁ a) Q (ha₁ a hpa) h h1
  · exact ballCoeffSet_mem hr (Ea₂ a) Q (ha₂ a hpa) h h2
  · exact ballCoeffSet_mem hr (Eb b) Q (hb b hpb) h h3
  · exact ballCoeffSet_mem hr (Ec c) Q (hc c hpc) h h4

lemma ball_gen4_mk {n : ℕ} {r : ℝ} (hr : 0 < r)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (S' : Finset (Ideal (HolomorphicGerm n)))
    (normEq : S' → BallHolomorphic n r)
    (hnorm : ∀ Q : S', ballToGermRingHom hr (normEq Q) ∈ Q.1)
    (pa : α → Ideal (HolomorphicGerm n)) (Ea₁ Ea₂ : α → (BallHolomorphic n r)[X])
    (ha₁ : ∀ a t, ((Ea₁ a).map (ballToGermRingHom hr)).coeff t ∈ pa a)
    (ha₂ : ∀ a t, ((Ea₂ a).map (ballToGermRingHom hr)).coeff t ∈ pa a)
    (pb : β → Ideal (HolomorphicGerm n)) (Eb : β → (BallHolomorphic n r)[X])
    (hb : ∀ b t, ((Eb b).map (ballToGermRingHom hr)).coeff t ∈ pb b)
    (pc : γ → Ideal (HolomorphicGerm n)) (Ec : γ → (BallHolomorphic n r)[X])
    (hc : ∀ c t, ((Ec c).map (ballToGermRingHom hr)).coeff t ∈ pc c) :
    ∃ gen' : ∀ Q ∈ S', Finset (BallHolomorphic n r),
      (∀ Q : S', normEq Q ∈ gen' Q.1 Q.2) ∧
      (∀ (a : α) (hQ : pa a ∈ S'), ballCoeffSet (Ea₁ a) ⊆ gen' (pa a) hQ) ∧
      (∀ (a : α) (hQ : pa a ∈ S'), ballCoeffSet (Ea₂ a) ⊆ gen' (pa a) hQ) ∧
      (∀ (b : β) (hQ : pb b ∈ S'), ballCoeffSet (Eb b) ⊆ gen' (pb b) hQ) ∧
      (∀ (c : γ) (hQ : pc c ∈ S'), ballCoeffSet (Ec c) ⊆ gen' (pc c) hQ) ∧
      (∀ Q (hQ : Q ∈ S'), ∀ h ∈ gen' Q hQ, ballToGermRingHom hr h ∈ Q) := by
  classical
  exact ⟨fun Q hQ =>
      {normEq ⟨Q, hQ⟩} ∪
      (Finset.univ.filter fun a : α => pa a = Q).biUnion
        (fun a => ballCoeffSet (Ea₁ a) ∪ ballCoeffSet (Ea₂ a)) ∪
      (Finset.univ.filter fun b : β => pb b = Q).biUnion (fun b => ballCoeffSet (Eb b)) ∪
      (Finset.univ.filter fun c : γ => pc c = Q).biUnion (fun c => ballCoeffSet (Ec c)),
    fun _ => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_singleton_self _))),
    fun a _ _ hh => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩, Finset.mem_union_left _ hh⟩))),
    fun a _ _ hh => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩, Finset.mem_union_right _ hh⟩))),
    fun b _ _ hh => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩, hh⟩)),
    fun c _ _ hh => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩, hh⟩),
    fun Q hQ => ball_gen4_mem hr Q (normEq ⟨Q, hQ⟩) (hnorm ⟨Q, hQ⟩)
      (fun a : α => pa a = Q) Ea₁ Ea₂ (fun a h t => h ▸ ha₁ a t) (fun a h t => h ▸ ha₂ a t)
      (fun b : β => pb b = Q) Eb (fun b h t => h ▸ hb b t)
      (fun c : γ => pc c = Q) Ec (fun c h t => h ▸ hc c t)⟩

lemma ball_norm_lift_mk {q m : ℕ} {r' r₅ : ℝ} (hr' : 0 < r') (hr'5 : r' ≤ r₅)
    (ψ : HolomorphicGerm q) (fψ : (Fin q → ℂ) → ℂ)
    (hfψ_d : DifferentiableOn ℂ fψ (ball 0 r₅))
    (hfψ_g : (fψ : Filter.Germ (nhds (0 : Fin q → ℂ)) ℂ) = ψ.1)
    (dB yB : BallHolomorphic (q + m) r') {D y : HolomorphicGerm (q + m)}
    (hd : ballToGermRingHom hr' dB = D) (hy : ballToGermRingHom hr' yB = y)
    {Q : Ideal (HolomorphicGerm (q + m))}
    (hmem : firstEmbed q m ψ + D * y ∈ Q) :
    ∃ u : BallHolomorphic (q + m) r',
      (∀ (w : Fin q → ℂ) (z' : Fin m → ℂ),
        fψ w ≠ 0 → u.1 (Fin.addCases w z') = 0 → dB.1 (Fin.addCases w z') ≠ 0) ∧
      ballToGermRingHom hr' u ∈ Q := by
  let fL : BallHolomorphic (q + m) r' :=
    ⟨fun x => fψ (fun j => x (Fin.castAdd m j)),
     (hfψ_d.mono (ball_subset_ball hr'5)).comp
       (differentiable_pi.mpr fun j => differentiable_apply (Fin.castAdd m j)).differentiableOn
       fun x hx => by
         rw [mem_ball_zero_iff] at hx ⊢
         rw [pi_norm_lt_iff hr']; intro j; exact (norm_le_pi_norm x _).trans_lt hx⟩
  have hfL : ballToGermRingHom hr' fL = firstEmbed q m ψ :=
    Subtype.ext ((compAlgHom_coe _ isOpen_univ (Set.mem_univ _)
      (differentiable_pi.mpr fun j : Fin q => differentiable_apply (Fin.castAdd m j)).differentiableOn
      rfl ψ fψ hfψ_g).symm)
  refine ⟨fL + dB * yB, fun w z' hfw hu hd0 => ?_, ?_⟩
  · change fψ (fun j => (Fin.addCases w z' : Fin (q + m) → ℂ) (Fin.castAdd m j)) +
      dB.1 (Fin.addCases w z') * yB.1 (Fin.addCases w z') = 0 at hu
    have hxw : (fun j : Fin q => (Fin.addCases w z' : Fin (q + m) → ℂ) (Fin.castAdd m j)) = w := by
      ext j; simp
    rw [hxw, hd0, zero_mul, add_zero] at hu; exact hfw hu
  · simp only [map_add, map_mul, hfL, hd, hy]; exact hmem

lemma ball_prod3_factors_nz {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq δ]
    (pa : α → δ) (va₁ va₂ va₃ : α → ℂ)
    (pb : β → δ) (vb : β → ℂ)
    (pc : γ → δ) (vc : γ → ℂ) (q₀ : δ)
    (hnz : (∏ a : α, if pa a = q₀ then va₁ a * va₂ a * va₃ a else 1) *
      (∏ b : β, if pb b = q₀ then vb b else 1) *
      (∏ c : γ, if pc c = q₀ then vc c else 1) ≠ 0) :
    (∀ a : α, pa a = q₀ → va₁ a ≠ 0 ∧ va₂ a ≠ 0 ∧ va₃ a ≠ 0) ∧
    (∀ b : β, pb b = q₀ → vb b ≠ 0) ∧
    (∀ c : γ, pc c = q₀ → vc c ≠ 0) := by
  have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hnz).1).1
  have h2 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hnz).1).2
  have h3 := (mul_ne_zero_iff.mp hnz).2
  refine ⟨fun a ha => ?_, fun b hb h0 => h2 (Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb, h0])),
    fun c hc h0 => h3 (Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc, h0]))⟩
  have hfa : va₁ a * va₂ a * va₃ a ≠ 0 := fun h0 =>
    h1 (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha, h0]))
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hfa).1).1,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hfa).1).2, (mul_ne_zero_iff.mp hfa).2⟩

lemma ball_mPoly_card_roots {n : ℕ} {r : ℝ}
    (pM pA pB : (BallHolomorphic n r)[X]) (sc : BallHolomorphic n r)
    (e : ℕ) (hdeg_le : pM.natDegree ≤ e) (x : Fin n → ℂ)
    (hd_nz : (pM.coeff e).1 x ≠ 0) (hc_nz : sc.1 x ≠ 0)
    (hbez : pA.map (ballEvalRingHom (r := r) x) * pM.map (ballEvalRingHom (r := r) x) +
      pB.map (ballEvalRingHom (r := r) x) * (pM.map (ballEvalRingHom (r := r) x)).derivative =
      Polynomial.C (sc.1 x)) :
    (pM.map (ballEvalRingHom (r := r) x)).roots.toFinset.card = e ∧
    pM.map (ballEvalRingHom (r := r) x) ≠ 0 := by
  classical
  have hm_deg : (pM.map (ballEvalRingHom (r := r) x)).natDegree = e :=
    le_antisymm (Polynomial.natDegree_map_le.trans hdeg_le)
      (Polynomial.le_natDegree_of_ne_zero (by rwa [Polynomial.coeff_map]))
  have hm_nz : pM.map (ballEvalRingHom (r := r) x) ≠ 0 := fun h0 => hd_nz (by
    have h0c := congrArg (fun p : ℂ[X] => p.coeff e) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0c
    exact h0c)
  exact ⟨(card_roots_toFinset_of_bezout_deriv hc_nz hbez).trans hm_deg, hm_nz⟩

lemma snoc_biUnion_finish {q m : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r r' ρ δ : ℝ} (hr : 0 < r) (hr'δ : r' ≤ δ) (hr'ρ : r' ≤ ρ) (hρr : ρ < r)
    (S : Finset α) (proj : α → β)
    (deg : ∀ P ∈ S, ℕ) (deg' : ∀ Q ∈ S.image proj, ℕ) (eP : S → ℕ)
    (htower : ∀ P : S, deg P.1 P.2 =
      deg' (proj P.1) (Finset.mem_image_of_mem proj P.2) * eP P)
    (prop : ∀ P ∈ S, (Fin q → ℂ) → (Fin (m + 1) → ℂ) → Prop)
    (w : Fin q → ℂ) (hw : w ∈ ball (0 : Fin q → ℂ) r')
    (hΦw : (Fin q → ℂ) → Prop) (hΦ : hΦw w)
    (Z' : ∀ Q ∈ S.image proj, Finset (Fin m → ℂ))
    (hZ'card : ∀ Q (hQ : Q ∈ S.image proj), deg' Q hQ ≤ (Z' Q hQ).card)
    (hZ'ball : ∀ Q (hQ : Q ∈ S.image proj), ∀ z' ∈ Z' Q hQ, z' ∈ ball (0 : Fin m → ℂ) r')
    (hZ'disj : ∀ Q₁ (hQ₁ : Q₁ ∈ S.image proj) Q₂ (hQ₂ : Q₂ ∈ S.image proj),
      Q₁ ≠ Q₂ → Disjoint (Z' Q₁ hQ₁) (Z' Q₂ hQ₂))
    (rootsAt : S → (Fin m → ℂ) → Finset ℂ)
    (hfiber : ∀ (P : S) (z' : Fin m → ℂ),
      z' ∈ Z' (proj P.1) (Finset.mem_image_of_mem proj P.2) →
      (rootsAt P z').card = eP P ∧
      (∀ ζ ∈ rootsAt P z', ‖ζ‖ < ρ ∧ prop P.1 P.2 w (Fin.snoc z' ζ)) ∧
      (∀ P₂ : S, P ≠ P₂ → proj P.1 = proj P₂.1 → Disjoint (rootsAt P z') (rootsAt P₂ z'))) :
    ∃ (w₀ : Fin q → ℂ) (_ : w₀ ∈ ball (0 : Fin q → ℂ) δ)
      (Z : ∀ P ∈ S, Finset (Fin (m + 1) → ℂ)),
      hΦw w₀ ∧
      (∀ P (hP : P ∈ S), deg P hP ≤ (Z P hP).card ∧
        ∀ z ∈ Z P hP, z ∈ ball (0 : Fin (m + 1) → ℂ) r ∧ prop P hP w₀ z) ∧
      (∀ P₁ (hP₁ : P₁ ∈ S) P₂ (hP₂ : P₂ ∈ S), P₁ ≠ P₂ → Disjoint (Z P₁ hP₁) (Z P₂ hP₂)) := by
  classical
  let Z : ∀ P ∈ S, Finset (Fin (m + 1) → ℂ) := fun P hP =>
    (Z' (proj P) (Finset.mem_image_of_mem proj hP)).biUnion fun z' =>
      (rootsAt ⟨P, hP⟩ z').image fun ζ => (Fin.snoc z' ζ : Fin (m + 1) → ℂ)
  refine ⟨w, ball_subset_ball hr'δ hw, Z, hΦ, fun P hP => ⟨?_, ?_⟩,
    fun P₁ hP₁ P₂ hP₂ hne => ?_⟩
  · have hQ : proj P ∈ S.image proj := Finset.mem_image_of_mem proj hP
    have hcard_bi : (Z P hP).card =
        ∑ z' ∈ Z' (proj P) hQ, (rootsAt ⟨P, hP⟩ z').card := by
      dsimp only [Z]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z' _ => Finset.card_image_of_injective _ fun a b hab => ?_
        have := congrFun hab (Fin.last m); simpa using this
      · intro z₁ _ z₂ _ h12
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
        rcases Finset.mem_image.mp hu₁ with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨b, _, heq⟩
        apply h12; ext i
        have := congrFun heq.symm i.castSucc; simpa using this
    rw [hcard_bi, Finset.sum_congr rfl fun z' hz' => (hfiber ⟨P, hP⟩ z' hz').1,
      Finset.sum_const, smul_eq_mul, htower ⟨P, hP⟩]
    exact Nat.mul_le_mul_right _ (hZ'card (proj P) hQ)
  · intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨z', hz', hzi⟩
    rcases Finset.mem_image.mp hzi with ⟨ζ, hζ, rfl⟩
    obtain ⟨hζn, hvan⟩ := (hfiber ⟨P, hP⟩ z' hz').2.1 ζ hζ
    have hz'n : ‖z'‖ < r :=
      (mem_ball_zero_iff.mp (hZ'ball (proj P) (Finset.mem_image_of_mem proj hP) z' hz')).trans
        (hr'ρ.trans_lt hρr)
    refine ⟨?_, hvan⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]; intro i
    exact Fin.lastCases (by simp; linarith)
      (fun j => by simp; exact (norm_le_pi_norm z' j).trans_lt hz'n) i
  · rw [Finset.disjoint_left]; intro z hz₁ hz₂
    rcases Finset.mem_biUnion.mp hz₁ with ⟨z₁, hz₁', hzi₁⟩
    rcases Finset.mem_biUnion.mp hz₂ with ⟨z₂, hz₂', hzi₂⟩
    rcases Finset.mem_image.mp hzi₁ with ⟨ζ₁, hζ₁, rfl⟩
    rcases Finset.mem_image.mp hzi₂ with ⟨ζ₂, hζ₂, heq⟩
    have hz12 : z₁ = z₂ := by ext j; have := congrFun heq.symm j.castSucc; simpa using this
    have hζ12 : ζ₁ = ζ₂ := by have := congrFun heq.symm (Fin.last m); simpa using this
    subst hz12; subst hζ12
    by_cases hsame : proj P₁ = proj P₂
    · exact Finset.disjoint_left.mp
        ((hfiber ⟨P₁, hP₁⟩ z₁ hz₁').2.2 ⟨P₂, hP₂⟩ (fun h => hne (congrArg Subtype.val h)) hsame)
        hζ₁ hζ₂
    · exact Finset.disjoint_left.mp
        (hZ'disj (proj P₁) (Finset.mem_image_of_mem proj hP₁)
          (proj P₂) (Finset.mem_image_of_mem proj hP₂) hsame)
        hz₁' hz₂'

theorem generic_fiber_card_ge : ∀ (m : ℕ) {q : ℕ}
    (S : Finset (Ideal (HolomorphicGerm (q + m))))
    (hprime : ∀ P ∈ S, P.IsPrime)
    (hdisj : ∀ P ∈ S, ∀ a : HolomorphicGerm q, a ≠ 0 → firstEmbed q m a ∉ P)
    (_ : ∀ P ∈ S,
      letI : Algebra (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ P) :=
        ((Ideal.Quotient.mk P).comp (firstEmbed q m).toRingHom).toAlgebra
      Module.Finite (HolomorphicGerm q) (HolomorphicGerm (q + m) ⧸ P))
    {r : ℝ} (hr : 0 < r)
    (gen : ∀ P ∈ S, Finset (BallHolomorphic (q + m) r))
    (_ : ∀ P (hP : P ∈ S), ∀ h ∈ gen P hP, ballToGermRingHom hr h ∈ P)
    {δ : ℝ} (hδ : 0 < δ) (_ : δ ≤ r)
    (Φ : BallHolomorphic q δ) (_ : ballToGermRingHom hδ Φ ≠ 0),
    ∃ (w : Fin q → ℂ) (_ : w ∈ ball (0 : Fin q → ℂ) δ)
      (Z : ∀ P ∈ S, Finset (Fin m → ℂ)),
      Φ.1 w ≠ 0 ∧
      (∀ P (hP : P ∈ S), primeDeg P (hprime P hP) (hdisj P hP) ≤ (Z P hP).card ∧
        ∀ z ∈ Z P hP, z ∈ ball (0 : Fin m → ℂ) r ∧
          ∀ h ∈ gen P hP, h.1 (Fin.addCases w z) = 0) ∧
      (∀ P₁ (hP₁ : P₁ ∈ S) P₂ (hP₂ : P₂ ∈ S), P₁ ≠ P₂ → Disjoint (Z P₁ hP₁) (Z P₂ hP₂)) := by
  intro m
  induction m with
  | zero =>
    intro q S hprime hdisj _ r hr gen hgen δ hδ hδr Φ hΦ
    classical
    -- Pick `w ∈ ball 0 δ` with `Φ.1 w ≠ 0`
    have hw_ex : ∃ w ∈ ball (0 : Fin q → ℂ) δ, Φ.1 w ≠ 0 := by
      by_contra hall; push Not at hall
      apply hΦ; apply Subtype.ext
      exact Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) hall)
    rcases hw_ex with ⟨w, hw, hΦw⟩
    -- Every `P ∈ S` equals `⊥` since `firstEmbed q 0` is surjective and disjoint from `P`!
    have hPbot : ∀ P ∈ S, P = ⊥ := fun P hP => by
      rw [eq_bot_iff]; intro b hb
      rcases (firstEmbed_zero_bijective q).2 b with ⟨a, rfl⟩
      by_contra ha0
      exact hdisj P hP a (fun h => ha0 (by simp [h])) hb
    refine ⟨w, hw, fun _ _ => {0}, hΦw, fun P hP => ⟨?_, ?_⟩, fun P₁ hP₁ P₂ hP₂ hne =>
      absurd ((hPbot P₁ hP₁).trans (hPbot P₂ hP₂).symm) hne⟩
    · rw [Finset.card_singleton]
      exact finrank_over_domain_le_one_of_surj (firstEmbed q 0).toRingHom
        (firstEmbed_zero_bijective q).2 P (hprime P hP) (hdisj P hP)

    · intro z hz; rw [Finset.mem_singleton.mp hz]
      refine ⟨mem_ball_self hr, fun h hh => ?_⟩
      have h0 : ballToGermRingHom hr h = 0 := by
        have hm := hgen P hP h hh; rwa [hPbot P hP, Ideal.mem_bot] at hm
      have hev : h.1 =ᶠ[nhds (0 : Fin (q + 0) → ℂ)] 0 :=
        Filter.Germ.coe_eq.mp (congrArg Subtype.val h0)
      have heq0 := eqOn_zero_ball_of_eventuallyEq_zero_at (mem_ball_self hr) h.2 hev
      exact heq0 (addCases_mem_ball hr (ball_subset_ball hδr hw) (mem_ball_self hr))
  | succ m ih_m =>
    intro q S hprime hdisj hfin r hr gen hgen δ hδ hδr Φ hΦ
    classical
    let O := HolomorphicGerm q
    let A := HolomorphicGerm (q + m)
    let B := HolomorphicGerm (q + (m + 1))
    let ι : A →ₐ[ℂ] B := initEmbed (q + m)
    let proj : Ideal B → Ideal A := fun P => P.comap ι.toRingHom
    let S' : Finset (Ideal A) := S.image proj
    let GenIdx := Σ P : S, gen P.1 P.2
    let PairIdx := {p : S × S // p.1 ≠ p.2 ∧ proj p.1.1 = proj p.2.1}
    obtain ⟨hproj_pd, hS'_prime, hS'_disj, hS'_fin,
      kP, eP, aP, qGen, RGen, VGen, MP, AsepP, BsepP, UP, C1Pair, C2Pair,
      dP, cSepP, cWP, cRGen, cCPair, ψQ, yQ,
      haP, hdivGen, hMP_deg, hMP_lead, hdeg_tower_g,
      hsep_mod, hW_mod, hRGen_mod, hpair_mod, hψQ, hnormQ⟩ :=
      generic_fiber_alg_data S hprime hdisj hfin hr gen hgen
    have hproj_prime : ∀ P ∈ S, (proj P).IsPrime := fun P hP => (hproj_pd P hP).1
    have hproj_disj : ∀ P ∈ S, ∀ a : O, a ≠ 0 → firstEmbed q m a ∉ proj P :=
      fun P hP => (hproj_pd P hP).2
    have hdeg_tower : ∀ P : S,
        primeDeg P.1 (hprime P.1 P.2) (hdisj P.1 P.2) =
          primeDeg (proj P.1) (hproj_prime P.1 P.2) (hproj_disj P.1 P.2) * eP P :=
      fun P => hdeg_tower_g P (hproj_prime P.1 P.2) (hproj_disj P.1 P.2)
    let WP_poly : S → A[X] := fun P =>
      Polynomial.X ^ (kP P) + ∑ j : Fin (kP P), Polynomial.monomial (j : ℕ) (aP P j)
    let DQ : S' → A := fun Q =>
      (∏ P : S, if proj P.1 = Q.1 then dP P * cSepP P * cWP P else 1) *
      (∏ g : GenIdx, if proj g.1.1 = Q.1 then cRGen g else 1) *
      (∏ p : PairIdx, if proj p.1.1.1 = Q.1 then cCPair p else 1)
    -- Step D: Choose ONE common small radius `r₁ ∈ (0, min δ (r / 2)]` on which:
    -- (1) all polynomials `WP_poly P, MP P, AsepP P, BsepP P, UP P, RGen g, VGen g, C1Pair p, C2Pair p`
    --     and constants `dP, cSepP, cWP, cRGen, cCPair, firstEmbed ψQ + DQ * yQ, DQ, yQ` are represented;
    -- (2) all `ψQ` are represented on `ball 0 δ₁` (`0 < δ₁ ≤ r₁`);
    -- (3) for every `P : S` and `x ∈ ball 0 r₁`, every root `ζ ∈ ℂ` of `(WP_poly P)_x(ζ) = 0` obeys `‖ζ‖ < r / 2`;
    -- (4) for every `g : GenIdx`, `g.2.1 (Fin.snoc x ζ) = (WP_poly g.1)_x(ζ) * fqg(Fin.snoc x ζ) + (RGen g)_x(ζ)`
    --     holds pointwise whenever `x ∈ ball 0 r₁` and `‖ζ‖ < r₂` (so shrink root bound to `< min (r / 2) r₂`!).
    -- Represent `qGen g` first to get `r₂ ∈ (0, r / 2]`:
    obtain ⟨r₂, fqGen, hr₂, hr₂_le, hfqGen⟩ := exists_common_ball_rep qGen (half_pos hr)
    -- Lift all `A[X]` polynomials simultaneously on `ball 0 r₃` (`0 < r₃ ≤ min δ r₂`)!
    let PolyTag := (S × Fin 5) ⊕ (GenIdx × Fin 2) ⊕ (PairIdx × Fin 2) ⊕ S'
    have hex_allPoly : ∃ f : PolyTag → A[X],
        (∀ P, f (Sum.inl (P, 0)) = WP_poly P ∧ f (Sum.inl (P, 1)) = MP P ∧
          f (Sum.inl (P, 2)) = AsepP P ∧ f (Sum.inl (P, 3)) = BsepP P ∧
          f (Sum.inl (P, 4)) = UP P) ∧
        (∀ g, f (Sum.inr (Sum.inl (g, 0))) = RGen g ∧ f (Sum.inr (Sum.inl (g, 1))) = VGen g) ∧
        (∀ p, f (Sum.inr (Sum.inr (Sum.inl (p, 0)))) = C1Pair p ∧
          f (Sum.inr (Sum.inr (Sum.inl (p, 1)))) = C2Pair p) ∧
        (∀ Q, f (Sum.inr (Sum.inr (Sum.inr Q))) = Polynomial.C (DQ Q)) :=
      ⟨fun tag => match tag with
        | Sum.inl (P, i) =>
          if i.1 = 0 then WP_poly P else if i.1 = 1 then MP P
          else if i.1 = 2 then AsepP P else if i.1 = 3 then BsepP P else UP P
        | Sum.inr (Sum.inl (g, i)) => if i.1 = 0 then RGen g else VGen g
        | Sum.inr (Sum.inr (Sum.inl (p, i))) => if i.1 = 0 then C1Pair p else C2Pair p
        | Sum.inr (Sum.inr (Sum.inr Q)) => Polynomial.C (DQ Q),
       fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
       fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    obtain ⟨allPoly, haP0, haPg, haPp, haPQ⟩ := hex_allPoly
    obtain ⟨r₃, hr₃, hr₃_le, P', hP'⟩ :=
      exists_common_ball_lift_polys allPoly (lt_min hδ hr₂)
    let ScalTag := (S × Fin 2) ⊕ GenIdx ⊕ PairIdx ⊕ S'
    have hex_allScal : ∃ f : ScalTag → A,
        (∀ P, f (Sum.inl (P, 0)) = cSepP P ∧ f (Sum.inl (P, 1)) = cWP P) ∧
        (∀ g, f (Sum.inr (Sum.inl g)) = cRGen g) ∧
        (∀ p, f (Sum.inr (Sum.inr (Sum.inl p))) = cCPair p) ∧
        (∀ Q, f (Sum.inr (Sum.inr (Sum.inr Q))) = yQ Q) :=
      ⟨fun tag => match tag with
        | Sum.inl (P, i) => if i.1 = 0 then cSepP P else cWP P
        | Sum.inr (Sum.inl g) => cRGen g
        | Sum.inr (Sum.inr (Sum.inl p)) => cCPair p
        | Sum.inr (Sum.inr (Sum.inr Q)) => yQ Q,
       fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨allScal, haS0, haSg, haSp, haSQ⟩ := hex_allScal
    have _ : Fintype ScalTag := inferInstance
    obtain ⟨r₄, fScal, hr₄, hr₄_le, hfScal⟩ := exists_common_ball_rep (ι := ScalTag) allScal hr₃
    obtain ⟨r₅, fψ, hr₅, hr₅_le, hfψ⟩ := exists_common_ball_rep (ι := S') ψQ hr₄
    -- Check pointwise division identity on a ball `ball 0 r₆` (`0 < r₆ ≤ r₅`)!
    have hdiv_pt_ex : ∀ g : GenIdx, ∃ rg > (0 : ℝ), rg ≤ r₅ ∧
        ∀ z ∈ ball (0 : Fin (q + m + 1) → ℂ) rg,
          g.2.1.1 z =
            Polynomial.eval (z (Fin.last (q + m)))
              ((P' (Sum.inl (g.1, 0))).map (ballEvalRingHom (r := r₃) (Fin.init z))) *
              fqGen g z +
            Polynomial.eval (z (Fin.last (q + m)))
              ((P' (Sum.inr (Sum.inl (g, 0)))).map (ballEvalRingHom (r := r₃) (Fin.init z))) :=
      fun g => pointwise_div_on_ball hr hr₃ hr₅ g.2.1 (fqGen g) (qGen g) (hfqGen g).2
        (P' (Sum.inl (g.1, 0))) (P' (Sum.inr (Sum.inl (g, 0)))) (WP_poly g.1) (RGen g)
        ((hP' (Sum.inl (g.1, 0))).1.trans (haP0 g.1).1)
        ((hP' (Sum.inr (Sum.inl (g, 0)))).1.trans (haPg g).1) (hdivGen g)
    choose rDiv hrDiv hrDiv_le hdiv_pt using hdiv_pt_ex
    let ρroot : ℝ := (Finset.univ : Finset GenIdx).fold min r₅ rDiv
    obtain ⟨hρroot, hρroot_le5, hρroot_g⟩ := finset_fold_min_spec hr₅ rDiv hrDiv
    have hρroot_lt_r : ρroot < r :=
      (hρroot_le5.trans (hr₅_le.trans (hr₄_le.trans (hr₃_le.trans ((min_le_right _ _).trans hr₂_le))))).trans_lt
        (half_lt_self hr)
    have hsmall_root : ∀ P : S, ∃ rP > (0 : ℝ), rP ≤ ρroot ∧
        ∀ x ∈ ball (0 : Fin (q + m) → ℂ) rP, ∀ ζ : ℂ,
          Polynomial.eval ζ ((P' (Sum.inl (P, 0))).map (ballEvalRingHom (r := r₃) x)) = 0 →
          ‖ζ‖ < ρroot := fun P =>
      weierstrass_small_root_ball hr₃ hρroot (hρroot_le5.trans (hr₅_le.trans hr₄_le))
        (aP P) (haP P) (P' (Sum.inl (P, 0)))
        ((hP' (Sum.inl (P, 0))).1.trans (haP0 P).1)
        ((hP' (Sum.inl (P, 0))).2.trans (congrArg Polynomial.natDegree (haP0 P).1))
    choose rRoot hrRoot hrRoot_le hroot_lt using hsmall_root
    obtain ⟨r', hr', hr'_le_ρ, hr'_le_P⟩ :
        ∃ r' : ℝ, 0 < r' ∧ r' ≤ ρroot ∧ ∀ P : S, r' ≤ rRoot P :=
      ⟨(Finset.univ : Finset S).fold min ρroot rRoot,
       finset_fold_min_spec hρroot rRoot hrRoot⟩
    have hr'_le3 : r' ≤ r₃ := hr'_le_ρ.trans (hρroot_le5.trans (hr₅_le.trans hr₄_le))
    have hr'_le4 : r' ≤ r₄ := hr'_le_ρ.trans (hρroot_le5.trans hr₅_le)
    have hr'_le5 : r' ≤ r₅ := hr'_le_ρ.trans hρroot_le5
    have hr'_le_δ : r' ≤ δ := hr'_le3.trans (hr₃_le.trans (min_le_left _ _))
    -- Restriction ring hom `res3 : BallHolomorphic (q + m) r₃ →+* BallHolomorphic (q + m) r'`
    let res3 : BallHolomorphic (q + m) r₃ →+* BallHolomorphic (q + m) r' :=
      { toFun := fun f => ⟨f.1, f.2.mono (ball_subset_ball hr'_le3)⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hres3_germ : ∀ f : BallHolomorphic (q + m) r₃,
        ballToGermRingHom hr' (res3 f) = ballToGermRingHom hr₃ f := fun _ => Subtype.ext rfl
    obtain ⟨scB, hscB_germ⟩ : ∃ scB : ScalTag → BallHolomorphic (q + m) r',
        ∀ t : ScalTag, ballToGermRingHom hr' (scB t) = allScal t :=
      ⟨fun t => ⟨fScal t, (hfScal t).1.mono (ball_subset_ball hr'_le4)⟩,
       fun t => Subtype.ext (hfScal t).2⟩
    obtain ⟨pB, hpB_eq, hpB_map⟩ : ∃ pB : PolyTag → (BallHolomorphic (q + m) r')[X],
        (∀ t : PolyTag, pB t = (P' t).map res3) ∧
        (∀ t : PolyTag, (pB t).map (ballToGermRingHom hr') = allPoly t) :=
      ⟨fun t => (P' t).map res3, fun _ => rfl, fun t => by
        rw [Polynomial.map_map]
        have : (ballToGermRingHom hr').comp res3 = ballToGermRingHom hr₃ := RingHom.ext hres3_germ
        rw [this]; exact (hP' t).1⟩
    -- Build the polynomial error terms for `P : S`, `g : GenIdx`, `p : PairIdx`, plus norm equation for `Q : S'`!
    choose Esep hEsep_bez hEsep_mem using fun P : S =>
      ball_esep_mk hr' (pB (Sum.inl (P, 2))) (pB (Sum.inl (P, 1))) (pB (Sum.inl (P, 3)))
        (scB (Sum.inl (P, 0))) ((hpB_map _).trans (haP0 P).2.2.1) ((hpB_map _).trans (haP0 P).2.1)
        ((hpB_map _).trans (haP0 P).2.2.2.1) ((hscB_germ _).trans (haS0 P).1) (hsep_mod P)
    choose EW hEW_eval hEW_mem using fun P : S =>
      ball_ediv_mk hr' res3 (fun _ _ => rfl) (scB (Sum.inl (P, 1))) (P' (Sum.inl (P, 0)))
        (pB (Sum.inl (P, 1))) (pB (Sum.inl (P, 4))) ((hscB_germ _).trans (haS0 P).2)
        (hpB_eq (Sum.inl (P, 0)) ▸ (hpB_map _).trans (haP0 P).1)
        ((hpB_map _).trans (haP0 P).2.1) ((hpB_map _).trans (haP0 P).2.2.2.2) (hW_mod P)
    choose ER hER_eval hER_mem using fun g : GenIdx =>
      ball_ediv_mk hr' res3 (fun _ _ => rfl) (scB (Sum.inr (Sum.inl g)))
        (P' (Sum.inr (Sum.inl (g, 0)))) (pB (Sum.inl (g.1, 1))) (pB (Sum.inr (Sum.inl (g, 1))))
        ((hscB_germ _).trans (haSg g))
        (hpB_eq (Sum.inr (Sum.inl (g, 0))) ▸ (hpB_map _).trans (haPg g).1)
        ((hpB_map _).trans (haP0 g.1).2.1) ((hpB_map _).trans (haPg g).2) (hRGen_mod g)
    choose EPair hEPair_eval hEPair_mem using fun p : PairIdx =>
      ball_epair_mk hr' (pB (Sum.inr (Sum.inr (Sum.inl (p, 0))))) (pB (Sum.inl (p.1.1, 1)))
        (pB (Sum.inr (Sum.inr (Sum.inl (p, 1))))) (pB (Sum.inl (p.1.2, 1)))
        (scB (Sum.inr (Sum.inr (Sum.inl p)))) ((hpB_map _).trans (haPp p).1)
        ((hpB_map _).trans (haP0 p.1.1).2.1) ((hpB_map _).trans (haPp p).2)
        ((hpB_map _).trans (haP0 p.1.2).2.1) ((hscB_germ _).trans (haSp p)) (hpair_mod p)
    have hDQ_coeff : ∀ Q : S',
        ballToGermRingHom hr' ((pB (Sum.inr (Sum.inr (Sum.inr Q)))).coeff 0) = DQ Q := fun Q => by
      rw [← Polynomial.coeff_map, hpB_map, haPQ Q, Polynomial.coeff_C_zero]
    choose normEq hnormEq_nz hnormEq_mem using fun Q : S' =>
      ball_norm_lift_mk hr' hr'_le5 (ψQ Q) (fψ Q) (hfψ Q).1 (hfψ Q).2
        ((pB (Sum.inr (Sum.inr (Sum.inr Q)))).coeff 0) (scB (Sum.inr (Sum.inr (Sum.inr Q))))
        (hDQ_coeff Q) ((hscB_germ _).trans (haSQ Q)) (hnormQ Q)
    -- Also enforce the product equation `DQ Q = ∏ ...` on `ball 0 r'` (automatic by identity theorem!)
    have hDQ_prod_pt : ∀ (Q : S') (x : Fin (q + m) → ℂ), x ∈ ball 0 r' →
        ((pB (Sum.inr (Sum.inr (Sum.inr Q)))).coeff 0).1 x =
          (∏ P : S, if proj P.1 = Q.1 then
            ((pB (Sum.inl (P, 1))).coeff (eP P)).1 x * (scB (Sum.inl (P, 0))).1 x *
              (scB (Sum.inl (P, 1))).1 x else 1) *
          (∏ g : GenIdx, if proj g.1.1 = Q.1 then (scB (Sum.inr (Sum.inl g))).1 x else 1) *
          (∏ p : PairIdx, if proj p.1.1.1 = Q.1 then
            (scB (Sum.inr (Sum.inr (Sum.inl p)))).1 x else 1) := by
      intro Q x hx
      refine (ball_eq_pt_of_germ_eq hr' _ _ ?_ hx).trans
        (ball_prod3_eval_eq (fun P : S => proj P.1 = Q.1)
          (fun P => (pB (Sum.inl (P, 1))).coeff (eP P) * scB (Sum.inl (P, 0)) * scB (Sum.inl (P, 1)))
          (fun g : GenIdx => proj g.1.1 = Q.1) (fun g => scB (Sum.inr (Sum.inl g)))
          (fun p : PairIdx => proj p.1.1.1 = Q.1) (fun p => scB (Sum.inr (Sum.inr (Sum.inl p)))) x)
      rw [hDQ_coeff Q]
      exact (ball_prod3_germ_eq hr'
        (fun P : S => proj P.1 = Q.1) _ (fun P => dP P * cSepP P * cWP P)
        (fun P _ => by
          rw [map_mul, map_mul, hscB_germ, hscB_germ, (haS0 P).1, (haS0 P).2,
            ← Polynomial.coeff_map, hpB_map, (haP0 P).2.1, hMP_lead P])
        (fun g : GenIdx => proj g.1.1 = Q.1) _ cRGen
        (fun g _ => by rw [hscB_germ, haSg])
        (fun p : PairIdx => proj p.1.1.1 = Q.1) _ cCPair
        (fun p _ => by rw [hscB_germ, haSp])).symm
    -- Assemble `gen' Q` for every `Q ∈ S'`!
    obtain ⟨gen', hgen'_0, hgen'_1, hgen'_2, hgen'_3, hgen'_4, hgen'⟩ :=
      ball_gen4_mk hr' S' normEq hnormEq_mem
        (fun P : S => proj P.1) Esep EW hEsep_mem hEW_mem
        (fun g : GenIdx => proj g.1.1) ER hER_mem
        (fun p : PairIdx => proj p.1.1.1) EPair hEPair_mem
    obtain ⟨Φ', hΦ'_val, hΦ'⟩ := ball_mul_prod_lift hδ hr' hr'_le_δ hr'_le5 Φ hΦ ψQ hψQ
      fψ (fun Q => (hfψ Q).1) (fun Q => (hfψ Q).2)
    obtain ⟨w, hw, Z', hΦ'w, hZ'spec, hZ'disj⟩ :=
      ih_m S' hS'_prime hS'_disj hS'_fin hr' gen' hgen' hr' le_rfl Φ' hΦ'
    have hΦw_prod : Φ.1 w * ∏ Q : S', fψ Q w ≠ 0 := fun h0 => hΦ'w ((hΦ'_val w).trans h0)
    have hΦw : Φ.1 w ≠ 0 := (mul_ne_zero_iff.mp hΦw_prod).1
    have hψw : ∀ Q : S', fψ Q w ≠ 0 := fun Q h0 =>
      (mul_ne_zero_iff.mp hΦw_prod).2 (Finset.prod_eq_zero (Finset.mem_univ Q) h0)
    -- Construct the fiber finset `Z P` for each `P ∈ S`!
    let mPolyAt : S → (Fin (q + m) → ℂ) → ℂ[X] := fun P x =>
      (pB (Sum.inl (P, 1))).map (ballEvalRingHom (r := r') x)
    let rootsAt : S → (Fin m → ℂ) → Finset ℂ := fun P z' =>
      (mPolyAt P (Fin.addCases w z')).roots.toFinset
    -- Key fiber properties at any `z' ∈ Z' (proj P)`!
    have hfiber : ∀ (P : S) (z' : Fin m → ℂ),
        z' ∈ Z' (proj P.1) (Finset.mem_image_of_mem proj P.2) →
        (rootsAt P z').card = eP P ∧
        (∀ ζ ∈ rootsAt P z', ‖ζ‖ < ρroot ∧
          ∀ h ∈ gen P.1 P.2, h.1 (Fin.addCases w (Fin.snoc z' ζ)) = 0) ∧
        (∀ P₂ : S, P ≠ P₂ → proj P.1 = proj P₂.1 → Disjoint (rootsAt P z') (rootsAt P₂ z')) := by
      intro P z' hz'
      let hQ : proj P.1 ∈ S' := Finset.mem_image_of_mem proj P.2
      let Q : S' := ⟨proj P.1, hQ⟩
      let x : Fin (q + m) → ℂ := Fin.addCases w z'
      have hz'spec := (hZ'spec Q.1 hQ).2 z' hz'
      have hx : x ∈ ball (0 : Fin (q + m) → ℂ) r' := addCases_mem_ball hr' hw hz'spec.1
      have hvanish : ∀ h ∈ gen' Q.1 hQ, h.1 x = 0 := hz'spec.2
      have hDQx : ((pB (Sum.inr (Sum.inr (Sum.inr Q)))).coeff 0).1 x ≠ 0 :=
        hnormEq_nz Q w z' (hψw Q) (hvanish (normEq Q) (hgen'_0 Q))
      obtain ⟨hfac1, hfac2, hfac3⟩ := ball_prod3_factors_nz
        (fun P₀ : S => proj P₀.1) (fun P₀ => ((pB (Sum.inl (P₀, 1))).coeff (eP P₀)).1 x)
        (fun P₀ => (scB (Sum.inl (P₀, 0))).1 x) (fun P₀ => (scB (Sum.inl (P₀, 1))).1 x)
        (fun g : GenIdx => proj g.1.1) (fun g => (scB (Sum.inr (Sum.inl g))).1 x)
        (fun p : PairIdx => proj p.1.1.1) (fun p => (scB (Sum.inr (Sum.inr (Sum.inl p)))).1 x)
        Q.1 (hDQ_prod_pt Q x hx ▸ hDQx)
      obtain ⟨hd_nz, hcSep_nz, hcW_nz⟩ := hfac1 P rfl
      have hEsep0 : (Esep P).map (ballEvalRingHom (r := r') x) = 0 :=
        ballCoeffSet_eval_zero (Esep P) x fun h hh => hvanish h (hgen'_1 P hQ hh)
      have hpM_le : (pB (Sum.inl (P, 1))).natDegree ≤ eP P := by
        rw [hpB_eq]
        exact Polynomial.natDegree_map_le.trans
          (((hP' (Sum.inl (P, 1))).2.trans (congrArg Polynomial.natDegree (haP0 P).2.1)).trans
            (hMP_deg P)).le
      obtain ⟨hcard, hm_nz⟩ := ball_mPoly_card_roots (pB (Sum.inl (P, 1)))
        (pB (Sum.inl (P, 2))) (pB (Sum.inl (P, 3))) (scB (Sum.inl (P, 0)))
        (eP P) hpM_le x hd_nz hcSep_nz (hEsep_bez P x hEsep0)
      -- Every root `ζ ∈ rootsAt P z'` is a root of `WP_x`, hence `‖ζ‖ < ρroot`, and of `RGen_x`, hence `h(w, snoc z' ζ) = 0`!
      have hEW0 : (EW P).map (ballEvalRingHom (r := r') x) = 0 :=
        ballCoeffSet_eval_zero (EW P) x fun h hh =>
          hvanish h (hgen'_2 P hQ hh)
      refine ⟨hcard, fun ζ hζ => ?_, fun P₂ hne hsame => ?_⟩
      · have hmζ : Polynomial.eval ζ (mPolyAt P x) = 0 :=
          (Polynomial.mem_roots hm_nz).mp (Multiset.mem_toFinset.mp hζ)
        have hWζ : Polynomial.eval ζ
            ((P' (Sum.inl (P, 0))).map (ballEvalRingHom (r := r₃) x)) = 0 :=
          hEW_eval P x ζ hcW_nz hEW0 hmζ
        have hζ_norm : ‖ζ‖ < ρroot :=
          hroot_lt P x (ball_subset_ball (hr'_le_P P) hx) ζ hWζ
        refine ⟨hζ_norm, fun h hh => ?_⟩
        let g : GenIdx := ⟨P, ⟨h, hh⟩⟩
        have hcR_nz : (scB (Sum.inr (Sum.inl g))).1 x ≠ 0 := hfac2 g rfl
        have hER0 : (ER g).map (ballEvalRingHom (r := r') x) = 0 :=
          ballCoeffSet_eval_zero (ER g) x fun u hu =>
            hvanish u (hgen'_3 g hQ hu)
        have hRζ : Polynomial.eval ζ
            ((P' (Sum.inr (Sum.inl (g, 0)))).map (ballEvalRingHom (r := r₃) x)) = 0 :=
          hER_eval g x ζ hcR_nz hER0 hmζ
        rw [addCases_snoc_eq]
        have hsn_mem : (Fin.snoc x ζ : Fin (q + m + 1) → ℂ) ∈ ball 0 (rDiv g) := by
          rw [mem_ball_zero_iff, pi_norm_lt_iff (hrDiv g)]; intro k
          refine Fin.lastCases (by simp; linarith [hρroot_g g])
            (fun i => by
              simp; exact (norm_le_pi_norm x i).trans_lt
                ((mem_ball_zero_iff.mp hx).trans_le (hr'_le_ρ.trans (hρroot_g g)))) k
        have hpt := hdiv_pt g (Fin.snoc x ζ) hsn_mem
        have hinit : Fin.init (Fin.snoc x ζ : Fin (q + m + 1) → ℂ) = x := by
          ext i; simp [Fin.init]
        have hlast : (Fin.snoc x ζ : Fin (q + m + 1) → ℂ) (Fin.last (q + m)) = ζ := by simp
        change h.1 (Fin.snoc x ζ) = _ at hpt
        rw [hpt, hinit, hlast, hWζ, zero_mul, hRζ, add_zero]
      · -- Disjointness of `rootsAt P z'` and `rootsAt P₂ z'`!
        rw [Finset.disjoint_left]; intro ζ hζ₁ hζ₂
        let p : PairIdx := ⟨(P, P₂), hne, hsame⟩
        have hcC_nz : (scB (Sum.inr (Sum.inr (Sum.inl p)))).1 x ≠ 0 := hfac3 p rfl
        have hEP0 : (EPair p).map (ballEvalRingHom (r := r') x) = 0 :=
          ballCoeffSet_eval_zero (EPair p) x fun u hu =>
            hvanish u (hgen'_4 p hQ hu)
        have hm₁ : Polynomial.eval ζ (mPolyAt P x) = 0 :=
          (Polynomial.mem_roots hm_nz).mp (Multiset.mem_toFinset.mp hζ₁)
        have hm₂_nz : mPolyAt P₂ x ≠ 0 := by
          intro h0
          apply (hfac1 P₂ hsame.symm).1
          have h0c := congrArg (fun q : ℂ[X] => q.coeff (eP P₂)) h0
          dsimp only [mPolyAt] at h0c
          rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0c
          exact h0c
        have hm₂ : Polynomial.eval ζ (mPolyAt P₂ x) = 0 :=
          (Polynomial.mem_roots hm₂_nz).mp (Multiset.mem_toFinset.mp hζ₂)
        exact hEPair_eval p x ζ hcC_nz hEP0 hm₁ hm₂
    exact snoc_biUnion_finish hr hr'_le_δ hr'_le_ρ hρroot_lt_r S proj
      (fun P hP => primeDeg P (hprime P hP) (hdisj P hP))
      (fun Q hQ => primeDeg Q (hS'_prime Q hQ) (hS'_disj Q hQ)) eP hdeg_tower
      (fun P hP w₀ z => ∀ h ∈ gen P hP, h.1 (Fin.addCases w₀ z) = 0)
      w hw (fun w₀ => Φ.1 w₀ ≠ 0) hΦw Z' (fun Q hQ => (hZ'spec Q hQ).1)
      (fun Q hQ z' hz' => ((hZ'spec Q hQ).2 z' hz').1) hZ'disj rootsAt hfiber

/-! ### 4. Rückert Non-Isolated Zero Lemma (`length = ⊤ ⟹` infinite zero set near `0`) -/

/-- Noether normalization for a non-maximal prime `P < 𝔪_n` of `HolomorphicGerm n`:
there exist a linear automorphism `T : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)` and `k ≥ 1`, `m : ℕ`
with `k + m = n` such that `P' := P.map (compLinearEquiv T)` is prime, disjoint from
`firstEmbed k m (𝒪_k \ {0})`, and `𝒪_{k+m} ⧸ P'` is finite over `𝒪_k`. -/
lemma noether_norm_prime : ∀ (n : ℕ) (P : Ideal (HolomorphicGerm n)),
    P.IsPrime → P < IsLocalRing.maximalIdeal (HolomorphicGerm n) →
    ∃ (k m : ℕ) (_ : k + m = n) (T : (Fin (k + m) → ℂ) ≃L[ℂ] (Fin n → ℂ)),
      1 ≤ k ∧
      let e : HolomorphicGerm n →ₐ[ℂ] HolomorphicGerm (k + m) :=
        compAlgHom T isOpen_univ (Set.mem_univ _) T.differentiable.differentiableOn (map_zero T)
      let P' : Ideal (HolomorphicGerm (k + m)) := P.map e.toRingHom
      P'.IsPrime ∧
      (∀ a : HolomorphicGerm k, a ≠ 0 → firstEmbed k m a ∉ P') ∧
      (letI : Algebra (HolomorphicGerm k) (HolomorphicGerm (k + m) ⧸ P') :=
         ((Ideal.Quotient.mk P').comp (firstEmbed k m).toRingHom).toAlgebra
       Module.Finite (HolomorphicGerm k) (HolomorphicGerm (k + m) ⧸ P'))
  | 0, P, _, hlt => by
    exfalso
    have hbot : IsLocalRing.maximalIdeal (HolomorphicGerm 0) = ⊥ := by
      rw [← coordList_span_eq_maximalIdeal 0]; simp [coordList, Ideal.ofList]
    rw [hbot] at hlt; exact not_lt_bot hlt
  | n + 1, P, hPp, hlt => by
    by_cases hPbot : P = ⊥
    · subst hPbot
      refine ⟨n + 1, 0, Nat.add_zero _, ContinuousLinearEquiv.refl ℂ _, Nat.succ_pos n, ?_⟩
      dsimp only
      rw [Ideal.map_bot]
      refine ⟨Ideal.isPrime_bot, fun a ha hm => ha (firstEmbed_injective (n + 1) 0 (by simpa using hm)), ?_⟩
      exact finite_over_firstEmbed 0 ⊥ (by
        have hmax : (⊥ : Ideal (HolomorphicGerm (n + 1 + 0))) ⊔ firstCoordIdeal (n + 1) 0 =
            IsLocalRing.maximalIdeal _ := by
          rw [bot_sup_eq, firstCoordIdeal, maximalIdeal_eq_span_coord]
          exact congrArg Ideal.span
            (Set.ext fun x => ⟨fun ⟨j, hj⟩ => ⟨Fin.castAdd 0 j, hj⟩, fun ⟨i, hi⟩ => ⟨⟨i.1, i.2⟩, hi⟩⟩)
        rw [hmax]
        have : FiniteDimensional ℂ (HolomorphicGerm (n + 1 + 0) ⧸ IsLocalRing.maximalIdeal _) :=
          finiteDimensional_of_coord_polys 0 (IsLocalRing.maximalIdeal _)
            (by rw [← hmax]; exact le_sup_right) (fun i => Fin.elim0 i)
        exact length_lt_top_of_fd ℂ (HolomorphicGerm (n + 1 + 0) ⧸ IsLocalRing.maximalIdeal _))
    · -- Pick `φ ∈ P`, `φ ≠ 0`, make regular in last variable via `T₁`!
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hPbot with ⟨φ, hφP, hφ0⟩
      obtain ⟨T₁, f, R, hR, hfd, hfeq, hreg⟩ := exists_linearEquiv_regular_last hφ0
      let e₁ := compLinearEquiv T₁
      let P₁ : Ideal (HolomorphicGerm (n + 1)) := P.map e₁.toRingEquiv.toRingHom
      have hP₁p : P₁.IsPrime := Ideal.map_isPrime_of_equiv e₁.toRingEquiv
      obtain ⟨kW, δ, ρ, a, u, hδ, hρ, _, _, ha, hud, huspec⟩ := weierstrass_prep hR hfd hreg
      let ag : Fin kW → HolomorphicGerm n := fun j =>
        mkGerm (a j) isOpen_ball (mem_ball_self hδ) (ha j).1
      have hag : ∀ j, ag j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n) := fun j =>
        (mem_maximalIdeal_holomorphicGerm (ag j)).mpr (ha j).2
      let Wg : HolomorphicGerm (n + 1) :=
        coordGerm (Fin.last n) ^ kW +
          ∑ j : Fin kW, initEmbed n (ag j) * coordGerm (Fin.last n) ^ (j : ℕ)
      have hUo : IsOpen {z : Fin (n + 1) → ℂ |
          Fin.init z ∈ ball (0 : Fin n → ℂ) δ ∧ z (Fin.last n) ∈ ball (0 : ℂ) ρ} :=
        IsOpen.inter
          ((isOpen_ball (x := (0 : Fin n → ℂ)) (ε := δ)).preimage
            (show Continuous (fun z : Fin (n + 1) → ℂ => Fin.init z) from
              continuous_pi fun j => continuous_apply j.castSucc))
          ((isOpen_ball (x := (0 : ℂ)) (ε := ρ)).preimage
            (show Continuous (fun z : Fin (n + 1) → ℂ => z (Fin.last n)) from
              continuous_apply (Fin.last n)))
      have hU0 : (0 : Fin (n + 1) → ℂ) ∈ {z : Fin (n + 1) → ℂ |
          Fin.init z ∈ ball (0 : Fin n → ℂ) δ ∧ z (Fin.last n) ∈ ball (0 : ℂ) ρ} :=
        ⟨by have hi : Fin.init (0 : Fin (n + 1) → ℂ) = 0 := by ext; simp [Fin.init]
            change Fin.init (0 : Fin (n + 1) → ℂ) ∈ ball 0 δ; rw [hi]; exact mem_ball_self hδ,
         mem_ball_self hρ⟩
      let ug : HolomorphicGerm (n + 1) := mkGerm u hUo hU0 hud
      have huu : IsUnit ug := (isUnit_iff_evalZero_ne_zero ug).mpr (by
        rw [evalZero_mk (mkGerm'_val u hUo hU0 hud).symm]; exact (huspec 0 hU0.1 hU0.2).1)
      have hfac : e₁ φ = Wg * ug := by
        apply Subtype.ext; rw [← hfeq, Subring.coe_mul]
        have hWc : Wg.1 = (↑(fun z : Fin (n + 1) → ℂ =>
            z (Fin.last n) ^ kW + ∑ j : Fin kW, a j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) :
            Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) := by
          dsimp [Wg]; rw [AddSubmonoidClass.coe_finsetSum]
          have hs : ∀ s : Finset (Fin kW),
              (∑ i ∈ s, (initEmbed n (ag i) * coordGerm (Fin.last n) ^ (i : ℕ)).1) =
              (↑(fun z : Fin (n + 1) → ℂ => ∑ i ∈ s, a i (Fin.init z) * z (Fin.last n) ^ (i : ℕ)) :
                Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) := by
            intro s; induction s using Finset.induction_on with
            | empty => rfl
            | insert i s his ih =>
              rw [Finset.sum_insert his, ih]
              have hia : (initEmbed n (ag i)).1 =
                  (↑(fun z : Fin (n + 1) → ℂ => a i (Fin.init z)) :
                    Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) :=
                compAlgHom_coe (Fin.init : (Fin (n + 1) → ℂ) → (Fin n → ℂ))
                  isOpen_univ (Set.mem_univ _)
                  (differentiable_pi.mpr fun j : Fin n =>
                    (differentiable_apply j.castSucc :
                      Differentiable ℂ fun z : Fin (n + 1) → ℂ => z j.castSucc)).differentiableOn
                  (by ext j; simp [Fin.init]) (ag i) (a i) (mkGerm'_val (a i) isOpen_ball (mem_ball_self hδ) (ha i).1).symm
              have hi : (initEmbed n (ag i) * coordGerm (Fin.last n) ^ (i : ℕ)).1 =
                  (↑(fun z : Fin (n + 1) → ℂ => a i (Fin.init z) * z (Fin.last n) ^ (i : ℕ)) :
                    Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) := by
                rw [Subring.coe_mul, SubmonoidClass.coe_pow, hia, coordGerm_val (Fin.last n),
                  ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul]; rfl
              rw [hi, ← Filter.Germ.coe_add]
              exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z =>
                (Finset.sum_insert
                  (f := fun x : Fin kW => a x (Fin.init z) * z (Fin.last n) ^ (x : ℕ)) his).symm)
          rw [hs Finset.univ, coordGerm_val (Fin.last n),
            ← Filter.Germ.coe_pow, ← Filter.Germ.coe_add]; rfl
        have hug : ug.1 = (↑u : Filter.Germ (nhds (0 : Fin (n + 1) → ℂ)) ℂ) := mkGerm'_val u hUo hU0 hud
        rw [hWc, hug, ← Filter.Germ.coe_mul]
        exact Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (hUo.mem_nhds hU0) fun z hz =>
          (huspec z hz.1 hz.2).2)
      have hWg_P₁ : Wg ∈ P₁ := by
        rcases huu.exists_right_inv with ⟨v, hv⟩
        have hm : e₁ φ * v ∈ P₁ := Ideal.mul_mem_right v P₁ (Ideal.mem_map_of_mem _ hφP)
        rwa [hfac, mul_assoc, hv, mul_one] at hm
      -- Contract `Q := P₁.comap (initEmbed n)`: `𝒪_{n+1} ⧸ P₁` is finite (hence integral) over `𝒪_n ⧸ Q`,
      -- so `Q < 𝔪_n` (otherwise `𝒪_n ⧸ Q` is a field, making `𝒪_{n+1} ⧸ P₁` a field, so `P₁ = 𝔪_{n+1}`, so `P = 𝔪_{n+1}`)!
      let Q : Ideal (HolomorphicGerm n) := P₁.comap (initEmbed n).toRingHom
      have hQp : Q.IsPrime := hP₁p.comap _
      have hfin_QP := quot_finite_of_gen (initEmbed n).toRingHom Q P₁ le_rfl
        (fun j : Fin kW => coordGerm (Fin.last n) ^ (j : ℕ)) fun g => by
          obtain ⟨qg, rg, hdiv⟩ := weierstrass_div_germ ag hag g
          exact ⟨rg, by
            change g - ∑ j, initEmbed n (rg j) * coordGerm (Fin.last n) ^ (j : ℕ) ∈ P₁
            rw [sub_eq_of_eq_add hdiv]; exact Ideal.mul_mem_right qg P₁ hWg_P₁⟩
      let _ : Algebra (HolomorphicGerm n ⧸ Q) (HolomorphicGerm (n + 1) ⧸ P₁) :=
        (Ideal.Quotient.lift Q ((Ideal.Quotient.mk P₁).comp (initEmbed n).toRingHom)
          fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx).toAlgebra
      have : Algebra.IsIntegral (HolomorphicGerm n ⧸ Q) (HolomorphicGerm (n + 1) ⧸ P₁) :=
        @Algebra.IsIntegral.of_finite (HolomorphicGerm n ⧸ Q) (HolomorphicGerm (n + 1) ⧸ P₁) _ _ _ hfin_QP

      have hQlt : Q < IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
        refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hQp.ne_top) fun hQeq => ?_
        have hQm : Q.IsMaximal := hQeq ▸ IsLocalRing.maximalIdeal.isMaximal _
        have hQfield : IsField (HolomorphicGerm n ⧸ Q) :=
          (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mp hQm
        have hinj : Function.Injective
            (algebraMap (HolomorphicGerm n ⧸ Q) (HolomorphicGerm (n + 1) ⧸ P₁)) := fun x y h => by
          rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
          rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
          exact Ideal.Quotient.eq.mpr (by change initEmbed n (a - b) ∈ P₁; rw [map_sub]; exact Ideal.Quotient.eq.mp h)
        have hP₁f : IsField (HolomorphicGerm (n + 1) ⧸ P₁) :=
          Algebra.IsIntegral.isField_iff_isField hinj |>.mp hQfield
        have hP₁m : P₁.IsMaximal :=
          (Ideal.Quotient.maximal_ideal_iff_isField_quotient P₁).mpr hP₁f
        have hPm : P.IsMaximal := Ideal.Quotient.maximal_of_isField P
          (MulEquiv.isField hP₁f (Ideal.quotientEquiv P P₁ e₁.toRingEquiv rfl).toMulEquiv)
        exact hlt.ne (IsLocalRing.eq_maximalIdeal hPm)
      -- Apply IH to `Q`!
      obtain ⟨k, m, hkm, T₀, hk1, hQ'p, hQ'disj, hQ'fin⟩ := noether_norm_prime n Q hQp hQlt
      -- Extend `T₀ : ℂ^{k+m} ≃L ℂ^n` to `T₂ : ℂ^{k+(m+1)} ≃L ℂ^{n+1}` fixing the last coordinate, then compose with `T₁`!
      let L₂ : (Fin (k + (m + 1)) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
        { toFun := fun z => Fin.snoc (T₀ (fun i : Fin (k + m) => z i.castSucc)) (z (Fin.last (k + m)))
          invFun := fun y i => Fin.lastCases (y (Fin.last n)) (fun j : Fin (k + m) => T₀.symm (Fin.init y) j) i
          left_inv := fun z => by
            let w : Fin (n + 1) → ℂ :=
              Fin.snoc (T₀ fun s : Fin (k + m) => z s.castSucc) (z (Fin.last (k + m)))
            have hi : Fin.init w = T₀ (fun s : Fin (k + m) => z s.castSucc) :=
              funext fun s => @Fin.snoc_castSucc n (fun _ => ℂ) _ _ s
            ext i
            refine @Fin.lastCases (k + m)
              (fun t => @Fin.lastCases (k + m) (fun _ => ℂ) (w (Fin.last n))
                (fun j => T₀.symm (Fin.init w) j) t = z t) ?_ (fun j => ?_) i
            · exact (@Fin.lastCases_last (k + m) (fun _ => ℂ) _ _).trans
                (@Fin.snoc_last n (fun _ => ℂ) _ _)
            · exact (@Fin.lastCases_castSucc (k + m) (fun _ => ℂ) _ _ j).trans
                (by rw [hi, T₀.symm_apply_apply])
          right_inv := fun y => by
            let z : Fin (k + (m + 1)) → ℂ := fun t =>
              @Fin.lastCases (k + m) (fun _ => ℂ) (y (Fin.last n))
                (fun j => T₀.symm (Fin.init y) j) t
            have hfn : (fun s : Fin (k + m) => z s.castSucc) = T₀.symm (Fin.init y) :=
              funext fun s => @Fin.lastCases_castSucc (k + m) (fun _ => ℂ) _ _ s
            ext i
            refine @Fin.lastCases n
              (fun t => @Fin.snoc n (fun _ => ℂ) (T₀ fun s => z s.castSucc)
                (z (Fin.last (k + m))) t = y t) ?_ (fun j => ?_) i
            · exact (@Fin.snoc_last n (fun _ => ℂ) _ _).trans
                (@Fin.lastCases_last (k + m) (fun _ => ℂ) _ _)
            · exact (@Fin.snoc_castSucc n (fun _ => ℂ) _ _ j).trans
                (by rw [hfn, T₀.apply_symm_apply]; rfl)
          map_add' := fun z₁ z₂ => by
            ext i; refine Fin.lastCases (by simp) (fun j : Fin n => ?_) i
            rw [Fin.snoc_castSucc, Pi.add_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
            have : (fun s : Fin (k + m) => (z₁ + z₂) s.castSucc) =
                (fun s => z₁ s.castSucc) + (fun s => z₂ s.castSucc) := rfl
            rw [this, map_add]; rfl
          map_smul' := fun c z => by
            ext i; refine Fin.lastCases (by simp) (fun j : Fin n => ?_) i
            rw [Fin.snoc_castSucc, Pi.smul_apply, Fin.snoc_castSucc]
            have : (fun s : Fin (k + m) => (c • z) s.castSucc) = c • (fun s => z s.castSucc) := rfl
            rw [this, map_smul]; rfl }

      let T₂ : (Fin (k + (m + 1)) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) := L₂.toContinuousLinearEquiv
      let T : (Fin (k + (m + 1)) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) := T₂.trans T₁
      let eT : HolomorphicGerm (n + 1) →ₐ[ℂ] HolomorphicGerm (k + (m + 1)) :=
        compAlgHom T isOpen_univ (Set.mem_univ _) T.differentiable.differentiableOn (map_zero T)
      let eT₂ : HolomorphicGerm (n + 1) ≃ₐ[ℂ] HolomorphicGerm (k + (m + 1)) :=
        AlgEquiv.ofAlgHom
          (compAlgHom T₂ isOpen_univ (Set.mem_univ _) T₂.differentiable.differentiableOn (map_zero T₂))
          (compAlgHom T₂.symm isOpen_univ (Set.mem_univ _) T₂.symm.differentiable.differentiableOn (map_zero T₂.symm))
          (AlgHom.ext fun ⟨ψ, hψ⟩ => Subtype.ext <| by
            revert hψ; refine Filter.Germ.inductionOn ψ fun g _ =>
              Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => congrArg g (T₂.symm_apply_apply z)))
          (AlgHom.ext fun ⟨ψ, hψ⟩ => Subtype.ext <| by
            revert hψ; refine Filter.Germ.inductionOn ψ fun g _ =>
              Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => congrArg g (T₂.apply_symm_apply z)))
      have heT_eq : eT = eT₂.toAlgHom.comp e₁.toAlgHom := AlgHom.ext fun ⟨ψ, hψ⟩ => Subtype.ext <| by
        revert hψ; refine Filter.Germ.inductionOn ψ fun _ _ => rfl
      let e₀ : HolomorphicGerm n →ₐ[ℂ] HolomorphicGerm (k + m) :=
        compAlgHom T₀ isOpen_univ (Set.mem_univ _) T₀.differentiable.differentiableOn (map_zero T₀)
      have heT₂_init : ∀ a : HolomorphicGerm n, eT₂ (initEmbed n a) = initEmbed (k + m) (e₀ a) :=
        fun ⟨ψ, hψ⟩ => Subtype.ext <| by
          revert hψ; refine Filter.Germ.inductionOn ψ fun g _ =>
            Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => by
              change g (Fin.init (L₂ z)) = g (T₀ (Fin.init z))
              congr 1; exact funext fun s => @Fin.snoc_castSucc n (fun _ => ℂ) _ _ s)
      have heT₂_last : eT₂ (coordGerm (Fin.last n)) = coordGerm (Fin.last (k + m)) :=
        Subtype.ext <| (compAlgHom_coe _ isOpen_univ (Set.mem_univ _)
          T₂.differentiable.differentiableOn (map_zero T₂) (coordGerm (Fin.last n))
          (fun y : Fin (n + 1) → ℂ => y (Fin.last n)) (coordGerm_val (Fin.last n)).symm).trans <|
          (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z : Fin (k + (m + 1)) → ℂ =>
            @Fin.snoc_last n (fun _ => ℂ) (z (Fin.last (k + m)))
              (T₀ fun i : Fin (k + m) => z i.castSucc))).trans (coordGerm_val _).symm
      let Q' : Ideal (HolomorphicGerm (k + m)) := Q.map e₀.toRingHom
      let P' : Ideal (HolomorphicGerm (k + (m + 1))) := P.map eT.toRingHom
      have hP'_eq : P' = P₁.map eT₂.toRingEquiv.toRingHom := by
        change P.map eT.toRingHom = (P.map e₁.toRingEquiv.toRingHom).map eT₂.toRingEquiv.toRingHom
        rw [Ideal.map_map]; congr 1; exact RingHom.ext fun x => AlgHom.congr_fun heT_eq x
      have hP'p : P'.IsPrime := hP'_eq ▸ Ideal.map_isPrime_of_equiv eT₂.toRingEquiv
      have hP'_comap : P'.comap (initEmbed (k + m)).toRingHom = Q' := by
        have he₀_bij : Function.Bijective e₀ := by
          let inv₀ : HolomorphicGerm (k + m) →ₐ[ℂ] HolomorphicGerm n :=
            compAlgHom T₀.symm isOpen_univ (Set.mem_univ _) T₀.symm.differentiable.differentiableOn (map_zero T₀.symm)
          refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ h => ?_, fun ⟨b, hb⟩ => ⟨inv₀ ⟨b, hb⟩, Subtype.ext ?_⟩⟩
          · have hc := congrArg inv₀ h; apply Subtype.ext
            revert ha hb h hc; refine Filter.Germ.inductionOn a fun fa => Filter.Germ.inductionOn b fun fb _ _ _ hc => ?_
            have hev := Filter.Germ.coe_eq.mp (congrArg Subtype.val hc)
            exact Filter.Germ.coe_eq.mpr (by filter_upwards [hev] with z hz; simpa [Function.comp_def] using hz)
          · revert hb; refine Filter.Germ.inductionOn b fun fb _ =>
              Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => congrArg fb (T₀.symm_apply_apply z))
        ext x; simp only [Q', hP'_eq, Ideal.mem_comap]
        rcases he₀_bij.2 x with ⟨a, rfl⟩
        change initEmbed (k + m) (e₀ a) ∈ P₁.map eT₂.toRingEquiv.toRingHom ↔ e₀ a ∈ Q.map e₀.toRingHom
        rw [← heT₂_init a]
        constructor
        · intro hm; rcases (Ideal.mem_map_iff_of_surjective _ eT₂.surjective).mp hm with ⟨y, hy, hye⟩
          have : initEmbed n a ∈ P₁ := (eT₂.injective hye) ▸ hy
          exact Ideal.mem_map_of_mem e₀.toRingHom this
        · intro hm; rcases (Ideal.mem_map_iff_of_surjective _ he₀_bij.2).mp hm with ⟨y, hy, hye⟩
          have : a ∈ Q := (he₀_bij.1 hye) ▸ hy
          exact Ideal.mem_map_of_mem eT₂.toRingEquiv.toRingHom this
      refine ⟨k, m + 1, by omega, T, hk1, hP'p, fun a ha hm => ?_, ?_⟩
      · rw [← initEmbed_comp_firstEmbed] at hm
        have : firstEmbed k m a ∈ Q' := by rw [← hP'_comap]; exact hm
        exact hQ'disj a ha this
      ·
        have hW' : coordGerm (Fin.last (k + m)) ^ kW +
            ∑ j : Fin kW, initEmbed (k + m) (e₀ (ag j)) * coordGerm (Fin.last (k + m)) ^ (j : ℕ) ∈ P' := by
          have : eT₂ Wg ∈ P' := by rw [hP'_eq]; exact Ideal.mem_map_of_mem _ hWg_P₁
          simpa [Wg, map_add, map_pow, map_sum, map_mul, heT₂_last, heT₂_init] using this
        have he₀_max : ∀ j, e₀ (ag j) ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (k + m)) := fun j => by
          obtain ⟨_, fh, _, _, hfh⟩ := exists_common_ball_rep (fun _ : Fin 1 => ag j) one_pos
          let fj : (Fin n → ℂ) → ℂ := fh 0
          have hfj : (↑fj : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = (ag j).1 := (hfh 0).2
          rw [mem_maximalIdeal_holomorphicGerm]
          have hc := compAlgHom_coe _ isOpen_univ (Set.mem_univ _)
            T₀.differentiable.differentiableOn (map_zero T₀) (ag j) fj hfj
          rw [evalZero_mk hc.symm]
          change fj (T₀ 0) = 0
          rw [map_zero, ← evalZero_mk hfj]
          exact (mem_maximalIdeal_holomorphicGerm _).mp (hag j)
        have hfinQP' := quot_finite_of_gen (initEmbed (k + m)).toRingHom Q' P'
          (by rw [hP'_comap])
          (fun j : Fin kW => coordGerm (Fin.last (k + m)) ^ (j : ℕ)) fun g => by
            obtain ⟨qg, rg, hdiv⟩ := weierstrass_div_germ (fun j => e₀ (ag j)) he₀_max g
            exact ⟨rg, by
              change g - ∑ j, initEmbed (k + m) (rg j) * coordGerm (Fin.last (k + m)) ^ (j : ℕ) ∈ P'
              rw [sub_eq_of_eq_add hdiv]; exact Ideal.mul_mem_right qg P' hW'⟩
        exact finite_trans_alg ((Ideal.Quotient.mk Q').comp (firstEmbed k m).toRingHom)
          (Ideal.Quotient.lift Q' ((Ideal.Quotient.mk P').comp (initEmbed (k + m)).toRingHom)
            fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (by rwa [← hP'_comap] at hx))
          ((Ideal.Quotient.mk P').comp (firstEmbed k (m + 1)).toRingHom)
          (RingHom.ext fun c => by
            change Ideal.Quotient.mk P' (initEmbed (k + m) (firstEmbed k m c)) =
              Ideal.Quotient.mk P' (firstEmbed k (m + 1) c)
            rw [initEmbed_comp_firstEmbed])
          hQ'fin hfinQP'

/-- If `h : Fin s → HolomorphicGerm n` all lie in `𝔪_n` and `Module.length ℂ (𝒪_n ⧸ span (range h)) = ⊤`,
then for any representatives `fh i` of `h i` on `ball 0 r` (`r > 0`), the common zero set
`{z ∈ ball 0 r | ∀ i, fh i z = 0}` is infinite! -/
theorem infinite_zeros_of_length_top {n s : ℕ} (h : Fin s → HolomorphicGerm n)
    (hh : ∀ i, h i ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n))
    (htop : Module.length ℂ (HolomorphicGerm n ⧸ Ideal.span (Set.range h)) = ⊤)
    {r : ℝ} (hr : 0 < r) (fh : Fin s → (Fin n → ℂ) → ℂ)
    (hfhd : ∀ i, DifferentiableOn ℂ (fh i) (ball 0 r))
    (hfheq : ∀ i, (↑(fh i) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = (h i).1) :
    {z ∈ ball (0 : Fin n → ℂ) r | ∀ i, fh i z = 0}.Infinite := by
  classical
  let I : Ideal (HolomorphicGerm n) := Ideal.span (Set.range h)
  have hIle : I ≤ IsLocalRing.maximalIdeal (HolomorphicGerm n) :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hh i)
  -- `I.radical ≠ maximalIdeal` (else `𝔪^N ≤ I`, forcing `FiniteDimensional ℂ (𝒪_n ⧸ I)`, so `length < ⊤`)!
  have hrad_ne : I.radical ≠ IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
    intro hrad
    have hfg : (IsLocalRing.maximalIdeal (HolomorphicGerm n)).FG := IsNoetherian.noetherian _
    obtain ⟨N, hN⟩ := Ideal.exists_radical_pow_le_of_fg I (hrad.symm ▸ hfg)
    rw [hrad] at hN
    have hfd : FiniteDimensional ℂ (HolomorphicGerm n ⧸ I) := by
      let e0 : (Fin (0 + n) → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
        (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (Nat.zero_add n)).symm).toContinuousLinearEquiv
      let φ0 : HolomorphicGerm n →ₐ[ℂ] HolomorphicGerm (0 + n) :=
        compAlgHom e0 isOpen_univ (Set.mem_univ _) e0.differentiable.differentiableOn (map_zero e0)
      let ψ0 : HolomorphicGerm (0 + n) →ₐ[ℂ] HolomorphicGerm n :=
        compAlgHom e0.symm isOpen_univ (Set.mem_univ _) e0.symm.differentiable.differentiableOn (map_zero e0.symm)
      let I0 : Ideal (HolomorphicGerm (0 + n)) := I.comap ψ0.toRingHom
      have hfd0 : FiniteDimensional ℂ (HolomorphicGerm (0 + n) ⧸ I0) := by
        refine finiteDimensional_of_coord_polys n I0 (by
          rw [firstCoordIdeal, Ideal.span_le]; rintro _ ⟨j, _⟩; exact Fin.elim0 j) fun i => ?_
        refine ⟨Polynomial.X ^ N, pow_ne_zero N Polynomial.X_ne_zero, ?_⟩
        change ψ0 (Polynomial.aeval (coordGerm (Fin.natAdd 0 i)) (Polynomial.X ^ N)) ∈ I
        rw [map_pow, Polynomial.aeval_X, map_pow]
        have hm : ψ0 (coordGerm (Fin.natAdd 0 i)) ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
          rw [mem_maximalIdeal_holomorphicGerm]
          have hc := compAlgHom_coe _ isOpen_univ (Set.mem_univ _)
            e0.symm.differentiable.differentiableOn (map_zero e0.symm)
            (coordGerm (Fin.natAdd 0 i)) (fun u : Fin (0 + n) → ℂ => u (Fin.natAdd 0 i))
              (coordGerm_val (Fin.natAdd 0 i)).symm
          rw [evalZero_mk hc.symm]; change (e0.symm 0) (Fin.natAdd 0 i) = 0; simp
        exact hN (Ideal.pow_mem_pow hm N)
      let f0 : (HolomorphicGerm (0 + n) ⧸ I0) →ₗ[ℂ] (HolomorphicGerm n ⧸ I) :=
        { toFun := Ideal.Quotient.lift I0 ((Ideal.Quotient.mk I).comp ψ0.toRingHom)
            fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
          map_add' := map_add _
          map_smul' := fun c x => by
            rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
            change Ideal.Quotient.mk I (ψ0 (c • a)) = c • Ideal.Quotient.mk I (ψ0 a)
            rw [map_smul]; rfl }
      have hf0s : Function.Surjective f0 := fun y => by
        rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
        refine ⟨Ideal.Quotient.mk I0 (φ0 a), congrArg (Ideal.Quotient.mk I) ?_⟩
        rcases a with ⟨av, hav⟩; apply Subtype.ext; revert hav
        refine Filter.Germ.inductionOn av fun fa _ =>
          Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => congrArg fa (e0.apply_symm_apply z))
      exact Module.Finite.of_surjective f0 hf0s
    have hlt : Module.length ℂ (HolomorphicGerm n ⧸ I) < ⊤ := length_lt_top_of_fd ℂ _
    exact hlt.ne htop
  -- Pick a prime `P ≥ I` with `P < 𝔪_n`!
  have hexP : ∃ P : Ideal (HolomorphicGerm n), I ≤ P ∧ P.IsPrime ∧
      P < IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
    by_contra hall; push Not at hall
    apply hrad_ne
    apply le_antisymm
    · rw [← (IsLocalRing.maximalIdeal.isMaximal (HolomorphicGerm n)).isPrime.radical]
      exact Ideal.radical_mono hIle
    · intro x hx; rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨hIP, hPp⟩
      have hPle := IsLocalRing.le_maximalIdeal hPp.ne_top
      have hPeq : P = IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
        by_contra hne; exact hall P hIP hPp (lt_of_le_of_ne hPle hne)
      rwa [hPeq]
  rcases hexP with ⟨P, hIP, hPp, hPlt⟩
  obtain ⟨k, m, _, T, hk1, hP'p, hP'disj, hP'fin⟩ := noether_norm_prime n P hPp hPlt
  -- Pull `fh i` back via `T` onto a small ball `ball 0 r' ⊆ T ⁻¹' (ball 0 r)`!
  rcases Metric.isOpen_iff.mp (isOpen_ball.preimage T.continuous) 0
    (by change T 0 ∈ ball 0 r; rw [map_zero]; exact mem_ball_self hr) with ⟨r', hr', hr'sub⟩
  have hr'T : ∀ u ∈ ball (0 : Fin (k + m) → ℂ) r', T u ∈ ball (0 : Fin n → ℂ) r := fun u hu =>
    hr'sub (by simpa using hu)
  let e : HolomorphicGerm n →ₐ[ℂ] HolomorphicGerm (k + m) :=
    compAlgHom T isOpen_univ (Set.mem_univ _) T.differentiable.differentiableOn (map_zero T)
  let P' : Ideal (HolomorphicGerm (k + m)) := P.map e.toRingHom
  let gh : Fin s → BallHolomorphic (k + m) r' := fun i =>
    ⟨fun u => fh i (T u), (hfhd i).comp T.differentiable.differentiableOn hr'T⟩
  have hgh_mem : ∀ i : Fin s, ballToGermRingHom hr' (gh i) ∈ P' := fun i => by
    have heq : ballToGermRingHom hr' (gh i) = e (h i) := Subtype.ext
      ((ballToGermRingHom_val hr' (gh i)).trans
        (compAlgHom_coe _ isOpen_univ (Set.mem_univ _) T.differentiable.differentiableOn (map_zero T)
          (h i) (fh i) (hfheq i)).symm)
    rw [heq]; exact Ideal.mem_map_of_mem e.toRingHom (hIP (Ideal.subset_span ⟨i, rfl⟩))
  -- For ANY finite set `F : Finset (Fin n → ℂ)` of already-found zeros, find a NEW zero in `ball 0 r \ F`!
  let Zset : Set (Fin n → ℂ) := {z ∈ ball (0 : Fin n → ℂ) r | ∀ i, fh i z = 0}
  by_contra hfinZ
  have hfZ : Zset.Finite := Set.not_infinite.mp hfinZ
  let j₀ : Fin k := ⟨0, hk1⟩
  let avoid : Finset ℂ := hfZ.toFinset.image fun z => T.symm z (Fin.castAdd m j₀)
  let Φ : BallHolomorphic k r' :=
    ⟨fun w => ∏ c ∈ avoid, (w j₀ - c),
     by
       have hp : ∀ s : Finset ℂ, DifferentiableOn ℂ (fun w : Fin k → ℂ => ∏ c ∈ s, (w j₀ - c)) (ball 0 r') := fun s => by
         induction s using Finset.induction_on with
         | empty => simp only [Finset.prod_empty]; exact differentiableOn_const (1 : ℂ)
         | insert c s hcs ih =>
           have he : (fun w : Fin k → ℂ => ∏ x ∈ insert c s, (w j₀ - x)) =
               fun w => (w j₀ - c) * ∏ x ∈ s, (w j₀ - x) := funext fun _ => Finset.prod_insert hcs
           rw [he]; exact ((differentiable_apply j₀).differentiableOn.sub (differentiableOn_const c)).mul ih
       exact hp avoid⟩
  have hΦnz : ballToGermRingHom hr' Φ ≠ 0 := by
    have hfactor : ∀ c : ℂ,
        ballToGermRingHom hr' ⟨fun w : Fin k → ℂ => w j₀ - c,
          (differentiable_apply j₀).differentiableOn.sub (differentiableOn_const c)⟩ ≠ 0 := by
      intro c h0
      let fc : BallHolomorphic k r' :=
        ⟨fun w : Fin k → ℂ => w j₀ - c,
          (differentiable_apply j₀).differentiableOn.sub (differentiableOn_const c)⟩
      have h0' : (↑(fun w : Fin k → ℂ => w j₀ - c) : Filter.Germ (nhds (0 : Fin k → ℂ)) ℂ) =
          (↑(fun _ : Fin k → ℂ => (0 : ℂ)) : Filter.Germ (nhds (0 : Fin k → ℂ)) ℂ) :=
        (ballToGermRingHom_val hr' fc).symm.trans (congrArg Subtype.val h0)
      have hev := Filter.Germ.coe_eq.mp h0'
      by_cases hc : c = 0
      · subst hc
        rcases Metric.mem_nhds_iff.mp hev with ⟨ε, hε, hεs⟩
        let w₀ : Fin k → ℂ := fun i => if i = j₀ then ((ε / 2 : ℝ) : ℂ) else 0
        have hw₀ : w₀ ∈ ball (0 : Fin k → ℂ) ε := by
          rw [mem_ball_zero_iff, pi_norm_lt_iff hε]; intro i
          by_cases hi : i = j₀
          · simp only [w₀, hi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
          · simp [w₀, hi, hε]
        have hz : w₀ j₀ - 0 = 0 := hεs hw₀
        simp [w₀] at hz; linarith
      · have h0v : (0 : Fin k → ℂ) j₀ - c = 0 := hev.self_of_nhds
        exact hc (by simpa using h0v)
    have hprod_eq : ballToGermRingHom hr' Φ =
        ∏ c ∈ avoid, ballToGermRingHom hr' ⟨fun w : Fin k → ℂ => w j₀ - c,
          (differentiable_apply j₀).differentiableOn.sub (differentiableOn_const c)⟩ := by
      apply Subtype.ext
      have hgp : ∀ s : Finset ℂ,
          (↑(fun w : Fin k → ℂ => ∏ c ∈ s, (w j₀ - c)) : Filter.Germ (nhds (0 : Fin k → ℂ)) ℂ) =
          (∏ c ∈ s, ballToGermRingHom hr' ⟨fun w : Fin k → ℂ => w j₀ - c,
            (differentiable_apply j₀).differentiableOn.sub (differentiableOn_const c)⟩).1 := fun s => by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert c s hcs ih =>
          rw [Finset.prod_insert hcs, Subring.coe_mul, ← ih, ballToGermRingHom_val hr',
            ← Filter.Germ.coe_mul]
          exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun w : Fin k → ℂ =>
            Finset.prod_insert (f := fun x : ℂ => w j₀ - x) hcs)
      rw [ballToGermRingHom_val hr']; exact hgp avoid
    rw [hprod_eq]
    clear hprod_eq
    induction avoid using Finset.induction_on with
    | empty => exact one_ne_zero
    | insert c s hcs ih => rw [Finset.prod_insert hcs]; exact mul_ne_zero (hfactor c) ih
  obtain ⟨w, hw, Z, hΦw, hZspec, _⟩ :=
    generic_fiber_card_ge m {P'} (fun Q hQ => (Finset.mem_singleton.mp hQ) ▸ hP'p)
      (fun Q hQ => (Finset.mem_singleton.mp hQ) ▸ hP'disj)
      (fun Q hQ => (Finset.mem_singleton.mp hQ) ▸ hP'fin)
      hr' (fun _ _ => Finset.univ.image gh)
      (fun Q hQ g hg => by
        rw [Finset.mem_singleton.mp hQ]
        rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩; exact hgh_mem i)
      hr' le_rfl Φ hΦnz
  -- `primeDeg P' ≥ 1` (since `Module.finrank K FP' > 0` for finite-dimensional `FP'`)!
  have hdeg_pos : 0 < primeDeg P' hP'p hP'disj :=
    finrank_over_domain_pos (firstEmbed k m).toRingHom P' hP'p hP'disj hP'fin
      (fun _ hDP => norm_down_to_base P' hP'p hP'disj hP'fin hDP)

  have hmem1 : P' ∈ ({P'} : Finset _) := Finset.mem_singleton_self P'
  have hZne : (Z P' hmem1).Nonempty := Finset.card_pos.mp (hdeg_pos.trans_le (hZspec P' hmem1).1)
  rcases hZne with ⟨y, hy⟩
  obtain ⟨hyn, hvan⟩ := (hZspec P' hmem1).2 y hy
  let u : Fin (k + m) → ℂ := Fin.addCases w y
  let z : Fin n → ℂ := T u
  have hzZ : z ∈ Zset := ⟨hr'T u (addCases_mem_ball hr' hw hyn), fun i =>
    hvan (gh i) (Finset.mem_image_of_mem gh (Finset.mem_univ i))⟩
  have hw_in : w j₀ ∈ avoid := by
    have : T.symm z (Fin.castAdd m j₀) = w j₀ := by simp [z, u]
    rw [← this]; exact Finset.mem_image_of_mem _ (hfZ.mem_toFinset.mpr hzZ)
  exact hΦw (Finset.prod_eq_zero hw_in (sub_self _))

/-! ### 5. Final Assembly: Dmitri Zaitsev's Holomorphic-Germ Bézout Inequality -/

lemma span_addCases_eq {n p q : ℕ} (a : Fin p → HolomorphicGerm n) (b : Fin q → HolomorphicGerm n) :
    Ideal.span (Set.range (Fin.addCases a b : Fin (p + q) → HolomorphicGerm n)) =
      Ideal.span (Set.range a ∪ Set.range b) := by
  congr 1; ext x; simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    exact Fin.addCases (fun i => Or.inl ⟨i, by simp⟩) (fun j => Or.inr ⟨j, by simp⟩) k
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd q i, by simp⟩
    · exact ⟨Fin.natAdd p j, by simp⟩

lemma ofList_ofFn_addCases {n p q : ℕ} (a : Fin p → HolomorphicGerm n)
    (b : Fin q → HolomorphicGerm n) :
    Ideal.ofList (List.ofFn (Fin.addCases a b : Fin (p + q) → HolomorphicGerm n)) =
      Ideal.span (Set.range a) ⊔ Ideal.span (Set.range b) := by
  rw [Ideal.ofList, ← Ideal.span_union, ← span_addCases_eq]
  congr 1; ext x; simp [List.mem_ofFn]

lemma ofFn_addCases_eq_append {α : Type*} {p q : ℕ} (a : Fin p → α) (b : Fin q → α) :
    List.ofFn (Fin.addCases a b : Fin (p + q) → α) = List.ofFn a ++ List.ofFn b := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  simp only [List.getElem_ofFn]
  by_cases hkp : k < p
  · rw [List.getElem_append_left (by simpa using hkp), List.getElem_ofFn]
    have : (⟨k, by simpa using hk1⟩ : Fin (p + q)) = Fin.castAdd q ⟨k, hkp⟩ := Fin.ext rfl
    rw [this, Fin.addCases_left]
  · rw [List.getElem_append_right (by simpa using hkp), List.getElem_ofFn]
    have : (⟨k, by simpa using hk1⟩ : Fin (p + q)) =
        Fin.natAdd p ⟨k - p, by simp at hk1; omega⟩ := Fin.ext (by simp; omega)
    rw [this, Fin.addCases_right]; congr 1; ext; simp

lemma isWeaklyRegular_quot_of_isWeaklyRegular_append : ∀ (m : ℕ) {R : Type*} [CommRing R]
    (xs ys : List R), xs.length = m → RingTheory.Sequence.IsWeaklyRegular R (xs ++ ys) →
    RingTheory.Sequence.IsWeaklyRegular (R ⧸ Ideal.ofList xs) ys
  | 0, R, _, xs, ys, hlen, hreg => by
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
    have hbot : Ideal.ofList ([] : List R) = ⊥ := by simp [Ideal.ofList]
    let e : R ≃ₗ[R] (R ⧸ Ideal.ofList ([] : List R)) :=
      { (RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hbot.symm) with
        map_smul' := fun _ _ => rfl }
    exact isWeaklyRegular_of_linearEquiv e hreg
  | m + 1, R, _, xs, ys, hlen, hreg => by
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
    simp only [List.cons_append] at hreg
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
    let Ix : Ideal R := Ideal.span ({x} : Set R)
    let S := R ⧸ Ix
    have hwS : RingTheory.Sequence.IsWeaklyRegular S
        (xs.map (Ideal.Quotient.mk Ix) ++ ys.map (Ideal.Quotient.mk Ix)) := by
      rw [← List.map_append]
      exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S S (xs ++ ys)).mpr
        (isWeaklyRegular_of_linearEquiv (quotSMulTopEquivQuot x) hreg.2)
    have hih := isWeaklyRegular_quot_of_isWeaklyRegular_append m
      (xs.map (Ideal.Quotient.mk (Ideal.span ({x} : Set R))))
      (ys.map (Ideal.Quotient.mk (Ideal.span ({x} : Set R))))
      (by simp [Nat.succ.inj hlen]) hwS
    let eQ : (S ⧸ Ideal.ofList (xs.map (Ideal.Quotient.mk _))) ≃+* (R ⧸ Ideal.ofList (x :: xs)) :=
      (Ideal.quotEquivOfEq (ideal_ofList_cons_map x xs)).trans
        (DoubleQuot.quotQuotEquivQuotOfLE
          (span_singleton_le_iff.mpr (Ideal.subset_span (by simp))))
    have hmap := (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
      S (S ⧸ Ideal.ofList (xs.map (Ideal.Quotient.mk Ix))) ys).mp hih
    let eL : (S ⧸ Ideal.ofList (xs.map (Ideal.Quotient.mk _))) ≃ₗ[R]
        (R ⧸ Ideal.ofList (x :: xs)) :=
      { eQ with
        map_smul' := fun _ u => by
          rcases Ideal.Quotient.mk_surjective u with ⟨s, rfl⟩
          rcases Ideal.Quotient.mk_surjective s with ⟨_, rfl⟩; rfl }
    exact isWeaklyRegular_of_linearEquiv eL hmap

/-- If `R` is a finite free `𝒪_q`-module via `tuplePullback φ hφ` (`R = 𝒪_n ⧸ I`) and `φ` spans
`𝔪_q` via `coordList q`, then `finrank 𝒪_q R = length_ℂ (𝒪_n ⧸ (I ⊔ span (range φ)))`. -/
lemma finrank_holomorphic_eq_length {q n : ℕ} (I : Ideal (HolomorphicGerm n))
    (φ : Fin q → HolomorphicGerm n)
    (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (HolomorphicGerm n ⧸ I)
      ((coordList q).map (tuplePullback φ hφ)))
    (hlen : Module.length ℂ (HolomorphicGerm n ⧸ (I ⊔ Ideal.span (Set.range φ))) < ⊤) :
    letI : Algebra (HolomorphicGerm q) (HolomorphicGerm n ⧸ I) :=
      ((Ideal.Quotient.mk I).comp (tuplePullback φ hφ).toRingHom).toAlgebra
    Module.Free (HolomorphicGerm q) (HolomorphicGerm n ⧸ I) ∧
    (Module.finrank (HolomorphicGerm q) (HolomorphicGerm n ⧸ I) : ℕ∞) =
      Module.length ℂ (HolomorphicGerm n ⧸ (I ⊔ Ideal.span (Set.range φ))) := by
  have hmap_mQ : (IsLocalRing.maximalIdeal (HolomorphicGerm q)).map (tuplePullback φ hφ).toRingHom =
      Ideal.span (Set.range φ) := by
    rw [maximalIdeal_eq_span_coord, Ideal.map_span]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hy⟩ => ⟨j, (tuplePullback_coordGerm φ hφ j).symm.trans hy⟩,
      fun ⟨j, hj⟩ => ⟨coordGerm j, ⟨j, rfl⟩, (tuplePullback_coordGerm φ hφ j).trans hj⟩⟩
  exact miracle_free_and_length (tuplePullback φ hφ).toRingHom I (coordList q)
    (coordList_span_eq_maximalIdeal q) hreg (finite_preparation φ hφ I hlen)
    (fun c => (tuplePullback φ hφ).commutes c)
    (fun y => by
      rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
      exact ⟨evalZeroAlgHom q a, Ideal.Quotient.eq.mpr ((mem_maximalIdeal_holomorphicGerm _).mpr (by simp))⟩)
    hmap_mQ

/-- **Main Theorem (`mo-304954`)**: For all `p, q : ℕ` and holomorphic germs `f_1,...,f_p, g_1,...,g_q`
at `0 ∈ ℂ^{p+q}` with `mult(f) ≠ ⊤`, `mult(f, g) ≤ mult(f) * mult_V(g)`. -/
lemma finrank_two_free_bound {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsNoetherianRing B] (I : Ideal B)
    (f₁ f₂ : A →+* B)
    (hfin₁ : letI := ((Ideal.Quotient.mk I).comp f₁).toAlgebra; Module.Finite A (B ⧸ I))
    (hfree₁ : letI := ((Ideal.Quotient.mk I).comp f₁).toAlgebra; Module.Free A (B ⧸ I))
    (hfin₂ : letI := ((Ideal.Quotient.mk I).comp f₂).toAlgebra; Module.Finite A (B ⧸ I))
    (hfree₂ : letI := ((Ideal.Quotient.mk I).comp f₂).toAlgebra; Module.Free A (B ⧸ I))
    {M D : ℕ∞}
    (hM : (letI := ((Ideal.Quotient.mk I).comp f₁).toAlgebra
           (Module.finrank A (B ⧸ I) : ℕ∞)) = M)
    (hD : (letI := ((Ideal.Quotient.mk I).comp f₂).toAlgebra
           (Module.finrank A (B ⧸ I) : ℕ∞)) = D) :
    let hmin : (minimalPrimes (B ⧸ I)).Finite := minimalPrimes.finite_of_isNoetherianRing (B ⧸ I)
    ∃ dg : Ideal (B ⧸ I) → ℕ,
      (∀ P (hP : P ∈ minimalPrimes (B ⧸ I)),
        haveI : P.IsPrime := hP.1.1
        letI : Algebra A (B ⧸ I) := ((Ideal.Quotient.mk I).comp f₂).toAlgebra
        letI : Algebra (FractionRing A) (FractionRing ((B ⧸ I) ⧸ P)) :=
          (residueFieldAlgOfDisjoint A (B ⧸ I) P
            (fun _ ha => minimalPrime_disjoint_algebraMap_nzd A (B ⧸ I) hP ha)).toAlgebra
        0 < dg P ∧ FiniteDimensional (FractionRing A) (FractionRing ((B ⧸ I) ⧸ P)) ∧
        dg P = Module.finrank (FractionRing A) (FractionRing ((B ⧸ I) ⧸ P))) ∧
      D ≤ M * ((∑ P ∈ hmin.toFinset.attach, dg P.1 : ℕ) : ℕ∞) := by
  classical
  intro hmin
  let R := B ⧸ I
  let lenP : hmin.toFinset → ℕ∞ := fun P =>
    haveI : P.1.IsPrime := (hmin.mem_toFinset.mp P.2).1.1
    Module.length (Localization.AtPrime P.1) (Localization.AtPrime P.1)
  have hsum_le : ∑ P ∈ hmin.toFinset.attach, lenP P ≤ M := by
    let _ : Algebra A R := ((Ideal.Quotient.mk I).comp f₁).toAlgebra
    have : Module.Finite A R := hfin₁
    have : Module.Free A R := hfree₁
    obtain ⟨dl, hdl_pos, hdl_sum⟩ := finrank_eq_sum_minimalPrimes A R
    rw [← hM, hdl_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have hle := mul_le_mul' (le_rfl : lenP P ≤ lenP P)
      (ENat.natCast_le_natCast.mpr (hdl_pos P.1 (hmin.mem_toFinset.mp P.2)).1)
    rw [Nat.cast_one, mul_one] at hle; exact hle
  let _ : Algebra A R := ((Ideal.Quotient.mk I).comp f₂).toAlgebra
  have : Module.Finite A R := hfin₂
  have : Module.Free A R := hfree₂
  obtain ⟨dg, hdg_spec, hdg_sum⟩ := finrank_eq_sum_minimalPrimes A R
  let Sdg : ℕ := ∑ P ∈ hmin.toFinset.attach, dg P.1
  refine ⟨dg, hdg_spec, ?_⟩
  calc D = ∑ P ∈ hmin.toFinset.attach, lenP P * (dg P.1 : ℕ∞) := by rw [← hD, hdg_sum]
    _ ≤ ∑ P ∈ hmin.toFinset.attach, lenP P * (Sdg : ℕ∞) :=
          Finset.sum_le_sum fun P hP => mul_le_mul' (le_rfl : lenP P ≤ lenP P)
            (ENat.natCast_le_natCast.mpr (Finset.single_le_sum (f := fun Q : hmin.toFinset => dg Q.1)
              (fun _ _ => Nat.zero_le _) hP))
    _ = (∑ P ∈ hmin.toFinset.attach, lenP P) * (Sdg : ℕ∞) := (Finset.sum_mul _ _ _).symm
    _ ≤ M * (Sdg : ℕ∞) := mul_le_mul' hsum_le le_rfl

lemma restrictedFiberMult_eq_top_of_length_top {p q : ℕ}
    (f : Fin p → HolomorphicGerm (p + q)) (g : Fin q → HolomorphicGerm (p + q))
    (hf_max : ∀ i, f i ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (p + q)))
    (hg_max : ∀ j, g j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (p + q)))
    (hD_top : Module.length ℂ
      (HolomorphicGerm (p + q) ⧸ Ideal.span (Set.range (Fin.addCases f g))) = ⊤) :
    restrictedFiberMult f g = ⊤ := by
  rw [eq_top_iff]
  refine le_iInf fun F => le_iInf fun G => le_iInf fun W => ?_
  let fg : Fin (p + q) → HolomorphicGerm (p + q) := Fin.addCases f g
  obtain ⟨r₀, fh, hr₀, _, hfh⟩ := exists_common_ball_rep fg one_pos
  rcases Metric.isOpen_iff.mp W.2.1 0 W.2.2 with ⟨rW, hrW, hrWs⟩
  have hevF : ∀ i : Fin p, (fun z => F.1 z i) =ᶠ[nhds 0] fh (Fin.castAdd q i) := fun i =>
    Filter.Germ.coe_eq.mp (by
      rw [F.2 i, (hfh (Fin.castAdd q i)).2]
      exact congrArg Subtype.val ((@Fin.addCases_left p q (fun _ => HolomorphicGerm (p + q)) f g) i).symm)
  have hevG : ∀ j : Fin q, (fun z => G.1 z j) =ᶠ[nhds 0] fh (Fin.natAdd p j) := fun j =>
    Filter.Germ.coe_eq.mp (by
      rw [G.2 j, (hfh (Fin.natAdd p j)).2]
      exact congrArg Subtype.val ((@Fin.addCases_right p q (fun _ => HolomorphicGerm (p + q)) f g) j).symm)
  have hev_all : ∀ᶠ z in nhds (0 : Fin (p + q) → ℂ),
      z ∈ ball 0 (min r₀ rW) ∧
      (∀ i, F.1 z i = fh (Fin.castAdd q i) z) ∧
      (∀ j, G.1 z j = fh (Fin.natAdd p j) z) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds (mem_ball_self (lt_min hr₀ hrW)))
      (Filter.Eventually.and (eventually_all.mpr hevF) (eventually_all.mpr hevG))
  rcases Metric.mem_nhds_iff.mp hev_all with ⟨r, hr, hrs⟩
  have hfg_max : ∀ k : Fin (p + q), fg k ∈ IsLocalRing.maximalIdeal (HolomorphicGerm (p + q)) :=
    fun k => Fin.addCases
      (fun i => by dsimp only [fg]; rw [Fin.addCases_left]; exact hf_max i)
      (fun j => by dsimp only [fg]; rw [Fin.addCases_right]; exact hg_max j) k
  have hfh_r : ∀ k : Fin (p + q), DifferentiableOn ℂ (fh k) (ball 0 r) := fun k =>
    (hfh k).1.mono fun z hz => ball_subset_ball (min_le_left r₀ rW) (hrs hz).1
  have hinf := infinite_zeros_of_length_top fg hfg_max hD_top hr fh hfh_r (fun k => (hfh k).2)
  have hsub : {z ∈ ball (0 : Fin (p + q) → ℂ) r | ∀ k, fh k z = 0} ⊆
      {z ∈ W.1 | F.1 z = 0 ∧ G.1 z = 0} := fun z ⟨hz, hall⟩ =>
    ⟨hrWs (ball_subset_ball (min_le_right r₀ rW) (hrs hz).1),
     funext fun i => ((hrs hz).2.1 i).trans (hall (Fin.castAdd q i)),
     funext fun j => ((hrs hz).2.2 j).trans (hall (Fin.natAdd p j))⟩
  have henc : Set.encard {z ∈ W.1 | F.1 z = 0 ∧ G.1 z = 0} = ⊤ :=
    Set.Infinite.encard_eq (hinf.mono hsub)
  exact le_iSup_of_le (0 : Fin q → ℂ) henc.ge

lemma finrank_over_domain_comap_surj {O G R : Type*} [CommRing O] [IsDomain O]
    [CommRing G] [CommRing R] (fG : O →+* G) (fR : O →+* R) (π : G →+* R)
    (hsurj : Function.Surjective π) (hcomp : π.comp fG = fR)
    (P : Ideal R) (hPp : P.IsPrime)
    (hdisjG : ∀ a : O, a ≠ 0 → fG a ∉ P.comap π)
    (hdisjR : ∀ a : O, a ≠ 0 → fR a ∉ P) :
    finrank_over_domain fG (P.comap π)
      (by have := hPp; exact Ideal.IsPrime.comap π) hdisjG =
    finrank_over_domain fR P hPp hdisjR := by
  have : P.IsPrime := hPp
  let Q : Ideal G := P.comap π
  have : Q.IsPrime := Ideal.IsPrime.comap π
  let _ : Algebra O G := fG.toAlgebra
  let _ : Algebra O R := fR.toAlgebra
  let K := FractionRing O
  let F1 := FractionRing (G ⧸ Q)
  let F2 := FractionRing (R ⧸ P)
  let _ : Algebra K F1 := (residueFieldAlgOfDisjoint O G Q hdisjG).toAlgebra
  let _ : Algebra K F2 := (residueFieldAlgOfDisjoint O R P hdisjR).toAlgebra
  let eR : (G ⧸ Q) ≃+* (R ⧸ P) :=
    (Ideal.quotEquivOfEq (show Q = RingHom.ker ((Ideal.Quotient.mk P).comp π) by
      ext y; change π y ∈ P ↔ Ideal.Quotient.mk P (π y) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).symm)).trans
      (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hsurj))
  let fwd : F1 →+* F2 :=
    IsLocalization.lift (M := nonZeroDivisors (G ⧸ Q))
      (g := (algebraMap (R ⧸ P) F2).comp eR.toRingHom) fun y =>
      isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors (algebraMap (R ⧸ P) F2)
        (IsFractionRing.injective (R ⧸ P) F2) (mem_nonZeroDivisors_of_ne_zero fun h0 =>
          nonZeroDivisors.ne_zero y.2 (eR.injective (h0.trans (map_zero eR).symm))))
  let bwd : F2 →+* F1 :=
    IsLocalization.lift (M := nonZeroDivisors (R ⧸ P))
      (g := (algebraMap (G ⧸ Q) F1).comp eR.symm.toRingHom) fun y =>
      isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors (algebraMap (G ⧸ Q) F1)
        (IsFractionRing.injective (G ⧸ Q) F1) (mem_nonZeroDivisors_of_ne_zero fun h0 =>
          nonZeroDivisors.ne_zero y.2 (eR.symm.injective (h0.trans (map_zero eR.symm).symm))))
  have hfw0 : ∀ z : G ⧸ Q, fwd (algebraMap (G ⧸ Q) F1 z) = algebraMap (R ⧸ P) F2 (eR z) :=
    fun z => IsLocalization.lift_eq _ z
  have hbw0 : ∀ z : R ⧸ P, bwd (algebraMap (R ⧸ P) F2 z) = algebraMap (G ⧸ Q) F1 (eR.symm z) :=
    fun z => IsLocalization.lift_eq _ z
  have hfb : fwd.comp bwd = RingHom.id F2 := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (R ⧸ P))
    refine RingHom.ext fun x => ?_
    change fwd (bwd (algebraMap (R ⧸ P) F2 x)) = algebraMap (R ⧸ P) F2 x
    rw [hbw0, hfw0, eR.apply_symm_apply]
  have hbf : bwd.comp fwd = RingHom.id F1 := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (G ⧸ Q))
    refine RingHom.ext fun x => ?_
    change bwd (fwd (algebraMap (G ⧸ Q) F1 x)) = algebraMap (G ⧸ Q) F1 x
    rw [hfw0, hbw0, eR.symm_apply_apply]
  have hcomm : fwd.comp (algebraMap K F1) = algebraMap K F2 := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors O)
    refine RingHom.ext fun a => ?_
    change fwd (residueFieldAlgOfDisjoint O G Q hdisjG (algebraMap O K a)) =
      residueFieldAlgOfDisjoint O R P hdisjR (algebraMap O K a)
    have hr1 : residueFieldAlgOfDisjoint O G Q hdisjG (algebraMap O K a) =
        algebraMap (G ⧸ Q) F1 (Ideal.Quotient.mk Q (fG a)) := IsLocalization.lift_eq _ a
    have hr2 : residueFieldAlgOfDisjoint O R P hdisjR (algebraMap O K a) =
        algebraMap (R ⧸ P) F2 (Ideal.Quotient.mk P (fR a)) := IsLocalization.lift_eq _ a
    have hfw : ∀ z : G ⧸ Q, fwd (algebraMap (G ⧸ Q) F1 z) = algebraMap (R ⧸ P) F2 (eR z) :=
      fun z => IsLocalization.lift_eq _ z
    rw [hr1, hr2, hfw]
    exact congrArg (fun r => algebraMap (R ⧸ P) F2 (Ideal.Quotient.mk P r))
      (RingHom.congr_fun hcomp a)
  let eF : F1 ≃ₗ[K] F2 :=
    { RingEquiv.ofRingHom fwd bwd hfb hbf with
      map_smul' := fun c x => by
        change fwd (algebraMap K F1 c * x) = algebraMap K F2 c * fwd x
        rw [map_mul, show fwd (algebraMap K F1 c) = algebraMap K F2 c from
          RingHom.congr_fun hcomm c] }
  exact LinearEquiv.finrank_eq eF

lemma finite_comap_surj {O G R : Type*} [CommRing O] [IsNoetherianRing O]
    [CommRing G] [CommRing R] (fG : O →+* G) (fR : O →+* R) (π : G →+* R)
    (hcomp : π.comp fG = fR) (P : Ideal R)
    (hfin : letI := fR.toAlgebra; Module.Finite O R) :
    letI := ((Ideal.Quotient.mk (P.comap π)).comp fG).toAlgebra
    Module.Finite O (G ⧸ P.comap π) :=
  finite_of_inj_alg ((Ideal.Quotient.mk (P.comap π)).comp fG)
    ((Ideal.Quotient.mk P).comp fR)
    (Ideal.Quotient.lift (P.comap π) ((Ideal.Quotient.mk P).comp π)
      fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    (RingHom.ext fun a => congrArg (Ideal.Quotient.mk P) (RingHom.congr_fun hcomp a))
    (fun x y hxy => by
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
      exact Ideal.Quotient.eq.mpr (by
        change π (a - b) ∈ P; rw [map_sub]; exact Ideal.Quotient.eq.mp hxy))
    (finite_of_surj_alg fR ((Ideal.Quotient.mk P).comp fR) (Ideal.Quotient.mk P)
      (RingHom.ext fun _ => rfl) Ideal.Quotient.mk_surjective hfin)

theorem bezout_holomorphic_germs :
    ∀ (p q : ℕ) (f : Fin p → HolomorphicGerm (p + q)) (g : Fin q → HolomorphicGerm (p + q)),
      germMult f ≠ ⊤ →
      germMult (Fin.addCases f g) ≤ germMult f * restrictedFiberMult f g := by
  classical
  intro p q f g hf_ne_top
  -- Bound `germMult (Fin.addCases f g) ≤ Module.length ℂ (𝒪_{p+q} ⧸ span (range (addCases f g)))`!
  let n := p + q
  let D : ℕ∞ := Module.length ℂ (HolomorphicGerm n ⧸ Ideal.span (Set.range (Fin.addCases f g)))
  have hgm_le_D : germMult (Fin.addCases f g) ≤ D := by
    refine (iInf_le _ (fun _ => 0)).trans ?_
    have hempty : (Set.range fun j : Fin (n - n) => linearGerm ((0 : (Fin n → ℂ) →ₗ[ℂ] ℂ))) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨j, _⟩; exact Nat.not_lt_zero j.1 (by simpa using j.2)
    change Module.length ℂ (HolomorphicGerm n ⧸ Ideal.span
      (Set.range (Fin.addCases f g) ∪ Set.range fun j : Fin (n - n) => linearGerm 0)) ≤ D
    rw [hempty, Set.union_empty]
  -- Attain `M : ℕ` with `germMult f = M` at some tuple of linear forms `l₀`!
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hf_ne_top
  have hex_l : ∃ l : Fin q → ((Fin n → ℂ) →ₗ[ℂ] ℂ),
      Module.length ℂ (HolomorphicGerm n ⧸
        Ideal.span (Set.range f ∪ Set.range fun j => linearGerm (l j))) = (M : ℕ∞) := by
    have hlt : germMult f < ((M + 1 : ℕ) : ℕ∞) := by
      rw [← hM]; exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self M)
    rcases (iInf_lt_iff.mp hlt) with ⟨l', hl'⟩
    have hle : (M : ℕ∞) ≤ _ := hM.trans_le (iInf_le _ l')
    have hsub : n - p = q := Nat.add_sub_cancel_left p q
    let l : Fin q → ((Fin n → ℂ) →ₗ[ℂ] ℂ) := fun j => l' (Fin.cast hsub.symm j)
    have hrange : (Set.range fun j : Fin q => linearGerm (l j)) =
        (Set.range fun j : Fin (n - p) => linearGerm (l' j)) := by
      ext x; simp only [Set.mem_range, l]
      exact ⟨fun ⟨j, hj⟩ => ⟨Fin.cast hsub.symm j, hj⟩,
        fun ⟨j, hj⟩ => ⟨Fin.cast hsub j, by simpa using hj⟩⟩
    refine ⟨l, le_antisymm ?_ (by rwa [hrange])⟩
    rw [hrange]
    obtain ⟨M', hM'⟩ := ENat.ne_top_iff_exists.mp (hl'.trans_le le_top |> fun _ => hl'.ne_top)
    rw [← hM'] at hl' ⊢
    exact ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hl'))
  rcases hex_l with ⟨l, hlM⟩
  let lg : Fin q → HolomorphicGerm n := fun j => linearGerm (l j)
  have hlg_max : ∀ j : Fin q, lg j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n) := fun j =>
    (mem_maximalIdeal_holomorphicGerm (lg j)).mpr (map_zero (l j))
  -- Case 1: Some `f i ∉ 𝔪_n` (is a unit) — then `D = 0 ≤ RHS`!
  by_cases hf_max : ¬ ∀ i : Fin p, f i ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)
  · push Not at hf_max; rcases hf_max with ⟨i, hfi⟩
    have hu : IsUnit (f i) := IsLocalRing.notMem_maximalIdeal.mp hfi
    have htop : Ideal.span (Set.range (Fin.addCases f g)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Fin.castAdd q i, by simp⟩) hu
    have hD0 : D = 0 := by
      dsimp [D]; rw [htop, Module.length_eq_zero_iff]; exact inferInstance
    exact (hgm_le_D.trans_eq hD0).trans zero_le
  push Not at hf_max
  -- Since all `f i, lg j ∈ 𝔪_n`, `M ≥ 1`!
  have hM_pos : 1 ≤ M := by
    have hproper : Ideal.span (Set.range f ∪ Set.range lg) ≤
        IsLocalRing.maximalIdeal (HolomorphicGerm n) :=
      Ideal.span_le.mpr fun _ hx => hx.elim (fun ⟨i, hi⟩ => hi ▸ hf_max i) (fun ⟨j, hj⟩ => hj ▸ hlg_max j)
    have hnt : Nontrivial (HolomorphicGerm n ⧸ Ideal.span (Set.range f ∪ Set.range lg)) :=
      Ideal.Quotient.nontrivial_iff.mpr (fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal (HolomorphicGerm n)).ne_top (eq_top_iff.mpr (htop ▸ hproper)))
    have hne0 : (M : ℕ∞) ≠ 0 := by
      rw [← hlM, ne_eq, Module.length_eq_zero_iff, not_subsingleton_iff_nontrivial]; exact hnt
    have hM0 : M ≠ 0 := fun h0 => hne0 (by simp [h0])
    omega
  -- Case 2: Shift `g` to `g₀ j := g j - g j (0) ∈ 𝔪_n`! If some `g j ∉ 𝔪_n`, `D = 0 ≤ RHS`!
  by_cases hg_max : ¬ ∀ j : Fin q, g j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)
  · push Not at hg_max; rcases hg_max with ⟨j, hgj⟩
    have hu : IsUnit (g j) := IsLocalRing.notMem_maximalIdeal.mp hgj
    have htop : Ideal.span (Set.range (Fin.addCases f g)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Fin.natAdd p j, by simp⟩) hu
    have hD0 : D = 0 := by
      dsimp [D]; rw [htop, Module.length_eq_zero_iff]; exact inferInstance
    exact (hgm_le_D.trans_eq hD0).trans zero_le
  push Not at hg_max
  -- Case 3: `D = ⊤`! By `infinite_zeros_of_length_top`, `restrictedFiberMult f g = ⊤`, and `M * ⊤ = ⊤`!
  by_cases hD_top : D = ⊤
  · have hrf_top : restrictedFiberMult f g = ⊤ :=
      restrictedFiberMult_eq_top_of_length_top f g hf_max hg_max hD_top
    have hM0 : (M : ℕ∞) ≠ 0 := fun h0 => by
      have : M = 0 := Nat.cast_eq_zero.mp h0; omega
    calc germMult (Fin.addCases f g) ≤ ⊤ := le_top
      _ = (M : ℕ∞) * ⊤ := (ENat.mul_top hM0).symm
      _ = germMult f * restrictedFiberMult f g := by rw [hM, hrf_top]
  -- Case 4 (Core Case!): Both `M < ⊤` and `D < ⊤`, and all `f i, lg j, g j ∈ 𝔪_n`!
  have hD_lt : D < ⊤ := lt_top_iff_ne_top.mpr hD_top
  have hM_lt : Module.length ℂ (HolomorphicGerm n ⧸ Ideal.span (Set.range f ∪ Set.range lg)) < ⊤ := by
    rw [hlM]; exact ENat.natCast_lt_top M
  let If : Ideal (HolomorphicGerm n) := Ideal.span (Set.range f)
  let R := HolomorphicGerm n ⧸ If
  -- Both `(f, lg)` and `(f, g)` are systems of parameters of length `n` in the `n`-dim CM local ring `𝒪_n`,
  -- hence regular sequences on `𝒪_n`!
  have hsop_reg : ∀ (φ : Fin q → HolomorphicGerm n)
      (hφ : ∀ j, φ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)),
      Module.length ℂ (HolomorphicGerm n ⧸ (If ⊔ Ideal.span (Set.range φ))) < ⊤ →
      RingTheory.Sequence.IsWeaklyRegular R ((coordList q).map (tuplePullback φ hφ)) := by
    intro φ hφ hlenφ
    let seq : List (HolomorphicGerm n) := List.ofFn (Fin.addCases f φ)
    have hseq_len : seq.length = n := by simp [seq, n]
    have hseq_mem : ∀ x ∈ seq, x ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
      intro x hx; rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
      exact Fin.addCases (fun i => by rw [Fin.addCases_left]; exact hf_max i)
        (fun j => by rw [Fin.addCases_right]; exact hφ j) k
    have hseq_id : Ideal.ofList seq = If ⊔ Ideal.span (Set.range φ) :=
      ofList_ofFn_addCases f φ
    have hseq_dim : ringKrullDim (HolomorphicGerm n ⧸ Ideal.ofList seq) ≤ 0 := by
      rw [hseq_id]
      have : FiniteDimensional ℂ (HolomorphicGerm n ⧸ (If ⊔ Ideal.span (Set.range φ))) :=
        fd_of_length_lt_top ℂ _ hlenφ
      have : IsArtinianRing (HolomorphicGerm n ⧸ (If ⊔ Ideal.span (Set.range φ))) :=
        isArtinian_of_tower ℂ inferInstance
      rw [ringKrullDim]
      by_cases hne : Nonempty (PrimeSpectrum (HolomorphicGerm n ⧸ (If ⊔ Ideal.span (Set.range φ))))
      · rw [Order.krullDim_eq_iSup_length]
        refine WithBot.coe_le_coe.mpr (iSup_le fun s => ?_)
        by_contra hpos; push Not at hpos
        have hs1 : 0 < s.length := by
          cases hl : s.length with
          | zero => simp [hl] at hpos
          | succ k => exact Nat.succ_pos k
        have hlt01 : (s ⟨0, by omega⟩).asIdeal < (s ⟨1, by omega⟩).asIdeal :=
          s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr Nat.zero_lt_one)
        have hm0 : (s ⟨0, by omega⟩).asIdeal.IsMaximal := Ideal.IsPrime.isMaximal' (s _).isPrime
        exact hlt01.ne (hm0.eq_of_le (s ⟨1, by omega⟩).isPrime.ne_top hlt01.le)
      · have : IsEmpty (PrimeSpectrum (HolomorphicGerm n ⧸ (If ⊔ Ideal.span (Set.range φ)))) :=
          not_nonempty_iff.mp hne
        rw [Order.krullDim_eq_bot]; exact bot_le
    have hreg := isCMLocal_isRegular_of_sop n (isCMLocal_holomorphicGerm n)
      seq hseq_len hseq_mem hseq_dim
    rw [show seq = List.ofFn f ++ List.ofFn φ from ofFn_addCases_eq_append f φ] at hreg
    have hIf_eq : Ideal.ofList (List.ofFn f) = If := by
      simp only [Ideal.ofList, If]; congr 1; ext x; simp [List.mem_ofFn]
    have hw1 : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn φ) := by
      have hw0 := isWeaklyRegular_quot_of_isWeaklyRegular_append p (List.ofFn f) (List.ofFn φ) (by simp) hreg.toIsWeaklyRegular
      let eI : (HolomorphicGerm n ⧸ Ideal.ofList (List.ofFn f)) ≃ₗ[HolomorphicGerm n] R :=
        Submodule.quotEquivOfEq _ _ hIf_eq
      exact isWeaklyRegular_of_linearEquiv eI hw0
    have hcoord_rev : ∀ k : ℕ, coordList k = (List.ofFn (fun j : Fin k => coordGerm j)).reverse := by
      intro k; induction k with
      | zero => simp [coordList]
      | succ k ih =>
        rw [coordList, ih, List.map_reverse, List.map_ofFn, List.ofFn_succ',
          List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact congrArg (fun l : List (HolomorphicGerm (k + 1)) => coordGerm (Fin.last k) :: l.reverse)
          (congrArg List.ofFn (funext (initEmbed_coordGerm k)))
    have hlist_rev : ∀ (k : ℕ) (ψ : Fin k → HolomorphicGerm n)
        (hψ : ∀ j, ψ j ∈ IsLocalRing.maximalIdeal (HolomorphicGerm n)),
        List.Perm ((coordList k).map (tuplePullback ψ hψ)) (List.ofFn ψ) := by
      intro k ψ hψ
      rw [hcoord_rev k, List.map_reverse, List.map_ofFn]
      have hfn : ((tuplePullback ψ hψ) ∘ fun j : Fin k => coordGerm j) = ψ :=
        funext fun j => tuplePullback_coordGerm ψ hψ j
      rw [hfn]; exact List.reverse_perm _
    -- Permute regular sequence on local ring `R`!
    have hIf_le : If ≤ IsLocalRing.maximalIdeal (HolomorphicGerm n) := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hf_max i
    have : IsLocalRing R := isLocalRing_quot (ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top hIf_le)
    have hmemR_map : ∀ y ∈ (List.ofFn φ).map (algebraMap (HolomorphicGerm n) R),
        y ∈ IsLocalRing.maximalIdeal R := fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
      exact mem_maximalIdeal_quot hIf_le (φ j) (hφ j)
    have hregR_map : RingTheory.Sequence.IsRegular R
        ((List.ofFn φ).map (algebraMap (HolomorphicGerm n) R)) :=
      (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmemR_map).mpr
        ((RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
          (R := HolomorphicGerm n) (S := R) (M := R) (rs := List.ofFn φ)).mpr hw1)
    have hpermR : RingTheory.Sequence.IsRegular R
        (((coordList q).map (tuplePullback φ hφ)).map (algebraMap (HolomorphicGerm n) R)) :=
      IsLocalRing.isRegular_of_perm hregR_map ((hlist_rev q φ hφ).symm.map _)
    exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
      (R := HolomorphicGerm n) (S := R) (M := R)
      (rs := (coordList q).map (tuplePullback φ hφ))).mp hpermR.1
  -- Apply Miracle Freeness + Jordan-Hölder degree decomposition to BOTH `l*` and `g*`!
  have hlen_l : Module.length ℂ (HolomorphicGerm n ⧸ (If ⊔ Ideal.span (Set.range lg))) < ⊤ := by
    rwa [← Ideal.span_union]
  have hlen_g : Module.length ℂ (HolomorphicGerm n ⧸ (If ⊔ Ideal.span (Set.range g))) < ⊤ := by
    rwa [← Ideal.span_union, ← span_addCases_eq]
  have hfree_l := finrank_holomorphic_eq_length If lg hlg_max (hsop_reg lg hlg_max hlen_l) hlen_l
  have hfree_g := finrank_holomorphic_eq_length If g hg_max (hsop_reg g hg_max hlen_g) hlen_g
  let hmin_fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨dg, hdg_spec, hD_le_prod⟩ := finrank_two_free_bound If
    (tuplePullback lg hlg_max).toRingHom (tuplePullback g hg_max).toRingHom
    (finite_preparation lg hlg_max If hlen_l) hfree_l.1
    (finite_preparation g hg_max If hlen_g) hfree_g.1
    (by rw [hfree_l.2, ← Ideal.span_union, hlM])
    (by rw [hfree_g.2, ← Ideal.span_union, ← span_addCases_eq])
  let _ : Algebra (HolomorphicGerm q) R :=
    ((Ideal.Quotient.mk If).comp (tuplePullback g hg_max).toRingHom).toAlgebra
  have _ : Module.Free (HolomorphicGerm q) R := hfree_g.1
  let Sdg : ℕ := ∑ P ∈ hmin_fin.toFinset.attach, dg P.1
  -- Finally show `(Sdg : ℕ∞) ≤ restrictedFiberMult f g` via `generic_fiber_card_ge` on graph primes in `𝒪_{q+n}`!
  suffices hfiber_bound : (Sdg : ℕ∞) ≤ restrictedFiberMult f g by
    rw [← hM]
    exact hgm_le_D.trans (hD_le_prod.trans (mul_le_mul' le_rfl hfiber_bound))
  -- Lift each `P ∈ minimalPrimes R` along the surjective map `π : 𝒪_{q+n} → R` (`(w, z) ↦ mk If (gr(w, z))`)!
  let gr := graphEvalAlgHom g hg_max
  let π : HolomorphicGerm (q + n) →+* R := (Ideal.Quotient.mk If).comp gr.toRingHom
  have hπ_surj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp (graphEval_surjective g hg_max)
  let liftG : Ideal R → Ideal (HolomorphicGerm (q + n)) := fun P => P.comap π
  have hlift_inj : Function.Injective liftG := fun P₁ P₂ h => by
    ext x; rcases hπ_surj x with ⟨y, rfl⟩
    exact Ideal.ext_iff.mp h y
  let SG : Finset (Ideal (HolomorphicGerm (q + n))) := hmin_fin.toFinset.image liftG
  have hSG_prime : ∀ Q ∈ SG, Q.IsPrime := fun Q hQ => by
    rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
    have : P.IsPrime := (hmin_fin.mem_toFinset.mp hP).1.1
    exact Ideal.IsPrime.comap π
  have hSG_disj : ∀ Q ∈ SG, ∀ a : HolomorphicGerm q, a ≠ 0 → firstEmbed q n a ∉ Q := by
    intro Q hQ a ha hm
    rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
    have hPm := hmin_fin.mem_toFinset.mp hP
    have hπa : π (firstEmbed q n a) = algebraMap (HolomorphicGerm q) R a := by
      change Ideal.Quotient.mk If (gr (firstEmbed q n a)) = _
      rw [graphEval_comp_firstEmbed]; rfl
    change π (firstEmbed q n a) ∈ P at hm
    rw [hπa] at hm
    exact minimalPrime_disjoint_algebraMap_nzd (HolomorphicGerm q) R hPm ha hm
  have hSG_fin : ∀ Q ∈ SG,
      letI : Algebra (HolomorphicGerm q) (HolomorphicGerm (q + n) ⧸ Q) :=
        ((Ideal.Quotient.mk Q).comp (firstEmbed q n).toRingHom).toAlgebra
      Module.Finite (HolomorphicGerm q) (HolomorphicGerm (q + n) ⧸ Q) := by
    intro Q hQ; rcases Finset.mem_image.mp hQ with ⟨P, _, rfl⟩
    exact finite_comap_surj (firstEmbed q n).toRingHom
      ((Ideal.Quotient.mk If).comp (tuplePullback g hg_max).toRingHom) π
      (RingHom.ext fun a => congrArg (Ideal.Quotient.mk If)
        (graphEval_comp_firstEmbed g hg_max a))
      P (finite_preparation g hg_max If hlen_g)
  have hdeg_eq : ∀ P (hP : P ∈ hmin_fin.toFinset),
      primeDeg (liftG P) (hSG_prime _ (Finset.mem_image_of_mem liftG hP))
        (hSG_disj _ (Finset.mem_image_of_mem liftG hP)) = dg P := by
    intro P hP
    have hPm := hmin_fin.mem_toFinset.mp hP
    exact (finrank_over_domain_comap_surj (firstEmbed q n).toRingHom
      ((Ideal.Quotient.mk If).comp (tuplePullback g hg_max).toRingHom) π hπ_surj
      (RingHom.ext fun a => congrArg (Ideal.Quotient.mk If)
        (graphEval_comp_firstEmbed g hg_max a))
      P hPm.1.1 (hSG_disj _ (Finset.mem_image_of_mem liftG hP))
      (fun _ ha => minimalPrime_disjoint_algebraMap_nzd _ R hPm ha)).trans
      (hdg_spec P hPm).2.2.symm
  -- Every `Q ∈ SG` contains the graph equations `f_i(z) = 0` and `w_j - g_j(z) = 0`!
  let sec : HolomorphicGerm n →ₐ[ℂ] HolomorphicGerm (q + n) :=
    compAlgHom (fun u : Fin (q + n) → ℂ => fun i : Fin n => u (Fin.natAdd q i))
      isOpen_univ (Set.mem_univ _)
      (differentiable_pi.mpr fun i => differentiable_apply (Fin.natAdd q i)).differentiableOn rfl
  obtain ⟨hgr_ker, hgr_sec⟩ := graphEval_ker_contains_graph g hg_max
  have hf_in_SG : ∀ Q ∈ SG, ∀ i : Fin p, sec (f i) ∈ Q := by
    intro Q hQ i; rcases Finset.mem_image.mp hQ with ⟨P, _, rfl⟩
    change Ideal.Quotient.mk If (gr (sec (f i))) ∈ P
    rw [hgr_sec (f i), Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))]
    exact P.zero_mem
  have hg_in_SG : ∀ Q ∈ SG, ∀ j : Fin q, coordGerm (Fin.castAdd n j) - sec (g j) ∈ Q := by
    intro Q hQ j; rcases Finset.mem_image.mp hQ with ⟨P, _, rfl⟩
    change Ideal.Quotient.mk If (gr (coordGerm (Fin.castAdd n j) - sec (g j))) ∈ P
    have h0 : gr (coordGerm (Fin.castAdd n j) - sec (g j)) = 0 := hgr_ker j
    rw [h0, map_zero]; exact P.zero_mem
  -- Now take arbitrary representatives `F, G` and open neighborhood `0 ∈ W`!
  refine le_iInf fun F => le_iInf fun G => le_iInf fun W => ?_
  obtain ⟨r₀, fh, hr₀, _, hfh⟩ := exists_common_ball_rep (Fin.addCases f g) one_pos
  rcases Metric.isOpen_iff.mp W.2.1 0 W.2.2 with ⟨rW, hrW, hrWs⟩
  have hevF : ∀ i : Fin p, (fun z => F.1 z i) =ᶠ[nhds 0] fh (Fin.castAdd q i) := fun i =>
    Filter.Germ.coe_eq.mp (by rw [F.2 i, (hfh (Fin.castAdd q i)).2]; simp)
  have hevG : ∀ j : Fin q, (fun z => G.1 z j) =ᶠ[nhds 0] fh (Fin.natAdd p j) := fun j =>
    Filter.Germ.coe_eq.mp (by rw [G.2 j, (hfh (Fin.natAdd p j)).2]; simp)
  have hev_all : ∀ᶠ z in nhds (0 : Fin n → ℂ),
      z ∈ ball 0 (min r₀ rW) ∧
      (∀ i, F.1 z i = fh (Fin.castAdd q i) z) ∧
      (∀ j, G.1 z j = fh (Fin.natAdd p j) z) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds (mem_ball_self (lt_min hr₀ hrW)))
      (Filter.Eventually.and (eventually_all.mpr hevF) (eventually_all.mpr hevG))
  rcases Metric.mem_nhds_iff.mp hev_all with ⟨r, hr, hrs⟩
  have hsub_r0 : ball (0 : Fin n → ℂ) r ⊆ ball 0 r₀ := fun z hz =>
    ball_subset_ball (min_le_left r₀ rW) (hrs hz).1
  let eqF : Fin p → BallHolomorphic (q + n) r := fun i =>
    ⟨fun u => fh (Fin.castAdd q i) (fun k => u (Fin.natAdd q k)),
     ((hfh (Fin.castAdd q i)).1.mono hsub_r0).comp
       (differentiable_pi.mpr fun k => differentiable_apply (Fin.natAdd q k)).differentiableOn
       fun u hu => by
         rw [mem_ball_zero_iff] at hu ⊢; rw [pi_norm_lt_iff hr]
         intro k; exact (norm_le_pi_norm u _).trans_lt hu⟩
  let eqG : Fin q → BallHolomorphic (q + n) r := fun j =>
    ⟨fun u => u (Fin.castAdd n j) - fh (Fin.natAdd p j) (fun k => u (Fin.natAdd q k)),
     (differentiable_apply (Fin.castAdd n j)).differentiableOn.sub
       (((hfh (Fin.natAdd p j)).1.mono hsub_r0).comp
         (differentiable_pi.mpr fun k => differentiable_apply (Fin.natAdd q k)).differentiableOn
         fun u hu => by
           rw [mem_ball_zero_iff] at hu ⊢; rw [pi_norm_lt_iff hr]
           intro k; exact (norm_le_pi_norm u _).trans_lt hu)⟩
  let genAll : Finset (BallHolomorphic (q + n) r) :=
    (Finset.univ.image eqF) ∪ (Finset.univ.image eqG)
  have hgenAll : ∀ Q (hQ : Q ∈ SG), ∀ h ∈ genAll, ballToGermRingHom hr h ∈ Q := by
    intro Q hQ h hh
    rcases Finset.mem_union.mp hh with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      have hfi : (↑(fh (Fin.castAdd q i)) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = (f i).1 := by
        rw [(hfh (Fin.castAdd q i)).2]
        exact congrArg Subtype.val ((@Fin.addCases_left p q (fun _ => HolomorphicGerm (p + q)) f g) i)
      have hproj_diff : DifferentiableOn ℂ
          (fun u : Fin (q + n) → ℂ => fun k : Fin n => u (Fin.natAdd q k)) Set.univ :=
        (differentiable_pi.mpr fun k : Fin n =>
          (differentiable_apply (Fin.natAdd q k) :
            Differentiable ℂ fun u : Fin (q + n) → ℂ => u (Fin.natAdd q k))).differentiableOn
      have hsc : (sec (f i)).1 =
          (↑(fh (Fin.castAdd q i) ∘
            fun u : Fin (q + n) → ℂ => fun k : Fin n => u (Fin.natAdd q k)) :
            Filter.Germ (nhds (0 : Fin (q + n) → ℂ)) ℂ) :=
        compAlgHom_coe (fun u : Fin (q + n) → ℂ => fun k : Fin n => u (Fin.natAdd q k))
          isOpen_univ (Set.mem_univ _) hproj_diff rfl (f i) (fh (Fin.castAdd q i)) hfi
      have heq : ballToGermRingHom hr (eqF i) = sec (f i) := by
        apply Subtype.ext
        have h1 := ballToGermRingHom_val hr (eqF i)
        rw [h1, hsc]; rfl
      rw [heq]; exact hf_in_SG Q hQ i
    · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      have hgj : (↑(fh (Fin.natAdd p j)) : Filter.Germ (nhds (0 : Fin n → ℂ)) ℂ) = (g j).1 := by
        rw [(hfh (Fin.natAdd p j)).2]
        exact congrArg Subtype.val ((@Fin.addCases_right p q (fun _ => HolomorphicGerm (p + q)) f g) j)
      have hproj_diff : DifferentiableOn ℂ
          (fun u : Fin (q + n) → ℂ => fun k : Fin n => u (Fin.natAdd q k)) Set.univ :=
        (differentiable_pi.mpr fun k : Fin n =>
          (differentiable_apply (Fin.natAdd q k) :
            Differentiable ℂ fun u : Fin (q + n) → ℂ => u (Fin.natAdd q k))).differentiableOn
      have hs : (sec (g j)).1 =
          (↑(fh (Fin.natAdd p j) ∘
            fun u : Fin (q + n) → ℂ => fun k : Fin n => u (Fin.natAdd q k)) :
            Filter.Germ (nhds (0 : Fin (q + n) → ℂ)) ℂ) :=
        compAlgHom_coe (fun u : Fin (q + n) → ℂ => fun k : Fin n => u (Fin.natAdd q k))
          isOpen_univ (Set.mem_univ _) hproj_diff rfl (g j) (fh (Fin.natAdd p j)) hgj
      have heq : ballToGermRingHom hr (eqG j) = coordGerm (Fin.castAdd n j) - sec (g j) := by
        apply Subtype.ext
        have h1 := ballToGermRingHom_val hr (eqG j)
        have h2 : (coordGerm (Fin.castAdd n j) - sec (g j)).1 =
            (coordGerm (Fin.castAdd n j)).1 - (sec (g j)).1 := rfl
        rw [h1, h2, hs, coordGerm_val (Fin.castAdd n j), ← Filter.Germ.coe_sub]; rfl
      rw [heq]; exact hg_in_SG Q hQ j
  obtain ⟨w, _, Z, _, hZspec, hZdisj⟩ :=
    generic_fiber_card_ge n SG hSG_prime hSG_disj hSG_fin hr (fun _ _ => genAll) hgenAll
      hr le_rfl (1 : BallHolomorphic q r) (by rw [map_one]; exact one_ne_zero)
  -- Disjoint union `Ztot := SG.attach.biUnion (fun Q => Z Q.1 Q.2)` lies in `{z ∈ W | F z = 0 ∧ G z = w}` and has card `≥ Sdg`!
  let Ztot : Finset (Fin n → ℂ) := SG.attach.biUnion fun Q => Z Q.1 Q.2
  have hZtot_sub : (Ztot : Set (Fin n → ℂ)) ⊆ {z ∈ W.1 | F.1 z = 0 ∧ G.1 z = w} := by
    intro z hz
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hz) with ⟨Q, _, hzQ⟩
    obtain ⟨hzr, hvan⟩ := (hZspec Q.1 Q.2).2 z hzQ
    refine ⟨hrWs (by simpa using ball_subset_ball (min_le_right r₀ rW) (hrs hzr).1),
      funext fun i => ?_, funext fun j => ?_⟩
    · rw [(hrs hzr).2.1 i]
      have := hvan (eqF i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      simpa [eqF] using this
    · rw [(hrs hzr).2.2 j]
      have := hvan (eqG j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      change (Fin.addCases w z : Fin (q + n) → ℂ) (Fin.castAdd n j) -
        fh (Fin.natAdd p j) (fun k => (Fin.addCases w z : Fin (q + n) → ℂ) (Fin.natAdd q k)) = 0 at this
      simp only [Fin.addCases_left, Fin.addCases_right] at this
      exact (sub_eq_zero.mp this).symm
  have hZtot_card : Sdg ≤ Ztot.card := by
    dsimp only [Ztot]
    rw [Finset.card_biUnion (fun Q₁ _ Q₂ _ hne =>
      hZdisj Q₁.1 Q₁.2 Q₂.1 Q₂.2 fun h => hne (Subtype.ext h))]
    calc Sdg = ∑ P ∈ hmin_fin.toFinset.attach,
            primeDeg (liftG P.1) (hSG_prime _ (Finset.mem_image_of_mem liftG P.2))
              (hSG_disj _ (Finset.mem_image_of_mem liftG P.2)) :=
          Finset.sum_congr rfl fun P _ => (hdeg_eq P.1 P.2).symm
      _ = ∑ Q ∈ SG.attach, primeDeg Q.1 (hSG_prime Q.1 Q.2) (hSG_disj Q.1 Q.2) := by
          refine Finset.sum_bij
            (fun P _ => ⟨liftG P.1, Finset.mem_image_of_mem liftG P.2⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun P₁ _ P₂ _ h => Subtype.ext (hlift_inj (congrArg Subtype.val h)))
            (fun Q _ => by
              rcases Finset.mem_image.mp Q.2 with ⟨P, hP, hPQ⟩
              exact ⟨⟨P, hP⟩, Finset.mem_attach _ _, Subtype.ext hPQ⟩)
            (fun _ _ => rfl)
      _ ≤ ∑ Q ∈ SG.attach, (Z Q.1 Q.2).card :=
          Finset.sum_le_sum fun Q _ => (hZspec Q.1 Q.2).1
  refine le_iSup_of_le w ?_
  calc (Sdg : ℕ∞) ≤ (Ztot.card : ℕ∞) := ENat.natCast_le_natCast.mpr hZtot_card
    _ = Set.encard (Ztot : Set (Fin n → ℂ)) := (Set.encard_coe_eq_coe_finsetCard Ztot).symm
    _ ≤ Set.encard {z ∈ W.1 | F.1 z = 0 ∧ G.1 z = w} := Set.encard_le_encard hZtot_sub

end MO304954Part3

theorem OMA.solution : type_of% @OMA.S_mo_304954.main :=
  MO304954Part3.bezout_holomorphic_germs
