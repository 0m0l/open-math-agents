import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Group

/-!
Proof of Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H3.R1.H4.R1.H1:
No odd-order nonabelian simple group with at least three distinct prime divisors
has order in [1000, 10000).
-/

namespace OMA.OddSimple1000To10000

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma toPermHom_quotient_injective {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker_bot

lemma card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Nat.card S ∣ H.index.factorial := by
  classical
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hinj : Function.Injective φ := toPermHom_quotient_injective H hH
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_eq : Nat.card S = Nat.card φ.range := Nat.card_congr (Equiv.ofInjective φ hinj)
  have hdvd : Nat.card φ.range ∣ Nat.card (Equiv.Perm (S ⧸ H)) := φ.range.card_subgroup_dvd_card
  rw [hcard_eq]
  refine hdvd.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma two_le_card_sylow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hfact_pos : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos hfact_pos
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact not_card_prime_pow hnc p _ hp hS_card

/-- If a prime-order Sylow `p`-subgroup `P` satisfies `N_S(P) ≤ C_S(P)`, `S` cannot be simple. -/
lemma not_simple_of_normalizer_le_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S) (hP_card : Nat.card P = p)
    (hNP_le_CP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) : False := by
  classical
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP_le_CP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP_le_CP
  have hK_idx : K.index = p := hcomp.symm.index_eq_card.trans hP_card
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; have := hp.one_lt; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hS_card : Nat.card S = p ^ 1 := by
    have hm := K.index_mul_card
    rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
    rw [pow_one]
    exact hm.symm
  exact not_card_prime_pow hnc p 1 hp hS_card

/-- Generic Sylow + factorial + Burnside-transfer elimination when `q ‖ Nat.card S`. -/
lemma not_simple_of_sylow_burnside_prime {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {n q r_max : ℕ}
    (hn : Nat.card S = n) (hq : q.Prime) (hq_dvd : q ∣ n)
    (hm_ndvd : ¬ q ∣ (n / q)) (hr_prime : r_max.Prime) (hr_dvd : r_max ∣ n)
    (hkill : ∀ d : ℕ, 2 ≤ d → d ∣ (n / q) → d % q = 1 →
      d < r_max ∨ Nat.Coprime (q - 1) ((n / q) / d)) : False := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let _ : Finite (Sylow q S) := finite_sylow S q
  set m_q := n / q with hm_q_def
  have hm_eq : n = q * m_q := (Nat.mul_div_cancel' hq_dvd).symm
  have hm0 : m_q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm_eq; have := Nat.card_pos (α := S); omega
  have hcard1 : Nat.card S = q ^ 1 * m_q := by rw [pow_one, ← hm_eq, hn]
  have hge2 : 2 ≤ Nat.card (Sylow q S) := two_le_card_sylow hnc hq (hn ▸ hq_dvd)
  let P : Sylow q S := Classical.arbitrary _
  have hP_card : Nat.card P = q := by
    simpa [pow_one] using sylow_card_of_eq_pow_mul q 1 m_q hq hm0 hm_ndvd hcard1 P
  set d := Nat.card (Sylow q S)
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = d := (Sylow.card_eq_index_normalizer P).symm
  have hP_idx : P.toSubgroup.index = m_q := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hn, hm_eq, mul_comm q m_q] at hmul
    exact Nat.eq_of_mul_eq_mul_right hq.pos hmul
  have hd_dvd : d ∣ m_q := hP_idx ▸ Sylow.card_dvd_index P
  have hd_mod : d % q = 1 :=
    Eq.trans (card_sylow_modEq_one q S) (Nat.mod_eq_of_lt hq.one_lt)
  rcases hkill d hge2 hd_dvd hd_mod with hlt_r | hcop
  · have hN_ne_top : N ≠ ⊤ := by
      intro htop; rw [htop, Subgroup.index_top] at hN_idx; omega
    have hfact := card_dvd_index_factorial N hN_ne_top
    rw [hn, hN_idx] at hfact
    have hr_dvd_fact : r_max ∣ d.factorial := hr_dvd.trans hfact
    have hr_le : r_max ≤ d := hr_prime.dvd_factorial.mp hr_dvd_fact
    omega
  · have hcyc : IsCyclic P := isCyclic_of_prime_card hP_card
    have hAut : Nat.card (MulAut P) = q - 1 := by
      rw [hcyc.card_mulAut, hP_card, Nat.totient_prime hq]
    let C := Subgroup.centralizer (P : Set S)
    have key := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hAut] at key
    set r := C.relIndex N
    have hN_card : Nat.card N = q * (m_q / d) := by
      have hm := N.index_mul_card
      rw [hN_idx, hn, hm_eq] at hm
      obtain ⟨t, ht⟩ := hd_dvd
      have hqt : d * (q * t) = d * Nat.card N := by
        calc d * (q * t) = q * (d * t) := by ring
          _ = q * m_q := by rw [← ht]
          _ = d * Nat.card N := hm.symm
      have hN_eq : Nat.card N = q * t := (Nat.eq_of_mul_eq_mul_left (by omega) hqt).symm
      have ht_eq : m_q / d = t := by
        rw [ht, mul_comm d t, Nat.mul_div_cancel t (by omega)]
      rw [hN_eq, ht_eq]
    have hr_dvd_N : r ∣ m_q / d := by
      have hP_le_C : P.toSubgroup ≤ C :=
        letI : IsMulCommutative P.toSubgroup := inferInstance
        P.le_centralizer
      have hC_le_N : C ≤ N := Subgroup.centralizer_le_normalizer (P : Set S)
      have hrel := Subgroup.relIndex_mul_relIndex P.toSubgroup C N hP_le_C hC_le_N
      have hPN : P.toSubgroup.relIndex N * Nat.card P.toSubgroup = Nat.card N := by
        have hP_le_N : P.toSubgroup ≤ N := hP_le_C.trans hC_le_N
        let Hsub := P.toSubgroup.subgroupOf N
        have hcard_Hsub : Nat.card Hsub = Nat.card P.toSubgroup := by
          refine Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hP_le_N x.2⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        change Hsub.index * Nat.card P.toSubgroup = Nat.card N
        rw [← hcard_Hsub]
        exact Hsub.index_mul_card
      have hPN_eq : P.toSubgroup.relIndex N = m_q / d := by
        change P.toSubgroup.relIndex N * Nat.card P = Nat.card N at hPN
        rw [hP_card, hN_card, mul_comm q (m_q / d)] at hPN
        exact Nat.eq_of_mul_eq_mul_right hq.pos hPN
      rw [hPN_eq] at hrel
      exact ⟨P.toSubgroup.relIndex C, by rw [← hrel, mul_comm]⟩
    have hr_dvd1 : r ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd key hr_dvd_N
    exact not_simple_of_normalizer_le_centralizer hnc hq P hP_card
      (Subgroup.relIndex_eq_one.mp (Nat.dvd_one.mp hr_dvd1))

/-- Rule out order 4725 = 3^3 * 5^2 * 7 via trivial Sylow-5 intersection + conjugation action. -/
lemma not_simple_card_4725 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 4725) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hP5_card : ∀ P : Sylow 5 S, Nat.card P = 25 := fun P =>
    sylow_card_of_eq_pow_mul 5 2 189 (by decide) (by decide) (by decide) hcard P
  have hn5 : Nat.card (Sylow 5 S) = 21 := by
    let P0 : Sylow 5 S := Classical.arbitrary _
    have hidx : P0.toSubgroup.index = 189 := by
      have hm := P0.toSubgroup.index_mul_card
      change P0.toSubgroup.index * Nat.card P0 = Nat.card S at hm
      rw [hP5_card P0, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 5 S) ∣ 189 := hidx ▸ Sylow.card_dvd_index P0
    have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
    have hle : Nat.card (Sylow 5 S) ≤ 189 := Nat.le_of_dvd (by decide) hdvd
    set c5 := Nat.card (Sylow 5 S)
    interval_cases c5 <;> omega
  have hdisj : ∀ (P Q : Sylow 5 S), P ≠ Q → ∀ x : S, x ∈ P.toSubgroup → x ∈ Q.toSubgroup → x = 1 := by
    intro P Q hPQ x hxP hxQ
    by_contra hx1
    let H := Subgroup.zpowers x
    have hH_gt1 : 1 < Nat.card H := by
      rw [Nat.card_zpowers]
      exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨(orderOf_pos_iff.mpr (isOfFinOrder_of_finite x)).ne', mt orderOf_eq_one_iff.mp hx1⟩
    have hH_le_P : H ≤ P.toSubgroup := Subgroup.zpowers_le.mpr hxP
    have hH_le_Q : H ≤ Q.toSubgroup := Subgroup.zpowers_le.mpr hxQ
    have hH_card_le : Nat.card H ≤ 25 :=
      (Subgroup.card_le_of_le hH_le_P).trans (hP5_card P).le
    let N := Subgroup.normalizer (H : Set S)
    have hN_ne_top : N ≠ ⊤ := by
      intro htop
      have hH_norm : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hH_norm with hbot | htopH
      · rw [hbot, Subgroup.card_bot] at hH_gt1; omega
      · rw [htopH, Subgroup.card_top, hcard] at hH_card_le; omega
    have hP_comm : IsMulCommutative P.toSubgroup :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP5_card P)
    have hQ_comm : IsMulCommutative Q.toSubgroup :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP5_card Q)
    have hP_le_N : P.toSubgroup ≤ N :=
      P.le_centralizer.trans
        ((Subgroup.centralizer_le hH_le_P).trans (Subgroup.centralizer_le_normalizer (H : Set S)))
    have hQ_le_N : Q.toSubgroup ≤ N :=
      Q.le_centralizer.trans
        ((Subgroup.centralizer_le hH_le_Q).trans (Subgroup.centralizer_le_normalizer (H : Set S)))
    have h25_dvd_N : 25 ∣ Nat.card N := by
      rw [← show Nat.card P.toSubgroup = 25 from hP5_card P]
      exact Subgroup.card_dvd_of_le hP_le_N
    have hN_dvd_S : Nat.card N ∣ 4725 := hcard ▸ N.card_subgroup_dvd_card
    obtain ⟨t, ht_eq⟩ := h25_dvd_N
    have ht_dvd189 : t ∣ 189 := by
      obtain ⟨u, hu⟩ := hN_dvd_S
      rw [ht_eq] at hu
      refine ⟨u, ?_⟩
      have h1 : 25 * (t * u) = 25 * 189 := by
        calc 25 * (t * u) = 25 * t * u := by ring
          _ = 4725 := hu.symm
          _ = 25 * 189 := by decide
      exact (Nat.eq_of_mul_eq_mul_left (by decide) h1).symm
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ht_eq
      have := Nat.card_pos (α := N); omega
    have hn5t : ¬ 5 ∣ t := fun hd => by
      have : 5 ∣ 189 := hd.trans ht_dvd189
      revert this; decide
    let _ : Finite (Sylow 5 N) := finite_sylow N 5
    let Psub : Subgroup N := P.toSubgroup.subgroupOf N
    let Qsub : Subgroup N := Q.toSubgroup.subgroupOf N
    have hPsub_card : Nat.card Psub = 25 := by
      have heq : Psub ≃ P.toSubgroup :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hP_le_N z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Nat.card_congr heq).trans (hP5_card P)
    have hQsub_card : Nat.card Qsub = 25 := by
      have heq : Qsub ≃ Q.toSubgroup :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hQ_le_N z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Nat.card_congr heq).trans (hP5_card Q)
    obtain ⟨PN, hPN⟩ := (IsPGroup.of_card (p := 5) (n := 2) hPsub_card).exists_le_sylow
    obtain ⟨QN, hQN⟩ := (IsPGroup.of_card (p := 5) (n := 2) hQsub_card).exists_le_sylow
    have hPN_card : Nat.card PN = 25 :=
      sylow_card_of_eq_pow_mul 5 2 t (by decide) ht0 hn5t ht_eq PN
    have hQN_card : Nat.card QN = 25 :=
      sylow_card_of_eq_pow_mul 5 2 t (by decide) ht0 hn5t ht_eq QN
    have hPN_ne_QN : PN ≠ QN := by
      intro heq
      subst heq
      have eq_of_le_25 : ∀ (A : Subgroup N), A ≤ PN.toSubgroup → Nat.card A = 25 →
          A = PN.toSubgroup := by
        intro A hle hA
        let _ : Fintype A := Fintype.ofFinite _
        let _ : Fintype PN.toSubgroup := Fintype.ofFinite _
        let inc (z : A) : PN.toSubgroup := ⟨z.1, hle z.2⟩
        have hinj : Function.Injective inc := fun a b hab =>
          Subtype.ext (congrArg (Subtype.val : PN.toSubgroup → N) hab)
        have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
          ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hA, hPN_card]⟩
        apply le_antisymm hle
        intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
        have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2
      have hPQsub : Psub = Qsub :=
        (eq_of_le_25 Psub hPN hPsub_card).trans (eq_of_le_25 Qsub hQN hQsub_card).symm
      apply hPQ
      apply Sylow.ext
      ext y
      constructor
      · intro hy
        have : (⟨y, hP_le_N hy⟩ : N) ∈ Psub := hy
        rw [hPQsub] at this
        exact this
      · intro hy
        have : (⟨y, hQ_le_N hy⟩ : N) ∈ Qsub := hy
        rw [← hPQsub] at this
        exact this
    have hN5_ge2 : 2 ≤ Nat.card (Sylow 5 N) := by
      have : Nontrivial (Sylow 5 N) := ⟨⟨PN, QN, hPN_ne_QN⟩⟩
      exact Finite.one_lt_card
    have hPN_idx : PN.toSubgroup.index = t := by
      have hm := PN.toSubgroup.index_mul_card
      change PN.toSubgroup.index * Nat.card PN = Nat.card N at hm
      rw [hPN_card, ht_eq] at hm; omega
    have hN5_dvd : Nat.card (Sylow 5 N) ∣ t := hPN_idx ▸ Sylow.card_dvd_index PN
    have hN5_mod : Nat.card (Sylow 5 N) % 5 = 1 := card_sylow_modEq_one 5 N
    have hN5_dvd189 : Nat.card (Sylow 5 N) ∣ 189 := hN5_dvd.trans ht_dvd189
    have hN5_eq21 : Nat.card (Sylow 5 N) = 21 := by
      have hle : Nat.card (Sylow 5 N) ≤ 189 := Nat.le_of_dvd (by decide) hN5_dvd189
      set cN5 := Nat.card (Sylow 5 N)
      interval_cases cN5 <;> omega
    have h21_dvd_t : 21 ∣ t := hN5_eq21 ▸ hN5_dvd
    have h525_dvd_N : 525 ∣ Nat.card N := by
      rw [ht_eq]; obtain ⟨k, hk⟩ := h21_dvd_t; exact ⟨k, by rw [hk]; ring⟩
    have hidx_dvd9 : N.index ∣ 9 := by
      have hm := N.index_mul_card
      rw [hcard] at hm
      obtain ⟨k, hk⟩ := h525_dvd_N
      rw [hk] at hm
      exact ⟨k, by
        have h1 : 525 * (N.index * k) = 525 * 9 := by
          calc 525 * (N.index * k) = N.index * (525 * k) := by ring
            _ = 4725 := hm
        exact (Nat.eq_of_mul_eq_mul_left (by decide) h1).symm⟩
    have hidx_le9 : N.index ≤ 9 := Nat.le_of_dvd (by decide) hidx_dvd9
    have hfact := card_dvd_index_factorial N hN_ne_top
    rw [hcard] at hfact
    have h4725_dvd : 4725 ∣ Nat.factorial 9 := hfact.trans (Nat.factorial_dvd_factorial hidx_le9)
    revert h4725_dvd; decide
  let P : Sylow 5 S := Classical.arbitrary _
  let T := {Q : Sylow 5 S // Q ≠ P}
  let _ : Fintype (Sylow 5 S) := Fintype.ofFinite _
  let _ : Fintype T := Fintype.ofFinite _
  let _ : Fintype P.toSubgroup := Fintype.ofFinite _
  have hT_card : Fintype.card T = 20 := by
    let e : Option T ≃ Sylow 5 S :=
      { toFun := fun o => match o with | none => P | some Q => Q.1
        invFun := fun Q => if h : Q = P then none else some ⟨Q, h⟩
        left_inv := fun o => by cases o with | none => simp | some Q => simp [Q.2]
        right_inv := fun Q => by
          by_cases h : Q = P
          · dsimp; rw [dif_pos h]; exact h.symm
          · dsimp; rw [dif_neg h] }
    have hc := Fintype.card_congr e
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card (α := Sylow 5 S), hn5] at hc
    omega
  have hT_ne : Nonempty T := by
    rw [← Fintype.card_pos_iff, hT_card]; decide
  obtain ⟨⟨Q0, hQ0_ne⟩⟩ := hT_ne
  let f (g : P.toSubgroup) : T :=
    ⟨g.1 • Q0, fun h => by
      apply hQ0_ne
      have h1 : g.1⁻¹ • P = Q0 := inv_smul_eq_iff.mpr h.symm
      have hgP : g.1⁻¹ ∈ Subgroup.normalizer (P : Set S) :=
        Subgroup.le_normalizer (P.toSubgroup.inv_mem g.2)
      rw [Sylow.smul_eq_iff_mem_normalizer.mpr hgP] at h1
      exact h1.symm⟩
  have hf_inj : Function.Injective f := by
    intro g1 g2 heq
    have hsmul : g1.1 • Q0 = g2.1 • Q0 := congrArg Subtype.val heq
    have hmem : (g2⁻¹ * g1).1 • Q0 = Q0 := by
      change (g2.1⁻¹ * g1.1) • Q0 = Q0
      rw [mul_smul, hsmul, inv_smul_smul]
    have hnorm : (g2⁻¹ * g1).1 ∈ Subgroup.normalizer (Q0 : Set S) :=
      Sylow.smul_eq_iff_mem_normalizer.mp hmem
    have hinf : (g2⁻¹ * g1).1 ∈ P.toSubgroup ⊓ Subgroup.normalizer (Q0 : Set S) :=
      ⟨(g2⁻¹ * g1).2, hnorm⟩
    rw [P.isPGroup'.inf_normalizer_sylow Q0] at hinf
    have h1 : (g2⁻¹ * g1).1 = 1 := hdisj P Q0 hQ0_ne.symm _ hinf.1 hinf.2
    have h2 : g2⁻¹ * g1 = 1 := Subtype.ext h1
    exact (inv_mul_eq_one.mp h2).symm
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = 25 from hP5_card P, hT_card] at hle
  omega

/-- Rule out order 7371 = 3^4 * 7 * 13 via `n_7 = 351` (`|N_7| = 21`) and `n_13 = 27` (`7 | |C_13|`). -/
lemma not_simple_card_7371 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 7371) : False := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let _ : Finite (Sylow 7 S) := finite_sylow S 7
  let _ : Finite (Sylow 13 S) := finite_sylow S 13
  have hP7_card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P =>
    sylow_card_of_eq_pow_mul 7 1 1053 (by decide) (by decide) (by decide) hcard P
  have hP13_card : ∀ P : Sylow 13 S, Nat.card P = 13 := fun P =>
    sylow_card_of_eq_pow_mul 13 1 567 (by decide) (by decide) (by decide) hcard P
  have hn7 : Nat.card (Sylow 7 S) = 351 := by
    have hge2 : 2 ≤ Nat.card (Sylow 7 S) := two_le_card_sylow hnc (by decide) (by omega)
    let P0 : Sylow 7 S := Classical.arbitrary _
    have hidx : P0.toSubgroup.index = 1053 := by
      have hm := P0.toSubgroup.index_mul_card
      change P0.toSubgroup.index * Nat.card P0 = Nat.card S at hm
      rw [hP7_card P0, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 7 S) ∣ 1053 := hidx ▸ Sylow.card_dvd_index P0
    have hmod : Nat.card (Sylow 7 S) % 7 = 1 := card_sylow_modEq_one 7 S
    have hle : Nat.card (Sylow 7 S) ≤ 1053 := Nat.le_of_dvd (by decide) hdvd
    set c7 := Nat.card (Sylow 7 S)
    interval_cases c7 <;> omega
  have hn13 : Nat.card (Sylow 13 S) = 27 := by
    have hge2 : 2 ≤ Nat.card (Sylow 13 S) := two_le_card_sylow hnc (by decide) (by omega)
    let P0 : Sylow 13 S := Classical.arbitrary _
    have hidx : P0.toSubgroup.index = 567 := by
      have hm := P0.toSubgroup.index_mul_card
      change P0.toSubgroup.index * Nat.card P0 = Nat.card S at hm
      rw [hP13_card P0, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 13 S) ∣ 567 := hidx ▸ Sylow.card_dvd_index P0
    have hmod : Nat.card (Sylow 13 S) % 13 = 1 := card_sylow_modEq_one 13 S
    have hle : Nat.card (Sylow 13 S) ≤ 567 := Nat.le_of_dvd (by decide) hdvd
    set c13 := Nat.card (Sylow 13 S)
    interval_cases c13 <;> omega
  let P13 : Sylow 13 S := Classical.arbitrary _
  let N13 := Subgroup.normalizer (P13 : Set S)
  have hN13_idx : N13.index = 27 := (Sylow.card_eq_index_normalizer P13).symm.trans hn13
  have hN13_card : Nat.card N13 = 273 := by
    have hm := N13.index_mul_card; rw [hN13_idx, hcard] at hm; omega
  have hcyc13 : IsCyclic P13 := isCyclic_of_prime_card (hP13_card P13)
  have hAut13 : Nat.card (MulAut P13) = 12 := by
    rw [hcyc13.card_mulAut, hP13_card P13]; decide
  let C13 := Subgroup.centralizer (P13 : Set S)
  have key := Subgroup.card_dvd_of_injective _
    (QuotientGroup.kerLift_injective P13.normalizerMonoidHom)
  rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hAut13] at key
  have hC13_mul : C13.relIndex N13 * Nat.card C13 = 273 := by
    have hm := (C13.subgroupOf N13).index_mul_card
    have heq : Nat.card (C13.subgroupOf N13) = Nat.card C13 :=
      Nat.card_congr
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, Subgroup.centralizer_le_normalizer (P13 : Set S) z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    change C13.relIndex N13 * Nat.card (C13.subgroupOf N13) = Nat.card N13 at hm
    rw [heq, hN13_card] at hm; exact hm
  have h7_dvd_C13 : 7 ∣ Nat.card C13 := by
    have h7_dvd_273 : 7 ∣ 273 := by decide
    rw [← hC13_mul] at h7_dvd_273
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
      fun hd => by have : 7 ∣ 12 := hd.trans key; revert this; decide).dvd_of_dvd_mul_left h7_dvd_273
  let _ : Fintype C13 := Fintype.ofFinite C13
  rw [Nat.card_eq_fintype_card] at h7_dvd_C13
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 7 h7_dvd_C13
  have hx1_ord : orderOf x.1 = 7 := by rwa [Subgroup.orderOf_coe]
  have hz_card : Nat.card (Subgroup.zpowers x.1) = 7 := by rw [Nat.card_zpowers, hx1_ord]
  obtain ⟨P7, hle_P7⟩ := (IsPGroup.of_card (p := 7) (n := 1) (by rw [pow_one]; exact hz_card)).exists_le_sylow
  have hP7_eq : Subgroup.zpowers x.1 = P7.toSubgroup := by
    let _ : Fintype (Subgroup.zpowers x.1) := Fintype.ofFinite _
    let _ : Fintype P7.toSubgroup := Fintype.ofFinite _
    let inc (z : Subgroup.zpowers x.1) : P7.toSubgroup := ⟨z.1, hle_P7 z.2⟩
    have hinj : Function.Injective inc := fun a b hab =>
      Subtype.ext (congrArg (Subtype.val : P7.toSubgroup → S) hab)
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card,
        show Nat.card P7.toSubgroup = 7 from hP7_card P7]⟩
    apply le_antisymm hle_P7
    intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
    have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2
  have hP13_le_N7 : P13.toSubgroup ≤ Subgroup.normalizer (P7 : Set S) := by
    intro y hy z
    have hcomm_yx : y * x.1 = x.1 * y := x.2 y hy
    have hcomm_z : ∀ w ∈ P7.toSubgroup, y * w = w * y := by
      intro w hw
      rw [← hP7_eq] at hw
      obtain ⟨k, rfl⟩ := hw
      exact (Commute.zpow_right hcomm_yx k).eq
    constructor
    · intro hz
      change y * z * y⁻¹ ∈ P7.toSubgroup
      rw [hcomm_z z hz, mul_inv_cancel_right]; exact hz
    · intro hyz
      change y * z * y⁻¹ ∈ P7.toSubgroup at hyz
      have hcomm_hyz := hcomm_z (y * z * y⁻¹) hyz
      have heq : z = y * z * y⁻¹ := by
        calc z = y⁻¹ * (y * z * y⁻¹) * y := by group
          _ = y⁻¹ * (y * (y * z * y⁻¹)) := by rw [mul_assoc, ← hcomm_hyz]
          _ = y * z * y⁻¹ := inv_mul_cancel_left _ _
      rwa [heq]
  have h13_dvd_N7 : 13 ∣ Nat.card (Subgroup.normalizer (P7 : Set S)) := by
    rw [← show Nat.card P13.toSubgroup = 13 from hP13_card P13]
    exact Subgroup.card_dvd_of_le hP13_le_N7
  have hN7_card : Nat.card (Subgroup.normalizer (P7 : Set S)) = 21 := by
    have hidx : (Subgroup.normalizer (P7 : Set S)).index = 351 :=
      (Sylow.card_eq_index_normalizer P7).symm.trans hn7
    have hm := (Subgroup.normalizer (P7 : Set S)).index_mul_card
    rw [hidx, hcard] at hm; omega
  rw [hN7_card] at h13_dvd_N7
  revert h13_dvd_N7; decide

/-- In `Equiv.Perm α` with `Nat.card α = p` prime, any `τ` commuting with an element `σ`
of order `p` is a power of `σ`, hence `orderOf τ ∣ p`. -/
lemma orderOf_dvd_of_commute_perm_prime {α : Type*} [Finite α] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card α = p) {σ τ : Equiv.Perm α} (hσ : orderOf σ = p)
    (hcomm : τ * σ = σ * τ) : orderOf τ ∣ p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype α := Fintype.ofFinite α
  have hσ_ne1 : σ ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hσ; have := hp.one_lt; omega
  obtain ⟨a₀, ha⟩ : ∃ a : α, σ a ≠ a := by
    by_contra! hall; exact hσ_ne1 (Equiv.ext hall)
  let f (k : ZMod p) : α := (σ ^ k.val) a₀
  have hf_inj : Function.Injective f := by
    have aux : ∀ a b : ZMod p, (σ ^ a.val) a₀ = (σ ^ b.val) a₀ → a.val < b.val → False := by
      intro i j hij hlt
      set d := j.val - i.val
      have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
      have hd_lt : d < p := lt_of_le_of_lt (Nat.sub_le _ _) j.val_lt
      have hσd_a : (σ ^ d) a₀ = a₀ := by
        have hpow : σ ^ i.val * σ ^ d = σ ^ j.val := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        have h1 : (σ ^ i.val) ((σ ^ d) a₀) = (σ ^ j.val) a₀ := by
          calc (σ ^ i.val) ((σ ^ d) a₀) = (σ ^ i.val * σ ^ d) a₀ := rfl
            _ = (σ ^ j.val) a₀ := by rw [hpow]
        rw [← hij] at h1
        exact (σ ^ i.val).injective h1
      let dZ : ZMod p := (d : ZMod p)
      have hdZ_ne0 : dZ ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff d p).mp h0
        have := Nat.le_of_dvd hd_pos hdvd; omega
      have hinv : ∃ u : ℕ, (d * u) % p = 1 := by
        let uZ : ZMod p := dZ⁻¹
        have hu : dZ * uZ = 1 := mul_inv_cancel₀ hdZ_ne0
        refine ⟨uZ.val, ?_⟩
        have h1 := congrArg ZMod.val hu
        have hdval : dZ.val = d := by
          change ((d : ZMod p).val) = d
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
        rw [ZMod.val_mul, hdval, ZMod.val_one p] at h1
        exact h1
      obtain ⟨u, hu⟩ := hinv
      have hσu : σ ^ (d * u) = σ := by
        conv_lhs => rw [← Nat.mod_add_div (d * u) p]
        rw [pow_add, hu, pow_one, pow_mul, ← hσ, pow_orderOf_eq_one, one_pow, mul_one]
      have hfix : σ a₀ = a₀ := by
        calc σ a₀ = (σ ^ (d * u)) a₀ := by rw [hσu]
          _ = ((σ ^ d) ^ u) a₀ := by rw [pow_mul]
          _ = a₀ := by
            clear hσu hu hij
            induction u with
            | zero => rfl
            | succ k ih =>
              change ((σ ^ d) ^ k * σ ^ d) a₀ = a₀
              change ((σ ^ d) ^ k) ((σ ^ d) a₀) = a₀
              rw [hσd_a]; exact ih
      exact ha hfix
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (ZMod.val_injective p h)) with hlt | hgt
    · exact aux i j hij hlt
    · exact aux j i hij.symm hgt
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
  obtain ⟨k, hk⟩ := hf_bij.2 (τ a₀)
  have hτ_eq : τ = σ ^ k.val := by
    ext b
    obtain ⟨m, rfl⟩ := hf_bij.2 b
    have hcomm_m : τ * σ ^ m.val = σ ^ m.val * τ := (Commute.pow_right hcomm m.val).eq
    change τ ((σ ^ m.val) a₀) = (σ ^ k.val) ((σ ^ m.val) a₀)
    calc τ ((σ ^ m.val) a₀) = (τ * σ ^ m.val) a₀ := rfl
      _ = (σ ^ m.val * τ) a₀ := by rw [hcomm_m]
      _ = (σ ^ m.val) (τ a₀) := rfl
      _ = (σ ^ m.val) ((σ ^ k.val) a₀) := by rw [← hk]
      _ = (σ ^ m.val * σ ^ k.val) a₀ := rfl
      _ = (σ ^ k.val * σ ^ m.val) a₀ := by rw [← pow_add, add_comm, pow_add]
      _ = (σ ^ k.val) ((σ ^ m.val) a₀) := rfl
  rw [hτ_eq]
  have hd := orderOf_pow_dvd (x := σ) k.val
  rwa [hσ] at hd

/-- Rule out order 7425 = 3^3 * 5^2 * 11 via `S ↪ Perm (S ⧸ N_5)` of degree 11 and `3 | |C_11|`. -/
lemma not_simple_card_7425 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 7425) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  let _ : Finite (Sylow 11 S) := finite_sylow S 11
  have hP5_card : ∀ P : Sylow 5 S, Nat.card P = 25 := fun P =>
    sylow_card_of_eq_pow_mul 5 2 297 (by decide) (by decide) (by decide) hcard P
  have hP11_card : ∀ P : Sylow 11 S, Nat.card P = 11 := fun P =>
    sylow_card_of_eq_pow_mul 11 1 675 (by decide) (by decide) (by decide) hcard P
  have hn5 : Nat.card (Sylow 5 S) = 11 := by
    have hge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
    let P0 : Sylow 5 S := Classical.arbitrary _
    have hidx : P0.toSubgroup.index = 297 := by
      have hm := P0.toSubgroup.index_mul_card
      change P0.toSubgroup.index * Nat.card P0 = Nat.card S at hm
      rw [hP5_card P0, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 5 S) ∣ 297 := hidx ▸ Sylow.card_dvd_index P0
    have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
    have hle : Nat.card (Sylow 5 S) ≤ 297 := Nat.le_of_dvd (by decide) hdvd
    set c5 := Nat.card (Sylow 5 S)
    interval_cases c5 <;> omega
  have hn11 : Nat.card (Sylow 11 S) = 45 := by
    have hge2 : 2 ≤ Nat.card (Sylow 11 S) := two_le_card_sylow hnc (by decide) (by omega)
    let P0 : Sylow 11 S := Classical.arbitrary _
    have hidx : P0.toSubgroup.index = 675 := by
      have hm := P0.toSubgroup.index_mul_card
      change P0.toSubgroup.index * Nat.card P0 = Nat.card S at hm
      rw [hP11_card P0, hcard] at hm; omega
    have hdvd : Nat.card (Sylow 11 S) ∣ 675 := hidx ▸ Sylow.card_dvd_index P0
    have hmod : Nat.card (Sylow 11 S) % 11 = 1 := card_sylow_modEq_one 11 S
    have hle : Nat.card (Sylow 11 S) ≤ 675 := Nat.le_of_dvd (by decide) hdvd
    set c11 := Nat.card (Sylow 11 S)
    interval_cases c11 <;> omega
  let P5 : Sylow 5 S := Classical.arbitrary _
  let N5 := Subgroup.normalizer (P5 : Set S)
  have hN5_idx : N5.index = 11 := (Sylow.card_eq_index_normalizer P5).symm.trans hn5
  have hN5_ne_top : N5 ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hN5_idx; omega
  let φ : S →* Equiv.Perm (S ⧸ N5) := MulAction.toPermHom S (S ⧸ N5)
  have hφ_inj : Function.Injective φ := toPermHom_quotient_injective N5 hN5_ne_top
  have hquot_card : Nat.card (S ⧸ N5) = 11 := by
    rw [← Subgroup.index_eq_card]; exact hN5_idx
  let P11 : Sylow 11 S := Classical.arbitrary _
  let N11 := Subgroup.normalizer (P11 : Set S)
  have hN11_idx : N11.index = 45 := (Sylow.card_eq_index_normalizer P11).symm.trans hn11
  have hN11_card : Nat.card N11 = 165 := by
    have hm := N11.index_mul_card; rw [hN11_idx, hcard] at hm; omega
  have hcyc11 : IsCyclic P11 := isCyclic_of_prime_card (hP11_card P11)
  have hAut11 : Nat.card (MulAut P11) = 10 := by
    rw [hcyc11.card_mulAut, hP11_card P11]; decide
  let C11 := Subgroup.centralizer (P11 : Set S)
  have key := Subgroup.card_dvd_of_injective _
    (QuotientGroup.kerLift_injective P11.normalizerMonoidHom)
  rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hAut11] at key
  have hC11_mul : C11.relIndex N11 * Nat.card C11 = 165 := by
    have hm := (C11.subgroupOf N11).index_mul_card
    have heq : Nat.card (C11.subgroupOf N11) = Nat.card C11 :=
      Nat.card_congr
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, Subgroup.centralizer_le_normalizer (P11 : Set S) z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    change C11.relIndex N11 * Nat.card (C11.subgroupOf N11) = Nat.card N11 at hm
    rw [heq, hN11_card] at hm; exact hm
  have h3_dvd_C11 : 3 ∣ Nat.card C11 := by
    have h3_dvd_165 : 3 ∣ 165 := by decide
    rw [← hC11_mul] at h3_dvd_165
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
      fun hd => by have : 3 ∣ 10 := hd.trans key; revert this; decide).dvd_of_dvd_mul_left h3_dvd_165
  let _ : Fintype C11 := Fintype.ofFinite C11
  rw [Nat.card_eq_fintype_card] at h3_dvd_C11
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd_C11
  have h11_dvd_P11 : 11 ∣ Nat.card P11.toSubgroup := by rw [show Nat.card P11.toSubgroup = 11 from hP11_card P11]
  let _ : Fintype P11.toSubgroup := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at h11_dvd_P11
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card 11 h11_dvd_P11
  have hx1_ord : orderOf x.1 = 3 := by rwa [Subgroup.orderOf_coe]
  have hy1_ord : orderOf y.1 = 11 := by rwa [Subgroup.orderOf_coe]
  have hcomm_xy : x.1 * y.1 = y.1 * x.1 := (x.2 y.1 y.2).symm
  have hcomm_perm : φ x.1 * φ y.1 = φ y.1 * φ x.1 := by
    rw [← map_mul, ← map_mul, hcomm_xy]
  have hφx_ord : orderOf (φ x.1) = 3 := (orderOf_injective φ hφ_inj x.1).trans hx1_ord
  have hφy_ord : orderOf (φ y.1) = 11 := (orderOf_injective φ hφ_inj y.1).trans hy1_ord
  have h3_dvd_11 : 3 ∣ 11 := by
    rw [← hφx_ord]
    exact orderOf_dvd_of_commute_perm_prime (by decide) hquot_card hφy_ord hcomm_perm
  revert h3_dvd_11; decide

/-- Structural-recursion prime-factor list extraction (trial division starting at `d`). -/
def primeListAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, x, d =>
    if x ≤ 1 then []
    else if x < d * d then [x]
    else if x % d == 0 then
      if (x / d) % d == 0 then primeListAux fuel (x / d) d
      else d :: primeListAux fuel (x / d) d
    else primeListAux fuel x (d + 1)

def MinDiv (x d : ℕ) : Prop := ∀ r : ℕ, 2 ≤ r → r ∣ x → d ≤ r

lemma prime_of_lt_sq_minDiv {x d : ℕ} (hx1 : 1 < x) (hlt : x < d * d) (hmin : MinDiv x d) :
    x.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨hx1, fun m hm2 hmlt hmd => ?_⟩
  obtain ⟨k, hk⟩ := hmd
  have hm_ge : d ≤ m := hmin m hm2 ⟨k, hk⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hk1
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> omega
  have hk_ge : d ≤ k := hmin k hk_ge2 ⟨m, by rw [hk, mul_comm]⟩
  have hsq : d * d ≤ m * k := Nat.mul_le_mul hm_ge hk_ge
  omega

lemma prime_of_dvd_minDiv {x d : ℕ} (hd2 : 2 ≤ d) (hd_dvd : d ∣ x) (hmin : MinDiv x d) :
    d.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hmlt hmd => ?_⟩
  have := hmin m hm2 (hmd.trans hd_dvd)
  omega

lemma mem_primeListAux {fuel x d q : ℕ} (hq : q ∈ primeListAux fuel x d)
    (hd2 : 2 ≤ d) (hmin : MinDiv x d) : q.Prime ∧ q ∣ x := by
  induction fuel generalizing x d with
  | zero => simp [primeListAux] at hq
  | succ f ih =>
    simp only [primeListAux] at hq
    split_ifs at hq with hx1 hlt hdvd hdvd2
    · simp at hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨prime_of_lt_sq_minDiv (by omega) hlt hmin, dvd_refl _⟩
    · have hd_dvd_x : d ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using hdvd)
      have hmin' : MinDiv (x / d) d := fun r hr2 hrd =>
        hmin r hr2 (hrd.trans (Nat.div_dvd_of_dvd hd_dvd_x))
      obtain ⟨hqp, hqd⟩ := ih hq hd2 hmin'
      exact ⟨hqp, hqd.trans (Nat.div_dvd_of_dvd hd_dvd_x)⟩
    · have hd_dvd_x : d ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using hdvd)
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hrest
      · exact ⟨prime_of_dvd_minDiv hd2 hd_dvd_x hmin, hd_dvd_x⟩
      · have hmin' : MinDiv (x / d) d := fun r hr2 hrd =>
          hmin r hr2 (hrd.trans (Nat.div_dvd_of_dvd hd_dvd_x))
        obtain ⟨hqp, hqd⟩ := ih hrest hd2 hmin'
        exact ⟨hqp, hqd.trans (Nat.div_dvd_of_dvd hd_dvd_x)⟩
    · have hndvd : ¬ d ∣ x := by simpa [Nat.dvd_iff_mod_eq_zero] using hdvd
      have hmin' : MinDiv x (d + 1) := fun r hr2 hrd => by
        have := hmin r hr2 hrd
        have hne : r ≠ d := fun heq => hndvd (heq ▸ hrd)
        omega
      exact ih hq (by omega) hmin'

lemma dvd_mem_primeListAux {fuel x d q : ℕ} (hd2 : 2 ≤ d) (hdx : d ≤ x) (hmin : MinDiv x d)
    (hbound : 2 * x ≤ fuel + d) (hq : q.Prime) (hqd : q ∣ x) :
    q ∈ primeListAux fuel x d := by
  induction fuel generalizing x d with
  | zero => omega
  | succ f ih =>
    have hx_pos : 0 < x := by omega
    have hx1 : ¬ (x ≤ 1) := by omega
    simp only [primeListAux, hx1, ↓reduceIte]
    by_cases hlt : x < d * d
    · rw [if_pos hlt]
      have hx_prime := prime_of_lt_sq_minDiv (by omega) hlt hmin
      have hqx := (hx_prime.eq_one_or_self_of_dvd q hqd).resolve_left hq.ne_one
      simp [hqx]
    · rw [if_neg hlt]
      have hsq : d * d ≤ x := Nat.le_of_not_lt hlt
      by_cases hdvd : x % d = 0
      · have hcond : (x % d == 0) = true := by simp [hdvd]
        rw [if_pos hcond]
        have hd_dvd_x : d ∣ x := Nat.dvd_of_mod_eq_zero hdvd
        have hmul : d * (x / d) = x := Nat.mul_div_cancel' hd_dvd_x
        have hdx' : d ≤ x / d := (Nat.le_div_iff_mul_le (by omega)).mpr hsq
        have hmin' : MinDiv (x / d) d := fun r hr2 hrd =>
          hmin r hr2 (hrd.trans (Nat.div_dvd_of_dvd hd_dvd_x))
        have hhalf : 2 * (x / d) ≤ x := by
          calc 2 * (x / d) ≤ d * (x / d) := Nat.mul_le_mul_right _ hd2
            _ = x := hmul
        have hbound' : 2 * (x / d) ≤ f + d := by omega
        rw [← hmul] at hqd
        by_cases hdvd2 : (x / d) % d = 0
        · have hcond2 : ((x / d) % d == 0) = true := by simp [hdvd2]
          rw [if_pos hcond2]
          have hd_dvd_xd : d ∣ x / d := Nat.dvd_of_mod_eq_zero hdvd2
          have hq_rest : q ∣ x / d := by
            rcases hq.dvd_mul.mp hqd with hq_d | hq_r
            · exact hq_d.trans hd_dvd_xd
            · exact hq_r
          exact ih hd2 hdx' hmin' hbound' hq_rest
        · have hcond2 : ¬ ((x / d) % d == 0) = true := by simp [hdvd2]
          rw [if_neg hcond2]
          simp only [List.mem_cons]
          rcases hq.dvd_mul.mp hqd with hq_d | hq_rest
          · left
            have hd_prime := prime_of_dvd_minDiv hd2 hd_dvd_x hmin
            exact (hd_prime.eq_one_or_self_of_dvd q hq_d).resolve_left hq.ne_one
          · right
            exact ih hd2 hdx' hmin' hbound' hq_rest
      · have hcond : ¬ (x % d == 0) = true := by simp [hdvd]
        rw [if_neg hcond]
        have hndvd : ¬ d ∣ x := by rwa [Nat.dvd_iff_mod_eq_zero]
        have hmin' : MinDiv x (d + 1) := fun r hr2 hrd => by
          have := hmin r hr2 hrd
          have hne : r ≠ d := fun heq => hndvd (heq ▸ hrd)
          omega
        have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
        exact ih (by omega) (by omega) hmin' (by omega) hqd

/-- Structural-recursion coprimality test. -/
def coprimeAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, a, 0 => a == 1
  | fuel + 1, a, b => coprimeAux fuel b (a % b)

lemma coprimeAux_spec {fuel a b : ℕ} (h : coprimeAux fuel a b = true) : Nat.Coprime a b := by
  induction fuel generalizing a b with
  | zero => simp [coprimeAux] at h
  | succ f ih =>
    rcases b with _ | b
    · simp only [coprimeAux, beq_iff_eq] at h
      rw [h]; exact Nat.coprime_one_left 1
    · simp only [coprimeAux] at h
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih h

/-- Binary-tree range check of depth `depth` covering `k ∈ [start * 2^depth, (start + 1) * 2^depth)`. -/
def checkRangeTree (m_q q r_max : ℕ) : ℕ → ℕ → Bool
  | 0, start =>
    let d := start * q + 1
    if 2 ≤ d && d ≤ m_q && m_q % d == 0 then
      d < r_max || coprimeAux 80 (q - 1) (m_q / d)
    else true
  | depth + 1, start =>
    checkRangeTree m_q q r_max depth (2 * start) &&
    checkRangeTree m_q q r_max depth (2 * start + 1)

lemma checkRangeTree_spec {m_q q r_max depth start : ℕ}
    (h : checkRangeTree m_q q r_max depth start = true) :
    ∀ k : ℕ, start * 2 ^ depth ≤ k → k < (start + 1) * 2 ^ depth →
      2 ≤ k * q + 1 → k * q + 1 ≤ m_q → (k * q + 1) ∣ m_q →
      k * q + 1 < r_max ∨ Nat.Coprime (q - 1) (m_q / (k * q + 1)) := by
  induction depth generalizing start with
  | zero =>
    intro k hk_lo hk_hi h2 hle hdvd
    obtain rfl : k = start := by simp at hk_lo hk_hi; omega
    simp only [checkRangeTree] at h
    have hcond : (2 ≤ k * q + 1 && k * q + 1 ≤ m_q && m_q % (k * q + 1) == 0) = true := by
      simp [h2, hle, Nat.mod_eq_zero_of_dvd hdvd]
    rw [if_pos hcond] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | hcop
    · exact Or.inl hlt
    · exact Or.inr (coprimeAux_spec hcop)
  | succ dep ih =>
    simp only [checkRangeTree, Bool.and_eq_true] at h
    intro k hk_lo hk_hi h2 hle hdvd
    by_cases hmid : k < (2 * start + 1) * 2 ^ dep
    · have hlo1 : (2 * start) * 2 ^ dep ≤ k := by
        calc (2 * start) * 2 ^ dep = start * 2 ^ (dep + 1) := by rw [pow_succ']; ring
          _ ≤ k := hk_lo
      exact ih h.1 k hlo1 hmid h2 hle hdvd
    · have hlo2 : (2 * start + 1) * 2 ^ dep ≤ k := Nat.le_of_not_lt hmid
      have hhi2 : k < (2 * start + 1 + 1) * 2 ^ dep := by
        calc k < (start + 1) * 2 ^ (dep + 1) := hk_hi
          _ = (2 * start + 1 + 1) * 2 ^ dep := by rw [pow_succ']; ring
      exact ih h.2 k hlo2 hhi2 h2 hle hdvd

def isKilledP3 (m : ℕ) : Bool :=
  let ps := (primeListAux 750 m 2).filter (3 < ·)
  if ps.length < 2 then true
  else if m == 175 || m == 273 || m == 275 then true
  else
    let r_max := ps.foldl max 3
    let n := 27 * m
    ps.reverse.any fun q =>
      let m_q := n / q
      (m_q % q != 0) && checkRangeTree m_q q r_max 9 0

def checkAllP3Tree : ℕ → ℕ → Bool
  | 0, k => if k < 166 then isKilledP3 (2 * k + 39) else true
  | depth + 1, start =>
    checkAllP3Tree depth (2 * start) && checkAllP3Tree depth (2 * start + 1)

lemma checkAllP3Tree_spec {depth start : ℕ} (h : checkAllP3Tree depth start = true) :
    ∀ k : ℕ, start * 2 ^ depth ≤ k → k < (start + 1) * 2 ^ depth →
      k < 166 → isKilledP3 (2 * k + 39) = true := by
  induction depth generalizing start with
  | zero =>
    intro k hk_lo hk_hi hk166
    obtain rfl : k = start := by simp at hk_lo hk_hi; omega
    simp only [checkAllP3Tree, hk166, ↓reduceIte] at h
    exact h
  | succ dep ih =>
    simp only [checkAllP3Tree, Bool.and_eq_true] at h
    intro k hk_lo hk_hi hk166
    by_cases hmid : k < (2 * start + 1) * 2 ^ dep
    · have hlo1 : (2 * start) * 2 ^ dep ≤ k := by
        calc (2 * start) * 2 ^ dep = start * 2 ^ (dep + 1) := by rw [pow_succ']; ring
          _ ≤ k := hk_lo
      exact ih h.1 k hlo1 hmid hk166
    · have hlo2 : (2 * start + 1) * 2 ^ dep ≤ k := Nat.le_of_not_lt hmid
      have hhi2 : k < (2 * start + 1 + 1) * 2 ^ dep := by
        calc k < (start + 1) * 2 ^ (dep + 1) := hk_hi
          _ = (2 * start + 1 + 1) * 2 ^ dep := by rw [pow_succ']; ring
      exact ih h.2 k hlo2 hhi2 hk166

lemma all_p3_tree_ok : checkAllP3Tree 8 0 = true := by decide

lemma all_p3_killed : ∀ j : Fin 166, isKilledP3 (2 * j.val + 39) = true := fun j =>
  checkAllP3Tree_spec all_p3_tree_ok j.val (by omega) (by have := j.isLt; omega) j.isLt

theorem not_odd_simple_1000_to_10000
    (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S))
    (hcube : ((Nat.card S).minFac) ^ 3 ∣ Nat.card S)
    (hge1000 : 1000 ≤ Nat.card S) (hlt10000 : Nat.card S < 10000)
    (hex3 : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) : False := by
  classical
  set n := Nat.card S with hn_def
  set p0 := n.minFac with hp0_def
  have hgt1 : 1 < n := by omega
  have hp0 : p0.Prime := Nat.minFac_prime hgt1.ne'
  have hp0_dvd : p0 ∣ n := Nat.minFac_dvd n
  have hp0_ne2 : p0 ≠ 2 := by
    intro h2; rw [h2] at hp0_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp0_dvd)
  obtain ⟨p1, q1, r1, hp1, hq1, hr1, hpq, hqr, hp1_dvd, hq1_dvd, hr1_dvd⟩ := hex3
  have hp0_le_p1 : p0 ≤ p1 := Nat.minFac_le_of_dvd hp1.two_le hp1_dvd
  have hp0_lt_q1 : p0 < q1 := lt_of_le_of_lt hp0_le_p1 hpq
  have hp0_lt_r1 : p0 < r1 := lt_trans hp0_lt_q1 hqr
  have hcop_pq : Nat.Coprime (p0 ^ 3) q1 :=
    ((Nat.coprime_primes hp0 hq1).mpr (by omega)).pow_left 3
  have hcop_qr : Nat.Coprime q1 r1 :=
    (Nat.coprime_primes hq1 hr1).mpr (by omega)
  have hcop_pr : Nat.Coprime (p0 ^ 3) r1 :=
    ((Nat.coprime_primes hp0 hr1).mpr (by omega)).pow_left 3
  have hprod_dvd : p0 ^ 3 * (q1 * r1) ∣ n :=
    (hcop_pq.mul_right hcop_pr).mul_dvd_of_dvd_of_dvd hcube
      (hcop_qr.mul_dvd_of_dvd_of_dvd hq1_dvd hr1_dvd)
  have hprod_lt : p0 ^ 3 * (q1 * r1) < 10000 :=
    (Nat.le_of_dvd (by omega) hprod_dvd).trans_lt hlt10000
  have hp0_lt7 : p0 < 7 := by
    by_contra hge7
    have hq1_ge : 8 ≤ q1 := by omega
    have hr1_ge : 9 ≤ r1 := by omega
    have hpow : 7 ^ 3 * (8 * 9) ≤ p0 ^ 3 * (q1 * r1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (Nat.mul_le_mul hq1_ge hr1_ge)
    omega
  have hp0_35 : p0 = 3 ∨ p0 = 5 := by
    have h2 : 2 ≤ p0 := hp0.two_le
    have h4 : p0 ≠ 4 := fun h => by rw [h] at hp0; revert hp0; decide
    have h6 : p0 ≠ 6 := fun h => by rw [h] at hp0; revert hp0; decide
    omega
  rcases hp0_35 with hp3 | hp5
  · -- Case `p0 = 3`: `n = 27 * m`, `38 ≤ m ≤ 370`, `Odd m`.
    rw [hp3] at hcube hprod_dvd hp0_lt_q1
    obtain ⟨m, hm_eq⟩ := hcube
    change n = 27 * m at hm_eq
    have hm_odd : Odd m := by
      by_contra hmev
      have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hmev)
      have h2n : 2 ∣ n := hm_eq ▸ dvd_mul_of_dvd_right h2m _
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    have hq1_dvd_m : q1 ∣ m := by
      have hcop : Nat.Coprime q1 27 :=
        ((Nat.coprime_primes hq1 (by decide : Nat.Prime 3)).mpr (by omega)).pow_right 3
      rw [hm_eq] at hq1_dvd
      exact hcop.dvd_of_dvd_mul_left hq1_dvd
    have hr1_dvd_m : r1 ∣ m := by
      have hcop : Nat.Coprime r1 27 :=
        ((Nat.coprime_primes hr1 (by decide : Nat.Prime 3)).mpr (by omega)).pow_right 3
      rw [hm_eq] at hr1_dvd
      exact hcop.dvd_of_dvd_mul_left hr1_dvd
    obtain ⟨j, hj_eq⟩ := hm_odd
    have hj_le184 : j ≤ 184 := by omega
    have hm_ge39 : 39 ≤ m := by omega
    have hj_ge19 : 19 ≤ j := by omega
    set k := j - 19
    have hk_lt : k < 166 := by omega
    have hm_val : m = 2 * k + 39 := by omega
    have hkilled := all_p3_killed ⟨k, hk_lt⟩
    dsimp only at hkilled
    rw [← hm_val] at hkilled
    have hmin_m : MinDiv m 2 := fun r hr2 _ => hr2
    have hbound_m : 2 * m ≤ 750 + 2 := by omega
    have hq_mem : q1 ∈ (primeListAux 750 m 2).filter (3 < ·) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨dvd_mem_primeListAux (by decide) (by omega) hmin_m hbound_m hq1 hq1_dvd_m, hp0_lt_q1⟩
    have hr_mem : r1 ∈ (primeListAux 750 m 2).filter (3 < ·) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨dvd_mem_primeListAux (by decide) (by omega) hmin_m hbound_m hr1 hr1_dvd_m, hp0_lt_q1.trans hqr⟩
    set ps := (primeListAux 750 m 2).filter (3 < ·)
    have hps_len : ¬ ps.length < 2 := by
      intro hlt2
      match hps_eq : ps with
      | [] => simp at hq_mem
      | [a] =>
        simp only [List.mem_singleton] at hq_mem hr_mem
        omega
      | _ :: _ :: _ => simp at hlt2
    simp only [isKilledP3] at hkilled
    change (if ps.length < 2 then true
      else if m == 175 || m == 273 || m == 275 then true
      else _) = true at hkilled
    rw [if_neg hps_len] at hkilled
    by_cases hman : (m == 175 || m == 273 || m == 275) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at hman
      rcases hman with (hm175 | hm273) | hm275
      · exact not_simple_card_4725 hnc (by rw [← hn_def, hm_eq, hm175])
      · exact not_simple_card_7371 hnc (by rw [← hn_def, hm_eq, hm273])
      · exact not_simple_card_7425 hnc (by rw [← hn_def, hm_eq, hm275])
    · rw [if_neg hman] at hkilled
      simp only [List.any_eq_true, List.mem_reverse, Bool.and_eq_true, bne_iff_ne, ne_eq,
        ← Nat.dvd_iff_mod_eq_zero] at hkilled
      obtain ⟨q, hq_ps, hq_ndvd, hq_range⟩ := hkilled
      have hq_raw : q ∈ primeListAux 750 m 2 := by
        simp only [List.mem_filter] at hq_ps
        exact hq_ps.1
      obtain ⟨hq_prime, hq_dvd_m⟩ := mem_primeListAux hq_raw (by decide) hmin_m
      have hq_dvd_n : q ∣ n := hq_dvd_m.trans (hm_eq ▸ dvd_mul_left m 27)
      have hq_gt3 : 3 < q := by
        simp only [List.mem_filter, decide_eq_true_eq] at hq_ps
        exact hq_ps.2
      have hq_ne4 : q ≠ 4 := fun h => by rw [h] at hq_prime; revert hq_prime; decide
      have hq_ge5 : 5 ≤ q := by omega
      set r_max := ps.foldl max 3
      have hfold_spec : ∀ (l : List ℕ) (acc : ℕ),
          (∀ x ∈ l, x ∈ primeListAux 750 m 2) → acc.Prime → acc ∣ n →
          (l.foldl max acc).Prime ∧ (l.foldl max acc) ∣ n := by
        intro l
        induction l with
        | nil => intro acc _ ha hd; exact ⟨ha, hd⟩
        | cons x xs ih =>
          intro acc hmem ha hd
          simp only [List.foldl_cons]
          have hx_raw : x ∈ primeListAux 750 m 2 := hmem x (by simp)
          obtain ⟨hxp, hxd⟩ := mem_primeListAux hx_raw (by decide) hmin_m
          have hxd_n : x ∣ n := hxd.trans (hm_eq ▸ dvd_mul_left m 27)
          apply ih (max acc x) (fun y hy => hmem y (by simp [hy]))
          · rcases le_total acc x with hle | hle
            · rw [max_eq_right hle]; exact hxp
            · rw [max_eq_left hle]; exact ha
          · rcases le_total acc x with hle | hle
            · rw [max_eq_right hle]; exact hxd_n
            · rw [max_eq_left hle]; exact hd
      have hr_spec : r_max.Prime ∧ r_max ∣ n :=
        hfold_spec ps 3 (fun x hx => by
          dsimp only [ps] at hx
          simp only [List.mem_filter] at hx; exact hx.1)
          (by decide) (by rw [hm_eq]; exact dvd_mul_of_dvd_left (by decide) m)
      have hkill_fn := checkRangeTree_spec hq_range
      refine not_simple_of_sylow_burnside_prime hnc hn_def.symm hq_prime hq_dvd_n
        ?_ hr_spec.1 hr_spec.2 ?_
      · rw [hm_eq]; exact hq_ndvd
      · intro d hd2 hd_dvd hd_mod
        have h27m_lt : 27 * m < 10000 := by rw [← hm_eq]; exact hlt10000
        have hm_q_le : (27 * m) / q ≤ 1999 :=
          Nat.div_le_of_le_mul (by nlinarith)
        have hd_le : d ≤ (27 * m) / q := by
          rw [← hm_eq]
          exact Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd_n) hq_prime.pos) hd_dvd
        have hd_decomp : d = (d / q) * q + 1 := by
          conv_lhs => rw [← Nat.div_add_mod d q, hd_mod, mul_comm]
        have hk_lt512 : d / q < (0 + 1) * 2 ^ 9 := by
          have hmul_le : (d / q) * q ≤ d := Nat.div_mul_le_self d q
          have : (d / q) * 5 ≤ 1999 := by nlinarith
          omega
        rw [hm_eq] at hd_dvd ⊢
        rw [hd_decomp] at hd2 hd_le hd_dvd ⊢
        exact hkill_fn (d / q) (by rw [Nat.zero_mul]; exact Nat.zero_le _) hk_lt512 hd2 hd_le hd_dvd
  · -- Case `p0 = 5`: `n = 125 * m`, `q1 ≥ 7`, `r1 ≥ 11`, `125 * q1 * r1 ∣ n < 10000`, so `n = 9625`!
    rw [hp5] at hcube hprod_dvd hprod_lt hp0_lt_q1
    have hq1_ne6 : q1 ≠ 6 := fun h => by rw [h] at hq1; revert hq1; decide
    have hq1_ge7 : 7 ≤ q1 := by omega
    have hr1_ne8 : r1 ≠ 8 := fun h => by rw [h] at hr1; revert hr1; decide
    have hr1_ne9 : r1 ≠ 9 := fun h => by rw [h] at hr1; revert hr1; decide
    have hr1_ne10 : r1 ≠ 10 := fun h => by rw [h] at hr1; revert hr1; decide
    have hr1_ge11 : 11 ≤ r1 := by omega
    have hqr_lt80 : q1 * r1 < 80 := by nlinarith
    have hqr_ge77 : 77 ≤ q1 * r1 := Nat.mul_le_mul hq1_ge7 hr1_ge11
    have hq1_eq7 : q1 = 7 := by
      by_contra hne
      have hq1_ge8 : 8 ≤ q1 := by omega
      have : 8 * 11 ≤ q1 * r1 := Nat.mul_le_mul hq1_ge8 hr1_ge11
      omega
    have hr1_eq11 : r1 = 11 := by
      rw [hq1_eq7] at hqr_lt80
      omega
    have h9625_dvd : 9625 ∣ n := by
      rw [hq1_eq7, hr1_eq11] at hprod_dvd
      simpa using hprod_dvd
    have hn_9625 : n = 9625 := by
      have hle : 9625 ≤ n := Nat.le_of_dvd (by omega) h9625_dvd
      obtain ⟨t, ht⟩ := h9625_dvd
      have ht1 : t = 1 := by nlinarith
      rw [ht, ht1, mul_one]
    refine not_simple_of_sylow_burnside_prime hnc hn_9625 (q := 11) (r_max := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    intro d hd2 hd_dvd hd_mod
    have htree : checkRangeTree 875 11 11 7 0 = true := by decide
    have hkill_fn := checkRangeTree_spec htree
    have hd_le : d ≤ 875 := Nat.le_of_dvd (by decide) hd_dvd
    have hd_decomp : d = (d / 11) * 11 + 1 := by
      conv_lhs => rw [← Nat.div_add_mod d 11, hd_mod, mul_comm]
    have hk_lt128 : d / 11 < (0 + 1) * 2 ^ 7 := by
      have : d / 11 ≤ 875 / 11 := Nat.div_le_div_right hd_le
      omega
    rw [hd_decomp] at hd2 hd_le hd_dvd ⊢
    exact hkill_fn (d / 11) (by rw [Nat.zero_mul]; exact Nat.zero_le _) hk_lt128 hd2 hd_le hd_dvd

end OMA.OddSimple1000To10000

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1.H1 :=
  fun S _ _ _ hnc hodd hcube hge1000 hlt10000 hex3 =>
    OMA.OddSimple1000To10000.not_odd_simple_1000_to_10000 S hnc hodd hcube hge1000 hlt10000 hex3
