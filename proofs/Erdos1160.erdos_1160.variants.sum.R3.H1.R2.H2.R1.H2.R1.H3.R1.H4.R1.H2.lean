import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H3.R1.H4.R1.H2`:
No odd-order finite nonabelian simple group with at least three distinct prime divisors
has order in `[10000, 18000)`.
-/

namespace OMA.OddSimple10k18k

/-- Finiteness of `Sylow p S` for finite `S`. -/
lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

/-- A finite nonabelian simple group cannot have prime-power order `p ^ k`. -/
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

lemma sylow_card_of_eq_pow_mul {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma pow_mod_eq_pow {G : Type*} [Group G] {p : ℕ} {x : G} (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hxp, one_pow, mul_one]

lemma nat_card_compl_subtype {α : Type*} [Finite α] (Q : α → Prop) :
    Nat.card {x : α // ¬ Q x} = Nat.card α - Nat.card {x : α // Q x} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsum : Fintype.card ({x : α // Q x} ⊕ {x : α // ¬ Q x}) = Fintype.card α :=
    Fintype.card_congr (Equiv.sumCompl Q)
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hsum
  omega

def evalPairHom {G : Type*} [Group G] (hcomm : IsMulCommutative G) {p : ℕ} [NeZero p]
    (hexp : ∀ x : G, x ^ p = 1) (u₁ u₂ : G) :
    Multiplicative (ZMod p × ZMod p) →* G where
  toFun m := u₁ ^ (Multiplicative.toAdd m).1.val * u₂ ^ (Multiplicative.toAdd m).2.val
  map_one' := by
    change u₁ ^ (0 : ZMod p).val * u₂ ^ (0 : ZMod p).val = 1
    simp
  map_mul' m n := by
    let a₁ := (Multiplicative.toAdd m).1
    let b₁ := (Multiplicative.toAdd m).2
    let a₂ := (Multiplicative.toAdd n).1
    let b₂ := (Multiplicative.toAdd n).2
    change u₁ ^ (a₁ + a₂).val * u₂ ^ (b₁ + b₂).val =
      (u₁ ^ a₁.val * u₂ ^ b₁.val) * (u₁ ^ a₂.val * u₂ ^ b₂.val)
    rw [ZMod.val_add, ZMod.val_add, pow_mod_eq_pow (hexp u₁), pow_mod_eq_pow (hexp u₂),
      pow_add, pow_add]
    have hc : u₂ ^ b₁.val * u₁ ^ a₂.val = u₁ ^ a₂.val * u₂ ^ b₁.val :=
      hcomm.is_comm.comm _ _
    calc (u₁ ^ a₁.val * u₁ ^ a₂.val) * (u₂ ^ b₁.val * u₂ ^ b₂.val)
        = u₁ ^ a₁.val * (u₁ ^ a₂.val * u₂ ^ b₁.val) * u₂ ^ b₂.val := by group
      _ = u₁ ^ a₁.val * (u₂ ^ b₁.val * u₁ ^ a₂.val) * u₂ ^ b₂.val := by rw [hc]
      _ = (u₁ ^ a₁.val * u₂ ^ b₁.val) * (u₁ ^ a₂.val * u₂ ^ b₂.val) := by group

lemma evalPairHom_bijective {G : Type*} [Group G] [Finite G] (hcomm : IsMulCommutative G)
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2)
    (hexp : ∀ x : G, x ^ p = 1) {u₁ u₂ : G} (hu₁ : u₁ ≠ 1) (hu₂ : u₂ ∉ Subgroup.zpowers u₁) :
    Function.Bijective (evalPairHom hcomm hexp u₁ u₂) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Fintype G := Fintype.ofFinite G
  let φ := evalPairHom hcomm hexp u₁ u₂
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro m hm
    let a := (Multiplicative.toAdd m).1
    let b := (Multiplicative.toAdd m).2
    have hprod : u₁ ^ a.val * u₂ ^ b.val = 1 := MonoidHom.mem_ker.mp hm
    have hb0 : b = 0 := by
      by_contra hb_ne
      let c : ZMod p := b⁻¹
      have hbc : b * c = 1 := mul_inv_cancel₀ hb_ne
      have hbc_val : (b.val * c.val) % p = 1 := by
        have h1 := congrArg ZMod.val hbc
        rwa [ZMod.val_mul, ZMod.val_one p] at h1
      have hpow_c : (u₁ ^ a.val * u₂ ^ b.val) ^ c.val = 1 := by rw [hprod, one_pow]
      have hcomm_ab : Commute (u₁ ^ a.val) (u₂ ^ b.val) := hcomm.is_comm.comm _ _
      rw [hcomm_ab.mul_pow, ← pow_mul, ← pow_mul, ← pow_mod_eq_pow (hexp u₂), hbc_val, pow_one] at hpow_c
      have hu₂_eq : u₂ = (u₁ ^ (a.val * c.val))⁻¹ := (inv_eq_of_mul_eq_one_right hpow_c).symm
      rw [hu₂_eq] at hu₂
      exact hu₂ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers u₁) _))
    have ha0 : a = 0 := by
      rw [hb0, ZMod.val_zero, pow_zero, mul_one] at hprod
      have hord_u₁ : orderOf u₁ = p := by
        have hd := orderOf_dvd_of_pow_eq_one (hexp u₁)
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
        · exact absurd (orderOf_eq_one_iff.mp h1) hu₁
        · exact hp_eq
      have hdvd_a : p ∣ a.val := by
        have hd0 := orderOf_dvd_of_pow_eq_one hprod
        rwa [hord_u₁] at hd0
      have ha_val0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a a.val_lt
      exact (ZMod.val_eq_zero a).mp ha_val0
    have hm_zero : Multiplicative.toAdd m = (0, 0) := Prod.ext ha0 hb0
    exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective hm_zero)
  have hcard_dom : Fintype.card (Multiplicative (ZMod p × ZMod p)) = Fintype.card G := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card,
      ← sq, ← Nat.card_eq_fintype_card, hcard]
  exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_dom⟩

lemma card_mulAut_of_card_prime_sq_not_cyclic {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2) (hncyc : ¬ IsCyclic G) :
    Nat.card (MulAut G) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hcomm : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hcard
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Finite (MulAut G) :=
    Finite.of_injective (fun φ : MulAut G => (φ : G → G)) DFunLike.coe_injective
  let _ : Fintype (MulAut G) := Fintype.ofFinite _
  have hexp : ∀ x : G, x ^ p = 1 := by
    intro x
    have hdvd : orderOf x ∣ p ^ 2 := hcard ▸ orderOf_dvd_natCard x
    obtain ⟨i, hi_le, hord⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases i
    · rw [pow_zero] at hord
      rw [orderOf_eq_one_iff.mp hord, one_pow]
    · rw [pow_one] at hord
      rw [← hord]; exact pow_orderOf_eq_one x
    · exfalso; apply hncyc
      have hz_card : Nat.card (Subgroup.zpowers x) = p ^ 2 := by rw [Nat.card_zpowers, hord]
      have hbij : Function.Bijective (Subgroup.zpowers x).subtype :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subgroup.subtype_injective _,
            by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hz_card, hcard]⟩
      refine ⟨⟨x, fun y => ?_⟩⟩
      obtain ⟨z, rfl⟩ := hbij.2 y
      exact z.2
  have hord_ne1 : ∀ x : G, x ≠ 1 → orderOf x = p := fun x hx => by
    have hd := orderOf_dvd_of_pow_eq_one (hexp x)
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hx
    · exact hp_eq
  have hgt1 : 1 < Nat.card G := by
    rw [hcard]; calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by decide)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨e₁, he₁_ne1⟩ := exists_ne (1 : G)
  have hex_e₂ : ∃ e₂ : G, e₂ ∉ Subgroup.zpowers e₁ := by
    by_contra! hall
    have htop : Subgroup.zpowers e₁ = ⊤ := eq_top_iff.mpr fun x _ => hall x
    have hc : Nat.card (Subgroup.zpowers e₁) = p := by rw [Nat.card_zpowers, hord_ne1 e₁ he₁_ne1]
    rw [htop, Subgroup.card_top, hcard] at hc
    have hp2 : p ^ 1 = p ^ 2 := by rw [pow_one]; exact hc.symm
    have := Nat.pow_right_injective hp.one_lt hp2
    omega
  obtain ⟨e₂, he₂_not⟩ := hex_e₂
  let Φ₀ : Multiplicative (ZMod p × ZMod p) ≃* G :=
    MulEquiv.ofBijective (evalPairHom hcomm hexp e₁ e₂)
      (evalPairHom_bijective hcomm hp hcard hexp he₁_ne1 he₂_not)
  let m₁ : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (1, 0)
  let m₂ : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (0, 1)
  have hval_one : (1 : ZMod p).val = 1 := ZMod.val_one p
  have heval_m₁ : ∀ u₁ u₂ : G, evalPairHom hcomm hexp u₁ u₂ m₁ = u₁ := fun u₁ u₂ => by
    change u₁ ^ (1 : ZMod p).val * u₂ ^ (0 : ZMod p).val = u₁
    rw [hval_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
  have heval_m₂ : ∀ u₁ u₂ : G, evalPairHom hcomm hexp u₁ u₂ m₂ = u₂ := fun u₁ u₂ => by
    change u₁ ^ (0 : ZMod p).val * u₂ ^ (1 : ZMod p).val = u₂
    rw [ZMod.val_zero, hval_one, pow_zero, pow_one, one_mul]
  let BasisSet := Σ u₁ : {x : G // x ≠ 1}, {u₂ : G // u₂ ∉ Subgroup.zpowers u₁.1}
  have basis_ext : ∀ s₁ s₂ : BasisSet, s₁.1.1 = s₂.1.1 → s₁.2.1 = s₂.2.1 → s₁ = s₂ := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ rfl rfl
    rfl
  let toBasis (φ : MulAut G) : BasisSet :=
    ⟨⟨φ e₁, fun h => he₁_ne1 (φ.injective (h.trans (map_one φ).symm))⟩,
     ⟨φ e₂, fun ⟨k, hk⟩ => he₂_not ⟨k, φ.injective (by simpa [map_zpow] using hk)⟩⟩⟩
  let ofBasis (b : BasisSet) : MulAut G :=
    Φ₀.symm.trans (MulEquiv.ofBijective (evalPairHom hcomm hexp b.1.1 b.2.1)
      (evalPairHom_bijective hcomm hp hcard hexp b.1.2 b.2.2))
  have hleft : Function.LeftInverse ofBasis toBasis := by
    intro φ
    apply MulEquiv.ext
    intro x
    obtain ⟨m, rfl⟩ := Φ₀.surjective x
    let a := (Multiplicative.toAdd m).1
    let b := (Multiplicative.toAdd m).2
    change evalPairHom hcomm hexp (φ e₁) (φ e₂) (Φ₀.symm (Φ₀ m)) = φ (Φ₀ m)
    rw [Φ₀.symm_apply_apply]
    change (φ e₁) ^ a.val * (φ e₂) ^ b.val = φ (e₁ ^ a.val * e₂ ^ b.val)
    rw [map_mul, map_pow, map_pow]
  have hright : Function.RightInverse ofBasis toBasis := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    apply basis_ext
    · have hm₁ : Φ₀ m₁ = e₁ := heval_m₁ e₁ e₂
      change (ofBasis ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩) e₁ = u₁
      rw [← hm₁]
      change evalPairHom hcomm hexp u₁ u₂ (Φ₀.symm (Φ₀ m₁)) = u₁
      rw [Φ₀.symm_apply_apply, heval_m₁]
    · have hm₂ : Φ₀ m₂ = e₂ := heval_m₂ e₁ e₂
      change (ofBasis ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩) e₂ = u₂
      rw [← hm₂]
      change evalPairHom hcomm hexp u₁ u₂ (Φ₀.symm (Φ₀ m₂)) = u₂
      rw [Φ₀.symm_apply_apply, heval_m₂]
  have hcard_u₁ : Fintype.card {x : G // x ≠ 1} = p ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card]
    have h1 := nat_card_compl_subtype (fun x : G => x = 1)
    have hunit : Nat.card {x : G // x = 1} = 1 := Nat.card_unique
    rw [hcard, hunit] at h1
    exact h1
  have hcard_u₂ : ∀ u₁ : {x : G // x ≠ 1},
      Fintype.card {u₂ : G // u₂ ∉ Subgroup.zpowers u₁.1} = p ^ 2 - p := fun u₁ => by
    rw [← Nat.card_eq_fintype_card]
    have h1 := nat_card_compl_subtype (fun x : G => x ∈ Subgroup.zpowers u₁.1)
    have hzp : Nat.card {x : G // x ∈ Subgroup.zpowers u₁.1} = p := by
      change Nat.card (Subgroup.zpowers u₁.1) = p
      rw [Nat.card_zpowers, hord_ne1 u₁.1 u₁.2]
    rw [hcard, hzp] at h1
    exact h1
  rw [Nat.card_eq_fintype_card, Fintype.card_congr ⟨toBasis, ofBasis, hleft, hright⟩,
    Fintype.card_sigma, Finset.sum_congr rfl fun u₁ _ => hcard_u₂ u₁,
    Finset.sum_const, Finset.card_univ, hcard_u₁, smul_eq_mul]

/-- Burnside transfer contradiction when an abelian Sylow `p`-subgroup `P` has
`[N(P) : C(P)] = 1`. -/
lemma not_simple_of_normalizer_le_centralizer {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S) (hP_gt1 : 1 < Nat.card P)
    (hNP_le_CP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) : False := by
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP_le_CP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP_le_CP
  have hK_idx : K.index = Nat.card P := hcomp.symm.index_eq_card
  have hK_ne_top : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right hK_ne_top
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have hm := K.index_mul_card
    rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one, P.card_eq_multiplicity] at hm
    exact hm.symm
  exact not_card_prime_pow hnc p _ hp hS_card

/-- If `Nat.card P = p` (prime), then `Nat.card (MulAut P) = p - 1`. -/
lemma card_mulAut_of_card_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) :
    Nat.card (MulAut G) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card hcard
  rw [hcyc.card_mulAut, hcard, Nat.totient_prime hp]

/-- If `Nat.card P = p ^ 2` (`p` prime), then `Nat.card (MulAut P) ∣ (p ^ 2 - 1) * (p ^ 2 - p)`. -/
lemma card_mulAut_dvd_of_card_prime_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ 2) :
    Nat.card (MulAut G) ∣ (p ^ 2 - 1) * (p ^ 2 - p) := by
  by_cases hcyc : IsCyclic G
  · rw [hcyc.card_mulAut, hcard, Nat.totient_prime_pow hp (by decide)]
    have hp1 : 1 ≤ p := hp.one_le
    have hp2_ge : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left p hp.pos
    have heq : (p ^ 2 - 1) * (p ^ 2 - p) = p * (p - 1) * ((p - 1) * (p + 1)) := by
      zify [hp1, hp2_ge, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [heq, show 2 - 1 = 1 by decide, pow_one]
    exact dvd_mul_right _ _
  · rw [card_mulAut_of_card_prime_sq_not_cyclic hp hcard hcyc]

/-- Structurally recursive extraction of `(a, m)` with `p ^ a * m = n` and `¬ p ∣ m`. -/
def ordComplFuel (fuel n p acc : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (acc, n)
  | fuel' + 1 =>
    if n % p = 0 then ordComplFuel fuel' (n / p) p (acc + 1)
    else (acc, n)

lemma ordComplFuel_spec (fuel n p acc : ℕ) (hp : 1 < p) (hn : 0 < n) (hf : n < 2 ^ fuel) :
    let (a, m) := ordComplFuel fuel n p acc
    p ^ (a - acc) * m = n ∧ acc ≤ a ∧ ¬ p ∣ m ∧ 0 < m := by
  induction fuel generalizing n acc with
  | zero => simp at hf; omega
  | succ fuel' ih =>
    unfold ordComplFuel
    by_cases hmod : n % p = 0
    · rw [if_pos hmod]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hdiv_lt : n / p < 2 ^ fuel' := by
        have h1 : n / p ≤ n / 2 := Nat.div_le_div_left (by omega) (by decide)
        rw [pow_succ'] at hf
        omega
      obtain ⟨hmul, hle, hndvd, hm_pos⟩ := ih (n / p) (acc + 1) hdiv_pos hdiv_lt
      refine ⟨?_, by omega, hndvd, hm_pos⟩
      have hpow : (ordComplFuel fuel' (n / p) p (acc + 1)).1 - acc =
          1 + ((ordComplFuel fuel' (n / p) p (acc + 1)).1 - (acc + 1)) := by omega
      rw [hpow, pow_add, pow_one, mul_assoc, hmul, Nat.mul_div_cancel' hdvd]
    · rw [if_neg hmod]
      exact ⟨by simp, le_rfl, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), hn⟩

/-- Structurally recursive prime factor finder up to `18000`. -/
def trialDiv (fuel n d : ℕ) : List ℕ :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if n ≤ 1 then []
    else if d * d > n then [n]
    else if n % d = 0 then d :: trialDiv fuel' (n / d) d
    else trialDiv fuel' n (d + 1)

def primeFactorsFast (n : ℕ) : List ℕ :=
  trialDiv 200 n 2

lemma trialDiv_sound (fuel n d : ℕ) (hd : 2 ≤ d)
    (hmin : ∀ x, 2 ≤ x → x < d → ¬ x ∣ n) :
    ∀ q ∈ trialDiv fuel n d, q.Prime ∧ q ∣ n := by
  induction fuel generalizing n d with
  | zero => intro q hq; simp [trialDiv] at hq
  | succ fuel' ih =>
    intro q hq
    unfold trialDiv at hq
    split_ifs at hq with hn1 hgt hmod
    · simp at hq
    · simp only [List.mem_singleton] at hq
      subst hq
      refine ⟨?_, dvd_refl q⟩
      rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm2 hm_lt hm_dvd => ?_⟩
      by_cases hm_lt_d : m < d
      · exact hmin m hm2 hm_lt_d hm_dvd
      · have hm_ge_d : d ≤ m := by omega
        have hk_dvd : q / m ∣ q := Nat.div_dvd_of_dvd hm_dvd
        have hk_pos : 0 < q / m := Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd) (by omega)
        have hk_ge2 : 2 ≤ q / m := by
          by_contra hk1
          have hk_eq1 : q / m = 1 := by omega
          have hqm : m * (q / m) = q := Nat.mul_div_cancel' hm_dvd
          rw [hk_eq1, mul_one] at hqm
          omega
        have hk_lt_d : q / m < d := by
          by_contra hk_ge_d
          have hmul : d * d ≤ m * (q / m) := Nat.mul_le_mul hm_ge_d (by omega)
          rw [Nat.mul_div_cancel' hm_dvd] at hmul
          omega
        exact hmin (q / m) hk_ge2 hk_lt_d hk_dvd
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd_prime : d.Prime := by
        rw [Nat.prime_def_lt']
        exact ⟨hd, fun m hm2 hm_lt hm_dvd => hmin m hm2 hm_lt (hm_dvd.trans hdvd)⟩
      have hmin_div : ∀ x, 2 ≤ x → x < d → ¬ x ∣ n / d := fun x hx2 hx_lt hxd =>
        hmin x hx2 hx_lt (hxd.trans (Nat.div_dvd_of_dvd hdvd))
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq_rest
      · exact ⟨hd_prime, hdvd⟩
      · obtain ⟨hqp, hqd⟩ := ih (n / d) d hd hmin_div q hq_rest
        exact ⟨hqp, hqd.trans (Nat.div_dvd_of_dvd hdvd)⟩
    · have hmin_succ : ∀ x, 2 ≤ x → x < d + 1 → ¬ x ∣ n := by
        intro x hx2 hx_lt hxd
        by_cases hxd_eq : x = d
        · subst hxd_eq; exact hmod (Nat.mod_eq_zero_of_dvd hxd)
        · exact hmin x hx2 (by omega) hxd
      exact ih n (d + 1) (by omega) hmin_succ q hq

lemma trialDiv_complete (fuel n d : ℕ) (hd : 2 ≤ d) (hn_pos : 0 < n) (hn_lt : n < 18000)
    (hmin : ∀ x, 2 ≤ x → x < d → ¬ x ∣ n)
    (hf : (136 - d) + Nat.log2 n < fuel) :
    ∀ p : ℕ, p.Prime → p ∣ n → p ∈ trialDiv fuel n d := by
  induction fuel generalizing n d with
  | zero => omega
  | succ fuel' ih =>
    intro p hp hp_dvd
    unfold trialDiv
    split_ifs with hn1 hgt hmod
    · have := Nat.le_of_dvd hn_pos hp_dvd; have := hp.two_le; omega
    · simp only [List.mem_singleton]
      by_contra hp_ne
      have hp_lt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) hp_ne
      have hp_ge_d : d ≤ p := by
        by_contra hp_lt_d
        exact hmin p hp.two_le (by omega) hp_dvd
      have hq_dvd : n / p ∣ n := Nat.div_dvd_of_dvd hp_dvd
      have hq_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
      have hq_ge2 : 2 ≤ n / p := by
        by_contra hq1
        have hq_eq1 : n / p = 1 := by omega
        have h1 := Nat.mul_div_cancel' hp_dvd
        rw [hq_eq1, mul_one] at h1; omega
      have hq_lt_d : n / p < d := by
        by_contra hq_ge_d
        have hmul : d * d ≤ p * (n / p) := Nat.mul_le_mul hp_ge_d (by omega)
        rw [Nat.mul_div_cancel' hp_dvd] at hmul
        omega
      exact hmin (n / p) hq_ge2 hq_lt_d hq_dvd
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd_prime : d.Prime := by
        rw [Nat.prime_def_lt']
        exact ⟨hd, fun m hm2 hm_lt hm_dvd => hmin m hm2 hm_lt (hm_dvd.trans hdvd)⟩
      by_cases hpd : p = d
      · subst hpd; simp
      · have hmin_div : ∀ x, 2 ≤ x → x < d → ¬ x ∣ n / d := fun x hx2 hx_lt hxd =>
          hmin x hx2 hx_lt (hxd.trans (Nat.div_dvd_of_dvd hdvd))
        have hnd_lt : n / d < 18000 := lt_of_le_of_lt (Nat.div_le_self n d) hn_lt
        have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
        have hlog : Nat.log2 (n / d) < Nat.log2 n := by
          have h1 : 2 ^ Nat.log2 (n / d) ≤ n / d := Nat.log2_self_le hnd_pos.ne'
          have h2 : n / d ≤ n / 2 := Nat.div_le_div_left hd (by decide)
          have h3 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
          have h4 : 2 ^ (Nat.log2 (n / d) + 1) < 2 ^ (Nat.log2 n + 1) := by
            rw [pow_succ']
            have h5 : 2 * (n / d) ≤ n := by
              calc 2 * (n / d) ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 h2
                _ ≤ n := Nat.mul_div_le n 2
            omega
          have h5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
          omega
        have hp_div : p ∣ n / d := by
          have hcop : Nat.Coprime p d :=
            (hp.coprime_iff_not_dvd.mpr fun h => hpd ((hd_prime.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)).symm.symm
          exact hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hdvd).symm ▸ hp_dvd)
        have hmem := ih (n / d) d hd hnd_pos hnd_lt hmin_div (by omega) p hp hp_div
        simp [hmem]
    · have hd_lt135 : d < 135 := by
        by_contra hd135
        have h1 : 135 ≤ d := by omega
        have h2 : 135 * 135 ≤ d * d := Nat.mul_le_mul h1 h1
        omega
      have hmin_succ : ∀ x, 2 ≤ x → x < d + 1 → ¬ x ∣ n := by
        intro x hx2 hx_lt hxd
        by_cases hxd_eq : x = d
        · subst hxd_eq; exact hmod (Nat.mod_eq_zero_of_dvd hxd)
        · exact hmin x hx2 (by omega) hxd
      have hsub : 136 - (d + 1) + 1 = 136 - d := by omega
      have hf' : (136 - (d + 1)) + Nat.log2 n < fuel' := by rw [← hsub] at hf; omega
      exact ih n (d + 1) (by omega) hn_pos hn_lt hmin_succ hf' p hp hp_dvd

lemma primeFactorsFast_sound (n : ℕ) :
    ∀ q ∈ primeFactorsFast n, q.Prime ∧ q ∣ n :=
  trialDiv_sound 200 n 2 (by decide) (fun _ hx2 hlt => by omega)

lemma primeFactorsFast_complete (n : ℕ) (hn_pos : 0 < n) (hn_lt : n < 18000) :
    ∀ p : ℕ, p.Prime → p ∣ n → p ∈ primeFactorsFast n := by
  have hlog : Nat.log2 n < 15 := by
    have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn_pos.ne'
    have h2 : 2 ^ Nat.log2 n < 2 ^ 15 := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  exact trialDiv_complete 200 n 2 (by decide) hn_pos hn_lt (fun _ hx2 hlt => by omega) (by omega)

/-- Fast `O(sqrt m)` divisor generator. -/
def divisorsUpTo (m k : ℕ) : List ℕ :=
  match k with
  | 0 => []
  | k' + 1 =>
    let rest := divisorsUpTo m k'
    if m % (k' + 1) = 0 then
      let q := m / (k' + 1)
      if q = k' + 1 then (k' + 1) :: rest
      else (k' + 1) :: q :: rest
    else rest

lemma mem_divisorsUpTo_of_dvd_of_le (m k d : ℕ) (hd_pos : 0 < d) (hd_le : d ≤ k) (hd_dvd : d ∣ m) :
    d ∈ divisorsUpTo m k := by
  induction k with
  | zero => omega
  | succ k' ih =>
    unfold divisorsUpTo
    by_cases heq : d = k' + 1
    · rw [heq]
      have hmod : m % (k' + 1) = 0 := Nat.mod_eq_zero_of_dvd (heq ▸ hd_dvd)
      rw [if_pos hmod]
      dsimp only
      split_ifs <;> simp
    · have hd_le' : d ≤ k' := by omega
      have hmem := ih hd_le'
      dsimp only
      split_ifs <;> simp [hmem]

lemma div_mem_divisorsUpTo_of_dvd_of_le (m k d : ℕ) (hm_pos : 0 < m)
    (hq_pos : 0 < m / d) (hq_le : m / d ≤ k) (hd_dvd : d ∣ m) :
    d ∈ divisorsUpTo m k := by
  induction k with
  | zero => omega
  | succ k' ih =>
    unfold divisorsUpTo
    by_cases heq : m / d = k' + 1
    · have hq_dvd : k' + 1 ∣ m := by
        rw [← heq]; exact Nat.div_dvd_of_dvd hd_dvd
      have hmod : m % (k' + 1) = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
      have hdiv_back : m / (k' + 1) = d := by
        rw [← heq]; exact Nat.div_div_self hd_dvd hm_pos.ne'
      rw [if_pos hmod]
      dsimp only
      split_ifs with hqq
      · simp [← hdiv_back, hqq]
      · simp [hdiv_back]
    · have hq_le' : m / d ≤ k' := by omega
      have hmem := ih hq_le'
      dsimp only
      split_ifs <;> simp [hmem]

lemma dvd_mem_divisorsUpTo_135 (m d : ℕ) (hm_pos : 0 < m) (hm_lt : m < 18000) (hd_dvd : d ∣ m) :
    d ∈ divisorsUpTo m 135 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm_pos
  by_cases hle : d ≤ 135
  · exact mem_divisorsUpTo_of_dvd_of_le m 135 d hd_pos hle hd_dvd
  · have hq_le : m / d ≤ 135 := by
      by_contra hq_gt
      have hmul : 136 * 136 ≤ d * (m / d) := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_div_cancel' hd_dvd] at hmul
      omega
    have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hd_dvd) hd_pos
    exact div_mem_divisorsUpTo_of_dvd_of_le m 135 d hm_pos hq_pos hq_le hd_dvd

def sylowSurvives (n p : ℕ) : Bool :=
  let (a, m) := ordComplFuel 15 n p 0
  let ps := primeFactorsFast n
  let validNps := (divisorsUpTo m 135).filter fun d =>
    1 < d && d % p == 1 && ps.all (· ≤ d)
  if validNps.isEmpty then false
  else if a == 1 then !validNps.all fun d => Nat.gcd (m / d) (p - 1) == 1
  else if a == 2 then !validNps.all fun d => Nat.gcd (m / d) ((p ^ 2 - 1) * (p ^ 2 - p)) == 1
  else true

def hasThreePrimes (l : List ℕ) : Bool :=
  let m1 := l.foldl min 18000
  let m2 := l.foldl max 0
  l.any fun q => m1 < q && q < m2

def candidateSurvives (n : ℕ) : Bool :=
  let ps := primeFactorsFast n
  hasThreePrimes ps && ps.all (sylowSurvives n)

lemma foldl_min_le_init (l : List ℕ) (init : ℕ) : l.foldl min init ≤ init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min init a)) (min_le_left init a)

lemma init_le_foldl_max (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init a) (ih (max init a))

lemma foldl_min_le (l : List ℕ) (x : ℕ) (hx : x ∈ l) (init : ℕ) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    · exact le_trans (foldl_min_le_init t (min init x)) (min_le_right init x)
    · exact ih ht (min init a)

lemma le_foldl_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) (init : ℕ) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    · exact le_trans (le_max_right init x) (init_le_foldl_max t (max init x))
    · exact ih ht (max init a)

lemma hasThreePrimes_of_mem {n p q r : ℕ} (hn_pos : 0 < n) (hn_lt : n < 18000)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (hpn : p ∣ n) (hqn : q ∣ n) (hrn : r ∣ n) :
    hasThreePrimes (primeFactorsFast n) = true := by
  unfold hasThreePrimes
  rw [List.any_eq_true]
  refine ⟨q, primeFactorsFast_complete n hn_pos hn_lt q hq hqn, ?_⟩
  have h1 : (primeFactorsFast n).foldl min 18000 ≤ p :=
    foldl_min_le _ p (primeFactorsFast_complete n hn_pos hn_lt p hp hpn) 18000
  have h2 : r ≤ (primeFactorsFast n).foldl max 0 :=
    le_foldl_max _ r (primeFactorsFast_complete n hn_pos hn_lt r hr hrn) 0
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨lt_of_le_of_lt h1 hpq, lt_of_lt_of_le hqr h2⟩

lemma sylowSurvives_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hlt : Nat.card S < 18000)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card S) :
    sylowSurvives (Nat.card S) p = true := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := finite_sylow S p
  set n := Nat.card S with hn_def
  have hn_pos : 0 < n := Nat.card_pos
  have hnf : n < 2 ^ 15 := by omega
  have hspec := ordComplFuel_spec 15 n p 0 hp.one_lt hn_pos hnf
  set res := ordComplFuel 15 n p 0
  set a := res.1
  set m := res.2
  change p ^ (a - 0) * m = n ∧ 0 ≤ a ∧ ¬ p ∣ m ∧ 0 < m at hspec
  rw [Nat.sub_zero] at hspec
  rcases hspec with ⟨hmul, _, hndvd_m, hm_pos⟩
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have haz : a = 0 := by omega
    rw [haz, pow_zero, one_mul] at hmul
    rw [← hmul] at hp_dvd
    exact hndvd_m hp_dvd
  have hge2 : 2 ≤ Nat.card (Sylow p S) := two_le_card_sylow hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ a :=
    sylow_card_of_eq_pow_mul p a m hp hm_pos.ne' hndvd_m hmul.symm P
  have hidx : P.toSubgroup.index = m := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = n at hm
    rw [hP_card, ← hmul, mul_comm (p ^ a) m] at hm
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hm
  set d := Nat.card (Sylow p S)
  have hd_gt1 : 1 < d := by omega
  have hd_dvd : d ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hd_mod : d % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hm_lt : m < 18000 := by
    have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    have hm_le_n : m ≤ n := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ p ^ a * m := Nat.mul_le_mul_right m hpa_pos
        _ = n := hmul
    omega
  have hd_mem_divs : d ∈ divisorsUpTo m 135 :=
    dvd_mem_divisorsUpTo_135 m d hm_pos hm_lt hd_dvd
  have hN_ne_top : Subgroup.normalizer (P : Set S) ≠ ⊤ := by
    intro htop
    have hidx1 : (Subgroup.normalizer (P : Set S)).index = 1 :=
      Subgroup.index_eq_one.mpr htop
    have h1 : d = 1 := (Sylow.card_eq_index_normalizer P).trans hidx1
    omega
  have hn_dvd_fact : n ∣ d.factorial := by
    have h1 := card_dvd_index_factorial (Subgroup.normalizer (P : Set S)) hN_ne_top
    rwa [← Sylow.card_eq_index_normalizer P] at h1
  have hps_le : (primeFactorsFast n).all (· ≤ d) = true := by
    rw [List.all_eq_true]
    intro q hq_mem
    obtain ⟨hq_prime, hq_dvd_n⟩ := primeFactorsFast_sound n q hq_mem
    have hq_dvd_fact : q ∣ d.factorial := hq_dvd_n.trans hn_dvd_fact
    exact decide_eq_true (hq_prime.dvd_factorial.mp hq_dvd_fact)
  have hd_mem_valid : d ∈ (divisorsUpTo m 135).filter (fun d =>
      1 < d && d % p == 1 && (primeFactorsFast n).all (· ≤ d)) := by
    rw [List.mem_filter]
    refine ⟨hd_mem_divs, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨hd_gt1, hd_mod⟩, hps_le⟩
  unfold sylowSurvives
  dsimp only
  change (let validNps := (divisorsUpTo m 135).filter fun d =>
      1 < d && d % p == 1 && (primeFactorsFast n).all (· ≤ d)
    if validNps.isEmpty then false
    else if a == 1 then !validNps.all fun d => Nat.gcd (m / d) (p - 1) == 1
    else if a == 2 then !validNps.all fun d => Nat.gcd (m / d) ((p ^ 2 - 1) * (p ^ 2 - p)) == 1
    else true) = true
  have hnot_empty : ((divisorsUpTo m 135).filter fun d =>
      1 < d && d % p == 1 && (primeFactorsFast n).all (· ≤ d)).isEmpty = false := by
    cases h : ((divisorsUpTo m 135).filter fun d =>
        1 < d && d % p == 1 && (primeFactorsFast n).all (· ≤ d)) with
    | nil => rw [h] at hd_mem_valid; simp at hd_mem_valid
    | cons _ _ => rfl
  rw [if_neg (by rw [hnot_empty]; decide)]
  by_cases ha1 : a = 1
  · rw [if_pos (by simp [ha1])]
    rw [Bool.not_eq_true']
    by_contra hall
    have hhall : ((divisorsUpTo m 135).filter (fun d =>
        1 < d && d % p == 1 && (primeFactorsFast n).all (· ≤ d))).all
        (fun d => Nat.gcd (m / d) (p - 1) == 1) = true := Bool.eq_true_of_not_eq_false hall
    rw [List.all_eq_true] at hhall
    have hcop_eq := hhall d hd_mem_valid
    simp only [beq_iff_eq] at hcop_eq
    have hcop : Nat.Coprime (m / d) (p - 1) := hcop_eq
    rw [ha1, pow_one] at hP_card
    have hAut : Nat.card (MulAut P) = p - 1 := card_mulAut_of_card_prime hp hP_card
    have key := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hAut] at key
    set r := (Subgroup.centralizer (P : Set S)).relIndex (Subgroup.normalizer (P : Set S))
    have hP_comm : IsMulCommutative P.toSubgroup :=
      have : IsCyclic P.toSubgroup := isCyclic_of_prime_card hP_card
      inferInstance
    have hr_dvd_N : r ∣ Nat.card (Subgroup.normalizer (P : Set S)) := Subgroup.relIndex_dvd_card _ _
    have hN_card : Nat.card (Subgroup.normalizer (P : Set S)) = p * (m / d) := by
      have hm_n := (Subgroup.normalizer (P : Set S)).index_mul_card
      rw [← hn_def, ← Sylow.card_eq_index_normalizer P, ← hmul, ha1, pow_one] at hm_n
      have hd_dvd_mul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      rw [← hd_dvd_mul] at hm_n
      have h1 : d * Nat.card (Subgroup.normalizer (P : Set S)) = d * (p * (m / d)) := by
        calc d * Nat.card (Subgroup.normalizer (P : Set S)) = p * (d * (m / d)) := hm_n
          _ = d * (p * (m / d)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hr_dvd_idx : r ∣ P.toSubgroup.index :=
      (Subgroup.relIndex_dvd_of_le_left _ P.le_centralizer).trans
        (Subgroup.relIndex_dvd_index_of_le P.le_normalizer)
    have hp_ndvd_r : ¬ p ∣ r := fun hd => P.not_dvd_index (hd.trans hr_dvd_idx)
    have hr_dvd_md : r ∣ m / d := by
      rw [hN_card] at hr_dvd_N
      exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_r).symm.dvd_of_dvd_mul_left hr_dvd_N
    have hgcd : r ∣ Nat.gcd (m / d) (p - 1) := Nat.dvd_gcd hr_dvd_md key
    rw [hcop.gcd_eq_one] at hgcd
    have hr_eq1 : r = 1 := Nat.dvd_one.mp hgcd
    have hNP_le_CP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) :=
      Subgroup.relIndex_eq_one.mp hr_eq1
    exact not_simple_of_normalizer_le_centralizer hnc hp P (by rw [hP_card]; exact hp.one_lt) hNP_le_CP
  · rw [if_neg (by simp [ha1])]
    by_cases ha2 : a = 2
    · rw [if_pos (by simp [ha2])]
      rw [Bool.not_eq_true']
      by_contra hall
      have hhall : ((divisorsUpTo m 135).filter (fun d =>
          1 < d && d % p == 1 && (primeFactorsFast n).all (· ≤ d))).all
          (fun d => Nat.gcd (m / d) ((p ^ 2 - 1) * (p ^ 2 - p)) == 1) = true :=
        Bool.eq_true_of_not_eq_false hall
      rw [List.all_eq_true] at hhall
      have hcop_eq := hhall d hd_mem_valid
      simp only [beq_iff_eq] at hcop_eq
      have hcop : Nat.Coprime (m / d) ((p ^ 2 - 1) * (p ^ 2 - p)) := hcop_eq
      rw [ha2] at hP_card
      have hAut : Nat.card (MulAut P) ∣ (p ^ 2 - 1) * (p ^ 2 - p) :=
        card_mulAut_dvd_of_card_prime_sq hp hP_card
      have key := (Subgroup.card_dvd_of_injective _
        (QuotientGroup.kerLift_injective P.normalizerMonoidHom)).trans hAut
      rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex] at key
      set r := (Subgroup.centralizer (P : Set S)).relIndex (Subgroup.normalizer (P : Set S))
      have hP_comm : IsMulCommutative P.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hP_card
      have hr_dvd_N : r ∣ Nat.card (Subgroup.normalizer (P : Set S)) := Subgroup.relIndex_dvd_card _ _
      have hN_card : Nat.card (Subgroup.normalizer (P : Set S)) = p ^ 2 * (m / d) := by
        have hm_n := (Subgroup.normalizer (P : Set S)).index_mul_card
        rw [← hn_def, ← Sylow.card_eq_index_normalizer P, ← hmul, ha2] at hm_n
        have hd_dvd_mul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
        rw [← hd_dvd_mul] at hm_n
        have h1 : d * Nat.card (Subgroup.normalizer (P : Set S)) = d * (p ^ 2 * (m / d)) := by
          calc d * Nat.card (Subgroup.normalizer (P : Set S)) = p ^ 2 * (d * (m / d)) := hm_n
            _ = d * (p ^ 2 * (m / d)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega) h1
      have hr_dvd_idx : r ∣ P.toSubgroup.index :=
        (Subgroup.relIndex_dvd_of_le_left _ P.le_centralizer).trans
          (Subgroup.relIndex_dvd_index_of_le P.le_normalizer)
      have hp_ndvd_r : ¬ p ∣ r := fun hd => P.not_dvd_index (hd.trans hr_dvd_idx)
      have hp2_cop_r : Nat.Coprime r (p ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr hp_ndvd_r).symm).pow_right 2
      have hr_dvd_md : r ∣ m / d := by
        rw [hN_card] at hr_dvd_N
        exact hp2_cop_r.dvd_of_dvd_mul_left hr_dvd_N
      have hgcd : r ∣ Nat.gcd (m / d) ((p ^ 2 - 1) * (p ^ 2 - p)) := Nat.dvd_gcd hr_dvd_md key
      rw [hcop.gcd_eq_one] at hgcd
      have hr_eq1 : r = 1 := Nat.dvd_one.mp hgcd
      have hNP_le_CP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) :=
        Subgroup.relIndex_eq_one.mp hr_eq1
      have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hp.one_lt]
      exact not_simple_of_normalizer_le_centralizer hnc hp P (by rw [hP_card]; exact hp2_gt1) hNP_le_CP
    · rw [if_neg (by simp [ha2])]

lemma candidateSurvives_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hlt : Nat.card S < 18000)
    (hex3 : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) :
    candidateSurvives (Nat.card S) = true := by
  rcases hex3 with ⟨p, q, r, hp, hq, hr, hpq, hqr, hpn, hqn, hrn⟩
  unfold candidateSurvives
  rw [Bool.and_eq_true]
  refine ⟨hasThreePrimes_of_mem Nat.card_pos hlt hp hq hr hpq hqr hpn hqn hrn, ?_⟩
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨hs_prime, hs_dvd⟩ := primeFactorsFast_sound (Nat.card S) s hs
  exact sylowSurvives_of_simple hnc hlt hs_prime hs_dvd

/-- Helper: every divisor `d > 1` of `567` congruent to `1 mod 5` is `21` or `81`. -/
lemma dvd_567_mod_5 {d : ℕ} (hd1 : 1 < d) (hdvd : d ∣ 567) (hmod : d % 5 = 1) :
    d = 21 ∨ d = 81 := by
  have hd_pos : 0 < d := by omega
  have hmem : d ∈ divisorsUpTo 567 23 := by
    by_cases hle : d ≤ 23
    · exact mem_divisorsUpTo_of_dvd_of_le 567 23 d hd_pos hle hdvd
    · have hq_le : 567 / d ≤ 23 := by
        by_contra hq_gt
        have hmul : 24 * 24 ≤ d * (567 / d) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hdvd] at hmul
        omega
      have hq_pos : 0 < 567 / d := Nat.div_pos (Nat.le_of_dvd (by decide) hdvd) hd_pos
      exact div_mem_divisorsUpTo_of_dvd_of_le 567 23 d (by decide) hq_pos hq_le hdvd
  have hcheck : (divisorsUpTo 567 23).all
      (fun x => if x % 5 == 1 then (x == 1 || x == 21 || x == 81) else true) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck d hmem
  rw [if_pos (beq_iff_eq.mpr hmod)] at h1
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with (h1 | h21) | h81
  · omega
  · exact Or.inl h21
  · exact Or.inr h81

/-- Rule out the unique surviving order `14175 = 3 ^ 4 * 5 ^ 2 * 7`. -/
lemma not_simple_card_14175 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 14175) : False := by
  classical
  have hp5 : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  let _ : Finite (Sylow 5 S) := finite_sylow S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := two_le_card_sylow hnc (by decide) (by omega)
  have hP_card : ∀ P : Sylow 5 S, Nat.card P = 25 := fun P =>
    sylow_card_of_eq_pow_mul 5 2 567 (by decide) (by decide) (by decide) hcard P
  let P0 : Sylow 5 S := Classical.arbitrary _
  have hidx : P0.toSubgroup.index = 567 := by
    have hm := P0.toSubgroup.index_mul_card
    change P0.toSubgroup.index * Nat.card P0 = Nat.card S at hm
    rw [hP_card P0, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 567 := hidx ▸ Sylow.card_dvd_index P0
  have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have hn5_cases : Nat.card (Sylow 5 S) = 21 ∨ Nat.card (Sylow 5 S) = 81 :=
    dvd_567_mod_5 h5_ge2 hdvd hmod
  -- Step 1: Rule out `n_5 = 81` by Burnside transfer
  have hn5_21 : Nat.card (Sylow 5 S) = 21 := by
    rcases hn5_cases with h21 | h81
    · exact h21
    · exfalso
      let N0 := Subgroup.normalizer (P0 : Set S)
      have hN0_idx : N0.index = 81 := (Sylow.card_eq_index_normalizer P0).symm.trans h81
      have hN0_card : Nat.card N0 = 175 := by
        have hm := N0.index_mul_card; rw [hN0_idx, hcard] at hm; omega
      have hP0_comm : IsMulCommutative P0.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP_card P0)
      have hAut : Nat.card (MulAut P0) ∣ 480 :=
        card_mulAut_dvd_of_card_prime_sq (G := P0) (p := 5) (by decide) (hP_card P0)
      have key := (Subgroup.card_dvd_of_injective _
        (QuotientGroup.kerLift_injective P0.normalizerMonoidHom)).trans hAut
      rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex] at key
      set r := (Subgroup.centralizer (P0 : Set S)).relIndex N0
      have hr_dvd_N0 : r ∣ 175 := hN0_card ▸ Subgroup.relIndex_dvd_card _ _
      have hr_dvd_idx : r ∣ 567 := hidx ▸
        (Subgroup.relIndex_dvd_of_le_left _ P0.le_centralizer).trans
          (Subgroup.relIndex_dvd_index_of_le P0.le_normalizer)
      have hr_dvd_7 : r ∣ 7 := (by decide : Nat.gcd 175 567 = 7) ▸ Nat.dvd_gcd hr_dvd_N0 hr_dvd_idx
      have hr_eq1 : r = 1 := Nat.dvd_one.mp
        ((by decide : Nat.gcd 7 480 = 1) ▸ Nat.dvd_gcd hr_dvd_7 key)
      exact not_simple_of_normalizer_le_centralizer hnc (by decide) P0
        (by rw [hP_card P0]; decide) (Subgroup.relIndex_eq_one.mp hr_eq1)
  -- Step 2: Distinct Sylow 5-subgroups intersect trivially
  have hdisj : ∀ P₁ P₂ : Sylow 5 S, P₁ ≠ P₂ →
      ∀ x : S, x ∈ P₁.toSubgroup → x ∈ P₂.toSubgroup → x = 1 := by
    intro P₁ P₂ hne x hx1 hx2
    by_contra hx_ne1
    let C := Subgroup.centralizer ({x} : Set S)
    have hP1_comm : IsMulCommutative P₁.toSubgroup :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP_card P₁)
    have hP2_comm : IsMulCommutative P₂.toSubgroup :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP_card P₂)
    have hP1_le_C : P₁.toSubgroup ≤ C := fun y hy z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact congrArg Subtype.val (hP1_comm.is_comm.comm ⟨x, hx1⟩ ⟨y, hy⟩)
    have hP2_le_C : P₂.toSubgroup ≤ C := fun y hy z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact congrArg Subtype.val (hP2_comm.is_comm.comm ⟨x, hx2⟩ ⟨y, hy⟩)
    have h25_dvd_C : 25 ∣ Nat.card C :=
      (hP_card P₁) ▸ Subgroup.card_dvd_of_le hP1_le_C
    have hC_dvd_S : Nat.card C ∣ 14175 := hcard ▸ C.card_subgroup_dvd_card
    have hC_pos : 0 < Nat.card C := Nat.card_pos
    have h125_ndvd_C : ¬ 125 ∣ Nat.card C := fun hd =>
      (by decide : ¬ 125 ∣ 14175) (hd.trans hC_dvd_S)
    have hfact5 : (Nat.card C).factorization 5 = 2 := by
      have hge2 : 2 ≤ (Nat.card C).factorization 5 :=
        (hp5.pow_dvd_iff_le_factorization hC_pos.ne').mp (by simpa using h25_dvd_C)
      have hlt3 : ¬ 3 ≤ (Nat.card C).factorization 5 := by
        intro h3
        exact h125_ndvd_C ((hp5.pow_dvd_iff_le_factorization hC_pos.ne').mpr h3)
      omega
    let _ : Finite (Sylow 5 C) := finite_sylow C 5
    let Q₁_sub : Subgroup C := P₁.toSubgroup.subgroupOf C
    let Q₂_sub : Subgroup C := P₂.toSubgroup.subgroupOf C
    have hQ1_card : Nat.card Q₁_sub = 25 := by
      have he : Q₁_sub ≃ P₁.toSubgroup :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hP1_le_C z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Nat.card_congr he).trans (hP_card P₁)
    have hQ2_card : Nat.card Q₂_sub = 25 := by
      have he : Q₂_sub ≃ P₂.toSubgroup :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hP2_le_C z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Nat.card_congr he).trans (hP_card P₂)
    have sylow_of_sub_25 : ∀ (Q_sub : Subgroup C), Nat.card Q_sub = 25 →
        ∀ {H : Subgroup C}, IsPGroup 5 H → Q_sub ≤ H → H = Q_sub := by
      intro Q_sub hQ_card H hH hle
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
      have hdvd_C : Nat.card H ∣ Nat.card C := H.card_subgroup_dvd_card
      have hndvd125 : ¬ 125 ∣ Nat.card H := fun hd => h125_ndvd_C (hd.trans hdvd_C)
      have hk_le : k ≤ 2 := by
        by_contra hk3
        exact hndvd125 (hk ▸ (show 125 = 5 ^ 3 by decide) ▸ Nat.pow_dvd_pow 5 (by omega))
      have hH_le25 : Nat.card H ≤ 25 := by rw [hk]; exact Nat.pow_le_pow_right (by decide) hk_le
      let _ : Fintype Q_sub := Fintype.ofFinite _
      let _ : Fintype H := Fintype.ofFinite _
      let inc (z : Q_sub) : H := ⟨z.1, hle z.2⟩
      have hinj : Function.Injective inc := fun a b hab =>
        Subtype.ext (congrArg (Subtype.val : H → C) hab)
      have h25_le_H : 25 ≤ Nat.card H := by
        rw [← hQ_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective inc hinj
      have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
        ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hQ_card]; omega⟩
      apply le_antisymm _ hle
      intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
      have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2
    let Q₁ : Sylow 5 C :=
      { toSubgroup := Q₁_sub
        isPGroup' := IsPGroup.of_card (p := 5) (n := 2) (by rw [hQ1_card]; decide)
        is_maximal' := fun hH hle => sylow_of_sub_25 Q₁_sub hQ1_card hH hle }
    let Q₂ : Sylow 5 C :=
      { toSubgroup := Q₂_sub
        isPGroup' := IsPGroup.of_card (p := 5) (n := 2) (by rw [hQ2_card]; decide)
        is_maximal' := fun hH hle => sylow_of_sub_25 Q₂_sub hQ2_card hH hle }
    have hQ12_ne : Q₁ ≠ Q₂ := by
      intro heq
      apply hne; apply Sylow.ext; ext y
      have h_sub : Q₁_sub = Q₂_sub := congrArg Sylow.toSubgroup heq
      have heqv : ∀ P : Sylow 5 S, P.toSubgroup ≤ C →
          (y ∈ P.toSubgroup ↔ ∃ h : y ∈ C, (⟨y, h⟩ : C) ∈ P.toSubgroup.subgroupOf C) :=
        fun P hPC => ⟨fun hy => ⟨hPC hy, hy⟩, fun ⟨_, hy⟩ => hy⟩
      rw [heqv P₁ hP1_le_C, heqv P₂ hP2_le_C]
      change (∃ h : y ∈ C, (⟨y, h⟩ : C) ∈ Q₁_sub) ↔ ∃ h : y ∈ C, (⟨y, h⟩ : C) ∈ Q₂_sub
      rw [h_sub]
    have : Nontrivial (Sylow 5 C) := ⟨⟨Q₁, Q₂, hQ12_ne⟩⟩
    have hc_gt1 : 1 < Nat.card (Sylow 5 C) := Finite.one_lt_card
    have hQ1_idx_dvd : Q₁.toSubgroup.index ∣ 567 := by
      have hm := Q₁.toSubgroup.index_mul_card
      change Q₁.toSubgroup.index * Nat.card Q₁_sub = Nat.card C at hm
      rw [hQ1_card] at hm
      obtain ⟨k, hk⟩ := hC_dvd_S
      have h1 : 25 * (Q₁.toSubgroup.index * k) = 25 * 567 := by
        calc 25 * (Q₁.toSubgroup.index * k) = (Q₁.toSubgroup.index * 25) * k := by ring
          _ = Nat.card C * k := by rw [hm]
          _ = 14175 := hk.symm
          _ = 25 * 567 := by decide
      exact ⟨k, (Nat.eq_of_mul_eq_mul_left (by decide) h1).symm⟩
    have hc_dvd_567 : Nat.card (Sylow 5 C) ∣ 567 :=
      (Sylow.card_dvd_index Q₁).trans hQ1_idx_dvd
    have hc_mod : Nat.card (Sylow 5 C) % 5 = 1 := card_sylow_modEq_one 5 C
    have hc_cases : Nat.card (Sylow 5 C) = 21 ∨ Nat.card (Sylow 5 C) = 81 :=
      dvd_567_mod_5 hc_gt1 hc_dvd_567 hc_mod
    have hC_ne_top : C ≠ ⊤ := by
      intro htop
      have hx_cent : x ∈ Subgroup.center S := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hg : g ∈ C := htop ▸ Subgroup.mem_top g
        exact (hg x (Set.mem_singleton x)).symm
      have hcent_ne_bot : Subgroup.center S ≠ ⊥ := by
        intro hbot; rw [hbot] at hx_cent; exact hx_ne1 hx_cent
      have hcent_top : Subgroup.center S = ⊤ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
          hcent_ne_bot
      apply hnc; refine ⟨⟨fun a b => ?_⟩⟩
      exact Subgroup.mem_center_iff.mp (hcent_top ▸ Subgroup.mem_top b) a
    rcases hc_cases with hc21 | hc81
    · -- `c = 21`: every `P : Sylow 5 S` lies in `C`, so `normalClosure P0 = ⊤ ≤ C`!
      let mapSylow (Q : Sylow 5 C) : Sylow 5 S :=
        { toSubgroup := Q.toSubgroup.map C.subtype
          isPGroup' := by
            have hQc : Nat.card Q = 25 := by rw [Q.card_eq_multiplicity, hfact5]; decide
            have hmc : Nat.card (Q.toSubgroup.map C.subtype) = 25 := by
              have he := Subgroup.equivMapOfInjective Q.toSubgroup C.subtype C.subtype_injective
              exact (Nat.card_congr he.toEquiv.symm).trans hQc
            exact IsPGroup.of_card (p := 5) (n := 2) (by rw [hmc]; decide)
          is_maximal' := fun {H} hH hle => by
            have hQc : Nat.card Q = 25 := by rw [Q.card_eq_multiplicity, hfact5]; decide
            have hmc : Nat.card (Q.toSubgroup.map C.subtype) = 25 := by
              have he := Subgroup.equivMapOfInjective Q.toSubgroup C.subtype C.subtype_injective
              exact (Nat.card_congr he.toEquiv.symm).trans hQc
            obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
            have hdvd_S : Nat.card H ∣ 14175 := hcard ▸ H.card_subgroup_dvd_card
            have hndvd125 : ¬ 125 ∣ Nat.card H := fun hd =>
              (by decide : ¬ 125 ∣ 14175) (hd.trans hdvd_S)
            have hk_le : k ≤ 2 := by
              by_contra hk3
              have : 125 ∣ Nat.card H := hk ▸ (show 125 = 5 ^ 3 by decide) ▸ Nat.pow_dvd_pow 5 (by omega)
              exact hndvd125 this
            have hH_le25 : Nat.card H ≤ 25 := by rw [hk]; exact Nat.pow_le_pow_right (by decide) hk_le
            let _ : Fintype (Q.toSubgroup.map C.subtype) := Fintype.ofFinite _
            let _ : Fintype H := Fintype.ofFinite _
            let inc (z : Q.toSubgroup.map C.subtype) : H := ⟨z.1, hle z.2⟩
            have hinj : Function.Injective inc := fun a b hab =>
              Subtype.ext (congrArg (Subtype.val : H → S) hab)
            have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
              ⟨hinj, by
                have hle_c : Nat.card (Q.toSubgroup.map C.subtype) ≤ Nat.card H := by
                  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
                  exact Fintype.card_le_of_injective inc hinj
                rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hmc]
                omega⟩
            apply le_antisymm _ hle
            intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
            have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2 }
      have hmap_inj : Function.Injective mapSylow := fun Q₁ Q₂ h => by
        apply Sylow.ext
        have h1 : Q₁.toSubgroup.map C.subtype = Q₂.toSubgroup.map C.subtype :=
          congrArg Sylow.toSubgroup h
        exact Subgroup.map_injective C.subtype_injective h1
      let _ : Fintype (Sylow 5 C) := Fintype.ofFinite _
      let _ : Fintype (Sylow 5 S) := Fintype.ofFinite _
      have hmap_bij : Function.Bijective mapSylow :=
        (Fintype.bijective_iff_injective_and_card mapSylow).mpr
          ⟨hmap_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc21, hn5_21]⟩
      have hall_le_C : ∀ P : Sylow 5 S, P.toSubgroup ≤ C := fun P => by
        obtain ⟨Q, hQ⟩ := hmap_bij.2 P
        rw [← hQ]
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      let M : Subgroup S := Subgroup.closure (⋃ g : S, ((g • P0).toSubgroup : Set S))
      have hM_le_C : M ≤ C := by
        rw [Subgroup.closure_le]
        exact Set.iUnion_subset fun g => hall_le_C (g • P0)
      have hM_ne_bot : M ≠ ⊥ := by
        intro hbot
        have hP0_le : P0.toSubgroup ≤ M := by
          intro y hy
          apply Subgroup.subset_closure
          rw [Set.mem_iUnion]
          exact ⟨1, by rw [one_smul]; exact hy⟩
        rw [hbot] at hP0_le
        have hP0_le1 : Nat.card P0.toSubgroup ≤ 1 := by
          have := Subgroup.card_dvd_of_le hP0_le
          rw [Subgroup.card_bot] at this
          exact Nat.le_of_dvd (by decide) this
        rw [hP_card P0] at hP0_le1; omega
      have hM_norm : M.Normal := by
        refine ⟨fun y hy g => ?_⟩
        induction hy using Subgroup.closure_induction with
        | mem z hz =>
          rw [Set.mem_iUnion] at hz
          obtain ⟨h, hh⟩ := hz
          apply Subgroup.subset_closure
          rw [Set.mem_iUnion]
          refine ⟨g * h, ?_⟩
          rw [mul_smul]
          have hconj_mem : (MulAut.conj g) z ∈ (g • (h • P0)).toSubgroup := by
            change (MulAut.conj g) z ∈ Subgroup.map (MulAut.conj g).toMonoidHom (h • P0).toSubgroup
            exact Subgroup.mem_map_of_mem _ hh
          exact hconj_mem
        | one => simpa using M.one_mem
        | mul a b _ _ ha hb =>
          have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [this]; exact M.mul_mem ha hb
        | inv a _ ha =>
          have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [this]; exact M.inv_mem ha
      have hM_top : M = ⊤ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal M hM_norm).resolve_left hM_ne_bot
      rw [hM_top] at hM_le_C
      exact hC_ne_top (top_unique hM_le_C)
    · -- `c = 81`: `81 * 25 = 2025 ∣ Nat.card C`, so `C.index ∣ 7`, contradicting `14175 ∣ 7!`
      have h81_dvd_idx : 81 ∣ Q₁.toSubgroup.index := hc81 ▸ Sylow.card_dvd_index Q₁
      have h2025_dvd_C : 2025 ∣ Nat.card C := by
        have hm := Q₁.toSubgroup.index_mul_card
        change Q₁.toSubgroup.index * Nat.card Q₁_sub = Nat.card C at hm
        rw [hQ1_card] at hm
        obtain ⟨t, ht⟩ := h81_dvd_idx
        exact ⟨t, by rw [← hm, ht]; ring⟩
      have hidx_dvd7 : C.index ∣ 7 := by
        obtain ⟨t, ht⟩ := h2025_dvd_C
        have hm := C.index_mul_card
        rw [ht, hcard] at hm
        have h1 : 2025 * (C.index * t) = 2025 * 7 := by
          calc 2025 * (C.index * t) = C.index * (2025 * t) := by ring
            _ = 14175 := hm
            _ = 2025 * 7 := by decide
        exact ⟨t, (Nat.eq_of_mul_eq_mul_left (by decide) h1).symm⟩
      have hidx_ne1 : C.index ≠ 1 := fun h1 => hC_ne_top (Subgroup.index_eq_one.mp h1)
      have hidx_le7 : C.index ≤ 7 := Nat.le_of_dvd (by decide) hidx_dvd7
      have hidx7 : C.index = 7 := by
        set ci := C.index
        interval_cases ci <;> omega
      have hdvd_fact := card_dvd_index_factorial C hC_ne_top
      rw [hcard, hidx7] at hdvd_fact
      revert hdvd_fact; decide
  -- Step 3: `P0` acts freely on `Sylow 5 S \ {P0}`, giving `26 ≤ 21`!
  have : Nontrivial (Sylow 5 S) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P1, hP1_ne⟩ := exists_ne P0
  let orb (u : P0.toSubgroup) : Sylow 5 S := u.1 • P1
  have horb_inj : Function.Injective orb := by
    intro u₁ u₂ hu
    change u₁.1 • P1 = u₂.1 • P1 at hu
    have hfix : (u₂⁻¹ * u₁).1 • P1 = P1 := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hu, inv_smul_smul]
    have hnorm : (u₂⁻¹ * u₁).1 ∈ Subgroup.normalizer (P1 : Set S) := by
      rw [← Sylow.smul_eq_iff_mem_normalizer]
      exact hfix
    have hmem_P1 : (u₂⁻¹ * u₁).1 ∈ P1.toSubgroup := by
      let N1 := Subgroup.normalizer (P1 : Set S)
      have hN1_card : Nat.card N1 = 675 := by
        have hN1_idx : N1.index = 21 := (Sylow.card_eq_index_normalizer P1).symm.trans hn5_21
        have hm := N1.index_mul_card; rw [hN1_idx, hcard] at hm; omega
      let P1_sub : Subgroup N1 := P1.toSubgroup.subgroupOf N1
      have hP1_sub_card : Nat.card P1_sub = 25 := by
        have he : P1_sub ≃ P1.toSubgroup :=
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun z => ⟨⟨z.1, P1.le_normalizer z.2⟩, z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (Nat.card_congr he).trans (hP_card P1)
      have hP1_sub_norm : P1_sub.Normal :=
        { conj_mem := fun ⟨y, _⟩ hy ⟨g, hg⟩ => (hg y).mp hy }
      let P1_sylow : Sylow 5 N1 :=
        { toSubgroup := P1_sub
          isPGroup' := IsPGroup.of_card (p := 5) (n := 2) (by rw [hP1_sub_card]; decide)
          is_maximal' := fun {H} hH hle => by
            obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
            have hdvd_N1 : Nat.card H ∣ 675 := hN1_card ▸ H.card_subgroup_dvd_card
            have hndvd125 : ¬ 125 ∣ Nat.card H := fun hd =>
              (by decide : ¬ 125 ∣ 675) (hd.trans hdvd_N1)
            have hk_le : k ≤ 2 := by
              by_contra hk3
              exact hndvd125 (hk ▸ (show 125 = 5 ^ 3 by decide) ▸ Nat.pow_dvd_pow 5 (by omega))
            have hH_le25 : Nat.card H ≤ 25 := by rw [hk]; exact Nat.pow_le_pow_right (by decide) hk_le
            let _ : Fintype P1_sub := Fintype.ofFinite _
            let _ : Fintype H := Fintype.ofFinite _
            let inc (z : P1_sub) : H := ⟨z.1, hle z.2⟩
            have hinj : Function.Injective inc := fun a b hab =>
              Subtype.ext (congrArg (Subtype.val : H → N1) hab)
            have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
              ⟨hinj, by
                have hle_c : Nat.card P1_sub ≤ Nat.card H := by
                  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
                  exact Fintype.card_le_of_injective inc hinj
                rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hP1_sub_card]
                omega⟩
            apply le_antisymm _ hle
            intro y hy; obtain ⟨z, hz⟩ := hbij.2 ⟨y, hy⟩
            have hzy : z.1 = y := congrArg Subtype.val hz; rw [← hzy]; exact z.2 }
      let Z : Subgroup N1 := Subgroup.zpowers ⟨(u₂⁻¹ * u₁).1, hnorm⟩
      have hZ_pg : IsPGroup 5 Z := by
        rw [IsPGroup.iff_card]
        have hord_dvd : orderOf (u₂⁻¹ * u₁) ∣ 25 := hP_card P0 ▸ orderOf_dvd_natCard (u₂⁻¹ * u₁)
        have hord_eq : orderOf (⟨(u₂⁻¹ * u₁).1, hnorm⟩ : N1) = orderOf (u₂⁻¹ * u₁) :=
          (Subgroup.orderOf_coe (⟨(u₂⁻¹ * u₁).1, hnorm⟩ : N1)).symm.trans
            (Subgroup.orderOf_coe (u₂⁻¹ * u₁))
        rw [Nat.card_zpowers, hord_eq]
        have hord_dvd2 : orderOf (u₂⁻¹ * u₁) ∣ 5 ^ 2 := by
          rw [show (5 : ℕ) ^ 2 = 25 by decide]
          exact hord_dvd
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hord_dvd2
        exact ⟨k, hk⟩
      obtain ⟨Q, hZ_le_Q⟩ := hZ_pg.exists_le_sylow
      have hQ_eq : Q = P1_sylow := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N1 P1_sylow Q
        rw [Sylow.smul_eq_iff_mem_normalizer]
        change g ∈ Subgroup.normalizer (P1_sub : Set N1)
        rw [Subgroup.normalizer_eq_top_iff.mpr hP1_sub_norm]
        exact Subgroup.mem_top g
      have hmem : (⟨(u₂⁻¹ * u₁).1, hnorm⟩ : N1) ∈ P1_sylow.toSubgroup := by
        rw [← hQ_eq]; exact hZ_le_Q (Subgroup.mem_zpowers _)
      exact hmem
    have h1 : (u₂⁻¹ * u₁).1 = 1 := hdisj P0 P1 hP1_ne.symm _ (u₂⁻¹ * u₁).2 hmem_P1
    have h2 : u₂⁻¹ * u₁ = 1 := Subtype.ext h1
    exact (inv_mul_eq_one.mp h2).symm
  let _ : Fintype P0.toSubgroup := Fintype.ofFinite _
  let _ : Fintype (Sylow 5 S) := Fintype.ofFinite _
  let emb : Option P0.toSubgroup → Sylow 5 S := fun o =>
    match o with
    | none => P0
    | some u => orb u
  have hemb_inj : Function.Injective emb := by
    rintro (⟨⟩ | u₁) (⟨⟩ | u₂) h
    · rfl
    · exfalso; change P0 = u₂.1 • P1 at h
      have hP0_fix : u₂.1⁻¹ • P0 = P0 :=
        (Sylow.smul_eq_iff_mem_normalizer).mpr (P0.le_normalizer (P0.toSubgroup.inv_mem u₂.2))
      have : P1 = P0 := by
        calc P1 = u₂.1⁻¹ • (u₂.1 • P1) := (inv_smul_smul _ _).symm
          _ = u₂.1⁻¹ • P0 := by rw [← h]
          _ = P0 := hP0_fix
      exact hP1_ne this
    · exfalso; change u₁.1 • P1 = P0 at h
      have hP0_fix : u₁.1⁻¹ • P0 = P0 :=
        (Sylow.smul_eq_iff_mem_normalizer).mpr (P0.le_normalizer (P0.toSubgroup.inv_mem u₁.2))
      have : P1 = P0 := by
        calc P1 = u₁.1⁻¹ • (u₁.1 • P1) := (inv_smul_smul _ _).symm
          _ = u₁.1⁻¹ • P0 := by rw [h]
          _ = P0 := hP0_fix
      exact hP1_ne this
    · exact congrArg some (horb_inj h)
  have hc_le := Fintype.card_le_of_injective emb hemb_inj
  rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    hP_card P0, hn5_21] at hc_le
  omega

lemma filter_m5 : ∀ j : Fin 32,
    candidateSurvives (125 * (2 * (j.val + 40) + 1)) = false := by
  decide

lemma filter_m3_a : ∀ j : Fin 50,
    candidateSurvives (27 * (2 * (j.val + 185) + 1)) = true →
    27 * (2 * (j.val + 185) + 1) = 14175 := by
  decide

lemma filter_m3_b : ∀ j : Fin 50,
    candidateSurvives (27 * (2 * (j.val + 235) + 1)) = true →
    27 * (2 * (j.val + 235) + 1) = 14175 := by
  decide

lemma filter_m3_c : ∀ j : Fin 48,
    candidateSurvives (27 * (2 * (j.val + 285) + 1)) = true →
    27 * (2 * (j.val + 285) + 1) = 14175 := by
  decide

lemma filter_m3 : ∀ j : Fin 148,
    candidateSurvives (27 * (2 * (j.val + 185) + 1)) = true →
    27 * (2 * (j.val + 185) + 1) = 14175 := by
  intro j h
  by_cases h1 : j.val < 50
  · exact filter_m3_a ⟨j.val, h1⟩ h
  · by_cases h2 : j.val < 100
    · have h' := filter_m3_b ⟨j.val - 50, by omega⟩
      rw [show (j.val - 50) + 235 = j.val + 185 by omega] at h'
      exact h' h
    · have h' := filter_m3_c ⟨j.val - 100, by omega⟩
      rw [show (j.val - 100) + 285 = j.val + 185 by omega] at h'
      exact h' h

theorem not_odd_simple_10k_18k (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S))
    (hcube : ((Nat.card S).minFac) ^ 3 ∣ Nat.card S)
    (hge : 10000 ≤ Nat.card S) (hlt : Nat.card S < 18000)
    (hex3 : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) :
    False := by
  set n := Nat.card S with hn_def
  set p0 := n.minFac with hp0_def
  have hgt1 : 1 < n := by omega
  have hp0 : p0.Prime := Nat.minFac_prime hgt1.ne'
  have hp0_dvd : p0 ∣ n := Nat.minFac_dvd n
  have hp0_ne2 : p0 ≠ 2 := by
    intro h2; rw [h2] at hp0_dvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp0_dvd)
  have hp0_ge3 : 3 ≤ p0 := by have := hp0.two_le; omega
  have hp0_3_or_5 : p0 = 3 ∨ p0 = 5 := by
    by_contra hneither
    have hp0_ne4 : p0 ≠ 4 := fun h => by rw [h] at hp0; revert hp0; decide
    have hp0_ne6 : p0 ≠ 6 := fun h => by rw [h] at hp0; revert hp0; decide
    have hp0_ge7 : 7 ≤ p0 := by omega
    rcases hex3 with ⟨p, q, r, hp, hq, hr, hpq, hqr, hpn, hqn, hrn⟩
    have hp0_le_p : p0 ≤ p := hp0_def ▸ Nat.minFac_le_of_dvd hp.two_le hpn
    have hq_ge8 : 8 ≤ q := by omega
    have hq_ge11 : 11 ≤ q := by
      have hq8 : q ≠ 8 := fun h => by rw [h] at hq; revert hq; decide
      have hq9 : q ≠ 9 := fun h => by rw [h] at hq; revert hq; decide
      have hq10 : q ≠ 10 := fun h => by rw [h] at hq; revert hq; decide
      omega
    have hr_ge13 : 13 ≤ r := by
      have hr12 : r ≠ 12 := fun h => by rw [h] at hr; revert hr; decide
      omega
    have hp0_ne_q : p0 ≠ q := by omega
    have hp0_ne_r : p0 ≠ r := by omega
    have hq_ne_r : q ≠ r := by omega
    have hcop1 : Nat.Coprime (p0 ^ 3) q :=
      (hp0.coprime_iff_not_dvd.mpr fun hd => hp0_ne_q ((hq.eq_one_or_self_of_dvd p0 hd).resolve_left hp0.ne_one)).pow_left 3
    have hcop2 : Nat.Coprime (p0 ^ 3 * q) r :=
      Nat.Coprime.mul_left
        ((hp0.coprime_iff_not_dvd.mpr fun hd => hp0_ne_r ((hr.eq_one_or_self_of_dvd p0 hd).resolve_left hp0.ne_one)).pow_left 3)
        (hq.coprime_iff_not_dvd.mpr fun hd => hq_ne_r ((hr.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one))
    have hdvd_prod : p0 ^ 3 * q * r ∣ n :=
      hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd hcube hqn) hrn
    have hle_prod : p0 ^ 3 * q * r ≤ n := Nat.le_of_dvd (by omega) hdvd_prod
    have h343 : 343 ≤ p0 ^ 3 :=
      (by decide : 343 = 7 ^ 3) ▸ Nat.pow_le_pow_left hp0_ge7 3
    have hlow1 : 343 * 11 ≤ p0 ^ 3 * q := Nat.mul_le_mul h343 hq_ge11
    have hlow : 343 * 11 * 13 ≤ p0 ^ 3 * q * r := Nat.mul_le_mul hlow1 hr_ge13
    omega
  have hsurv : candidateSurvives n = true := candidateSurvives_of_simple hnc hlt hex3
  rcases hp0_3_or_5 with hp03 | hp05
  · rw [hp03] at hcube
    obtain ⟨m, hm⟩ := hcube
    change n = 27 * m at hm
    have hm_odd : Odd m := by
      by_contra hev
      have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
      have h2n : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2m 27
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    obtain ⟨k, hk⟩ := hm_odd
    have hk_ge : 185 ≤ k := by omega
    have hk_lt : k < 185 + 148 := by omega
    let j : Fin 148 := ⟨k - 185, by omega⟩
    have hn_eq : n = 27 * (2 * (j.val + 185) + 1) := by
      dsimp [j]; rw [Nat.sub_add_cancel hk_ge]; omega
    have hn14175 : n = 14175 := by
      rw [hn_eq] at hsurv ⊢
      exact filter_m3 j hsurv
    exact not_simple_card_14175 hnc hn14175
  · rw [hp05] at hcube
    obtain ⟨m, hm⟩ := hcube
    change n = 125 * m at hm
    have hm_odd : Odd m := by
      by_contra hev
      have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
      have h2n : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2m 125
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    obtain ⟨k, hk⟩ := hm_odd
    have hk_ge : 40 ≤ k := by omega
    have hk_lt : k < 40 + 32 := by omega
    let j : Fin 32 := ⟨k - 40, by omega⟩
    have hn_eq : n = 125 * (2 * (j.val + 40) + 1) := by
      dsimp [j]; rw [Nat.sub_add_cancel hk_ge]; omega
    have hfalse := filter_m5 j
    rw [← hn_eq, hsurv] at hfalse
    exact Bool.noConfusion hfalse

end OMA.OddSimple10k18k

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1.H2 :=
  fun S _ _ _ hnc hodd hcube hge hlt hex3 =>
    OMA.OddSimple10k18k.not_odd_simple_10k_18k S hnc hodd hcube hge hlt hex3
