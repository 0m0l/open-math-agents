import OMAReductions.R_mo_158476_R1
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/mo-158476.R1.H1

namespace OMA.R_mo_158476_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 13 < p → p ≠ 239 →
    ∀ (G : Type) [Group G] [Finite G],
      Nat.card G = (p^2 + 1) / 2 → Group.IsSolvable G

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 13 < p → p ≠ 239 →
    let n := (p^2 + 1) / 2
    n % 4 = 1 →
    (∀ s : ℕ, s.Prime → s ∣ n → s % 4 = 1) →
    (∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ q^3 ∣ n) →
    (∀ r : ℕ, r.Prime → r ∣ n → n.factorization r ≤ 2 →
      (∃ k : ℕ, k ∣ n / r^(n.factorization r) ∧ Nat.ModEq r k 1 ∧ k ≠ 1) ∧
      (∃ s i : ℕ, s.Prime ∧ s ∣ n ∧ s ≠ r ∧
        0 < i ∧ i < n.factorization s ∧ Nat.ModEq r (s^i) 1)) →
    ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = n →
      ∃ q : ℕ, q.Prime ∧ ∃ P : Sylow q G,
        (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G).Normal ∧
          ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x
section Helpers

open scoped commutatorElement

private lemma arithmetic (p : ℕ) (hp : p.Prime) (h : 13 < p) :
    let n := (p^2 + 1) / 2
    1 < n ∧ 2 * n = p^2 + 1 ∧ n % 4 = 1 ∧
      ∀ s : ℕ, s.Prime → s ∣ n → s % 4 = 1 := by
  let n := (p^2 + 1) / 2
  have hbig := Nat.pow_le_pow_left (by omega : 14 ≤ p) 2
  have h8 : p^2 % 8 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [ht, hk, show (2 * (k + k) + 1)^2 = 8 * (2*k^2 + k) + 1 by ring]
      omega
    · rw [ht, hk, show (2 * (2*k + 1) + 1)^2 = 8 * (2*k^2 + 3*k + 1) + 1 by ring]
      omega
  have hn : 2 * n = p^2 + 1 := by unfold n; omega
  have hm : n % 4 = 1 := by omega
  refine ⟨by omega, hn, hm, ?_⟩
  intro s hs hd
  have hne : s ≠ 2 := by intro h2; subst s; change 2 ∣ n at hd; omega
  let : Fact s.Prime := ⟨hs⟩
  have hd' : s ∣ p^2 + 1 := by
    rw [← hn]
    exact dvd_mul_of_dvd_right hd 2
  have hz : (p : ZMod s)^2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff (p^2 + 1) s).mpr hd'
  have hnot : s % 4 ≠ 3 := by
    apply (ZMod.exists_sq_eq_neg_one_iff (p := s)).mp
    exact ⟨p, by rw [← hz, sq]⟩
  rcases hs.odd_of_ne_two hne with ⟨k, hk⟩
  omega

variable {G : Type} [Group G]

-- Lower central series computed in the ambient group.
private def lower (F : Subgroup G) : ℕ → Subgroup G
  | 0 => F
  | k + 1 => ⁅lower F k, F⁆

private def nil (F : Subgroup G) : Prop := ∃ k, lower F k = ⊥

private lemma lower_le (F : Subgroup G) [F.Normal] (k : ℕ) : lower F k ≤ F := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    rw [commutatorElement_def]
    exact F.mul_mem (F.mul_mem (F.mul_mem (ih hx) hy) (F.inv_mem (ih hx))) (F.inv_mem hy)

-- The next derived term of D lies in F and D centralizes F.
-- Thus the first commutators of the join lie in F, after which
-- each further step drops one term of the lower series of F.
private lemma enlarge (F D : Subgroup G) [F.Normal] [D.Normal]
    (hf : nil F) (hd : D ≤ Subgroup.centralizer (F : Set G))
    (hc : ⁅D, D⁆ ≤ F) : nil (F ⊔ D) := by
  have step (k : ℕ) : lower (F ⊔ D) (k+1) ≤ lower F k := by
    induction k with
    | zero =>
      change ⁅F ⊔ D, F ⊔ D⁆ ≤ F
      apply Subgroup.commutator_le.mpr
      intro x hx y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      obtain ⟨w, hw, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
      have h := hc (Subgroup.commutator_mem_commutator hv hz)
      let π := QuotientGroup.mk' F
      have hk : π.ker = F := QuotientGroup.ker_mk' F
      have vanish (t : G) (ht : t ∈ F) : π t = 1 :=
        MonoidHom.mem_ker.mp (by rw [hk]; exact ht)
      rw [← hk, MonoidHom.mem_ker]
      simpa only [commutatorElement_def, map_mul, map_inv, vanish u hu,
        vanish w hw, one_mul] using vanish _ h
    | succ k ih =>
      change ⁅lower (F ⊔ D) (k+1), F ⊔ D⁆ ≤ ⁅lower F k, F⁆
      apply Subgroup.commutator_le.mpr
      intro x hx y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
      have hcomm := Subgroup.mem_centralizer_iff.mp (hd hv) x (lower_le F k (ih hx))
      have heq : ⁅x, u*v⁆ = ⁅x,u⁆ := by
        rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
        calc
          _ = x*u*(v*x⁻¹*v⁻¹)*u⁻¹ := by group
          _ = x*u*x⁻¹*u⁻¹ := by
            rw [show v*x⁻¹*v⁻¹ = x⁻¹ by
              have h' : x⁻¹ * v = v * x⁻¹ := (show Commute x v from hcomm).inv_left
              rw [← h', mul_inv_cancel_right]]
      rw [heq]
      exact Subgroup.commutator_mem_commutator (ih hx) hu
  obtain ⟨k, hk⟩ := hf
  exact ⟨k+1, le_bot_iff.mp ((step k).trans hk.le)⟩

private def derived (C : Subgroup G) : ℕ → Subgroup G
  | 0 => C
  | k+1 => ⁅derived C k, derived C k⁆

private lemma derived_normal (C : Subgroup G) [C.Normal] (k : ℕ) :
    (derived C k).Normal := by
  induction k with
  | zero => exact inferInstanceAs C.Normal
  | succ k ih => rw [derived]; infer_instance

variable [Finite G]

private lemma fitting [Group.IsSolvable G] :
    ∃ F : Subgroup G, F.Normal ∧ nil F ∧ Subgroup.centralizer (F : Set G) ≤ F := by
  classical
  let A : Set (Subgroup G) := {F : Subgroup G | F.Normal ∧ nil F}
  have hAfin : A.Finite := Set.toFinite A
  have ha : hAfin.toFinset.Nonempty := ⟨⊥, hAfin.mem_toFinset.mpr ⟨inferInstance, 0, rfl⟩⟩
  obtain ⟨F, hFmem, hmax0⟩ := Finset.exists_max_image hAfin.toFinset (fun H => Nat.card H) ha
  obtain ⟨hF, hf⟩ := hAfin.mem_toFinset.mp hFmem
  have hmax : ∀ H ∈ A, Nat.card H ≤ Nat.card F := fun H hH => hmax0 H (hAfin.mem_toFinset.mpr hH)
  refine ⟨F, hF, hf, ?_⟩
  let C := Subgroup.centralizer (F : Set G)
  haveI : C.Normal := by unfold C; infer_instance
  have bound (k : ℕ) : derived C k ≤ C ∧ derived C k ≤ derivedSeries G k := by
    induction k with
    | zero => exact ⟨le_rfl, le_top⟩
    | succ k ih =>
      rw [derived]
      exact ⟨(Subgroup.commutator_mono ih.1 ih.1).trans (lower_le C 1),
        Subgroup.commutator_mono ih.2 ih.2⟩
  obtain ⟨m, hm⟩ := Group.IsSolvable.solvable (G := G)
  have descend (k : ℕ) (hk : derived C k ≤ F) : C ≤ F := by
    induction k with
    | zero => exact hk
    | succ k ih =>
      apply ih
      let D := derived C k
      haveI : D.Normal := derived_normal C k
      have hj : F ⊔ D ∈ A := ⟨inferInstance, enlarge F D hf (bound k).1 hk⟩
      by_contra h
      have hlt : F < F ⊔ D := lt_of_le_not_ge le_sup_left (fun he => h (le_sup_right.trans he))
      have hcardlt : Nat.card F < Nat.card (F ⊔ D : Subgroup G) :=
        Nat.lt_of_le_of_ne
          (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hlt.le))
          (fun heq => hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le heq.ge))
      exact hcardlt.not_ge (hmax _ hj)
  exact descend m ((bound m).2.trans (hm.le.trans bot_le))

private lemma full {s a : ℕ} [Fact s.Prime] (T : Subgroup G)
    (ht : Nat.card T = s^a) (he : (Nat.card G).factorization s ≤ a) :
    ∃ P : Sylow s G, (P : Subgroup G) = T := by
  have hpt : IsPGroup s T := IsPGroup.iff_card.mpr ⟨a, ht⟩
  obtain ⟨P, hP⟩ := hpt.exists_le_sylow
  refine ⟨P, (Subgroup.eq_of_le_of_card_ge hP ?_).symm⟩
  rw [P.card_eq_multiplicity, ht]
  exact Nat.pow_le_pow_right (Fact.out : s.Prime).pos he

omit [Finite G] in
private lemma part_le {s a n : ℕ} (hs : s.Prime) (hn : n ≠ 0)
    (T : Subgroup G) (ht : Nat.card T = s^a) (hg : Nat.card G ∣ n) :
    a ≤ n.factorization s :=
  (hs.pow_dvd_iff_le_factorization hn).mp
    (ht ▸ (Subgroup.card_subgroup_dvd_card T).trans hg)

omit [Finite G] in
private lemma sub_card {T K : Subgroup G} (h : T ≤ K) :
    Nat.card (T.subgroupOf K) = Nat.card T :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

-- A full prime part, normal in an intermediate subgroup K,
-- is preserved by every element normalizing K.
private lemma preserve {s a : ℕ} [Fact s.Prime] {T K : Subgroup G}
    (ht : Nat.card T = s^a) (hTK : T ≤ K)
    (he : (Nat.card K).factorization s ≤ a)
    (hn : K ≤ Subgroup.normalizer (T : Set G))
    {g : G} (hg : g ∈ Subgroup.normalizer (K : Set G)) :
    g ∈ Subgroup.normalizer (T : Set G) := by
  have forward : ∀ u ∈ Subgroup.normalizer (K : Set G),
      ∀ x ∈ T, u*x*u⁻¹ ∈ T := by
    intro u hu x hx
    let U := T.map (MulAut.conj u).toMonoidHom
    have huK : U ≤ K := by
      rintro _ ⟨y, hy, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp hu y).mp (hTK hy)
    have huT : Nat.card U = Nat.card T :=
      (Nat.card_congr (T.equivMapOfInjective (MulAut.conj u).toMonoidHom (MulAut.conj u).injective).toEquiv).symm
    obtain ⟨P, hP⟩ := full (T.subgroupOf K) ((sub_card hTK).trans ht) he
    obtain ⟨Q, hQ⟩ := full (U.subgroupOf K) ((sub_card huK).trans (huT.trans ht)) he
    obtain ⟨v, hv⟩ := MulAction.exists_smul_eq K P Q
    have hsub : (Q : Subgroup K) ≤ T.subgroupOf K := by
      rw [← hv]
      change (P : Subgroup K).map (MulAut.conj v).toMonoidHom ≤ _
      rw [hP]
      rintro _ ⟨y, hy, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp (hn v.property) y.val).mp hy
    have hxU : u*x*u⁻¹ ∈ U := ⟨x, hx, rfl⟩
    rw [hQ] at hsub
    exact hsub (show (⟨_, huK hxU⟩ : K) ∈ U.subgroupOf K from hxU)
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨forward g hg x, fun h => ?_⟩
  simpa [mul_assoc] using forward g⁻¹ (Subgroup.inv_mem _ hg) _ h

private lemma normal_part (F : Subgroup G) [F.Normal] (hf : nil F)
    (s : ℕ) [Fact s.Prime] :
    ∃ T : Subgroup G, T.Normal ∧ T ≤ F ∧
      Nat.card T = s^((Nat.card F).factorization s) := by
  let P : Sylow s F := default
  let T := (P : Subgroup F).map F.subtype
  have ht : Nat.card T = s^((Nat.card F).factorization s) :=
    (Nat.card_congr ((P : Subgroup F).equivMapOfInjective F.subtype
      F.subtype_injective).toEquiv).symm.trans P.card_eq_multiplicity
  have htf : T ≤ F := by rintro _ ⟨x, _, rfl⟩; exact x.property
  let N := Subgroup.normalizer (T : Set G)
  let K := F ⊓ N
  have htk : T ≤ K := le_inf htf Subgroup.le_normalizer
  have hs : s.Prime := Fact.out
  have he : (Nat.card K).factorization s ≤ (Nat.card F).factorization s := by
    apply (hs.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
    exact ((hs.pow_dvd_iff_le_factorization (Nat.card_pos (α := K)).ne').mpr le_rfl).trans (Subgroup.card_dvd_of_le (show K ≤ F from inf_le_left))
  have climb (k : ℕ) (hk : lower F k ≤ N) : F ≤ N := by
    induction k with
    | zero => exact hk
    | succ k ih =>
      apply ih
      intro g hg
      apply preserve ht htk he (show K ≤ N from inf_le_right)
      have aux : ∀ u ∈ lower F k, ∀ x ∈ K, u*x*u⁻¹ ∈ K := by
        intro u hu x hx
        have hc : ⁅u,x⁆ ∈ lower F (k+1) :=
          Subgroup.commutator_mem_commutator hu hx.1
        have hm := K.mul_mem (show ⁅u,x⁆ ∈ K from
          ⟨lower_le F (k+1) hc, hk hc⟩) hx
        simpa [commutatorElement_def, mul_assoc] using hm
      apply Subgroup.mem_normalizer_iff.mpr
      intro x
      exact ⟨aux g hg x, fun h => by
        simpa [mul_assoc] using aux g⁻¹ ((lower F k).inv_mem hg) _ h⟩
  obtain ⟨k, hk⟩ := hf
  have hfn := climb k (hk.le.trans bot_le)
  refine ⟨T, ?_, htf, ht⟩
  constructor
  intro x hx g
  have hg : g ∈ Subgroup.normalizer (F : Set G) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    have conj (u z : G) (hz : z ∈ F) : u*z*u⁻¹ ∈ F :=
      Subgroup.Normal.conj_mem (inferInstance : F.Normal) z hz u
    exact ⟨conj g y, fun h => by simpa [mul_assoc] using conj g⁻¹ _ h⟩
  exact (Subgroup.mem_normalizer_iff.mp (preserve ht htf le_rfl hfn hg) x).mp hx

private def good (G : Type) [Group G] : Prop :=
  ∃ q : ℕ, q.Prime ∧ ∃ P : Sylow q G,
    (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G).Normal ∧
      ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x*y = y*x

private lemma small {r : ℕ} [Fact r.Prime] (hr : r ∣ Nat.card G)
    (he : (Nat.card G).factorization r ≤ 2) (P : Sylow r G) :
    ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x*y = y*x := by
  have hp : r.Prime := Fact.out
  have hpos : 1 ≤ (Nat.card G).factorization r :=
    (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by simpa using hr)
  have hab : IsMulCommutative P := by
    rcases (by omega : (Nat.card G).factorization r = 1 ∨
        (Nat.card G).factorization r = 2) with h | h
    · exact (isCyclic_of_prime_card (by simpa [h] using P.card_eq_multiplicity :
        Nat.card P = r)).isMulCommutative
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq
        (by rw [P.card_eq_multiplicity, h] : Nat.card P = r^2)
  exact fun x hx y hy =>
    congrArg Subtype.val (hab.is_comm.comm (⟨x,hx⟩ : P) (⟨y,hy⟩ : P))

private def fixed (A T : Subgroup G) := T ⊓ Subgroup.centralizer (A : Set G)

private lemma count_fixed {r s a : ℕ} [Fact r.Prime] [Fact s.Prime]
    (A T : Subgroup G) [T.Normal] (ha : IsPGroup r A) (ht : Nat.card T = s^a) :
    ∃ b ≤ a, Nat.card (fixed A T) = s^b ∧ Nat.ModEq r (s^a) (s^b) := by
  let : MulAction A T := {
    smul := fun u x => ⟨u.val * x.val * u.val⁻¹, Subgroup.Normal.conj_mem
      (inferInstance : T.Normal) _ x.property _⟩
    one_smul := fun x => by apply Subtype.ext; change (1 : G)*x.val*1⁻¹ = _; simp
    mul_smul := fun u v x => by
      apply Subtype.ext
      change (u.val*v.val)*x.val*(u.val*v.val)⁻¹ = u.val*(v.val*x.val*v.val⁻¹)*u.val⁻¹
      group }
  let e : fixed A T ≃ MulAction.fixedPoints A T := {
    toFun := fun x => ⟨⟨x.val, x.property.1⟩, by
      intro u
      apply Subtype.ext
      change u.val*x.val*u.val⁻¹ = x.val
      rw [Subgroup.mem_centralizer_iff.mp x.property.2 u.val u.property, mul_inv_cancel_right]⟩
    invFun := fun x => ⟨x.val.val, x.val.property, Subgroup.mem_centralizer_iff.mpr (by
      intro u hu
      have h := congrArg Subtype.val (x.property (⟨u, hu⟩ : A))
      change u*x.val.val*u⁻¹ = x.val.val at h
      exact (mul_inv_eq_iff_eq_mul).mp h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hd : Nat.card (fixed A T) ∣ s^a := by
    rw [← ht]
    exact Subgroup.card_dvd_of_le (show fixed A T ≤ T from inf_le_left)
  obtain ⟨b, hb, he⟩ := (Nat.dvd_prime_pow (Fact.out : s.Prime)).mp hd
  refine ⟨b, hb, he, ?_⟩
  rw [← ht, ← he, Nat.card_congr e]
  exact ha.card_modEq_card_fixedPoints T

private lemma moved {r s a : ℕ} [Fact r.Prime] [Fact s.Prime]
    (A T : Subgroup G) [T.Normal] (ha : IsPGroup r A) (ht : Nat.card T = s^a)
    (hm : ¬ T ≤ Subgroup.centralizer (A : Set G)) :
    ∃ b < a, Nat.card (fixed A T) = s^b ∧ Nat.ModEq r (s^a) (s^b) := by
  obtain ⟨b, hb, he, hc⟩ := count_fixed A T ha ht
  refine ⟨b, lt_of_le_of_ne hb ?_, he, hc⟩
  intro eq
  have hf : fixed A T = T := Subgroup.eq_of_le_of_card_ge inf_le_left
    (by rw [he, ht, eq])
  exact hm (hf.ge.trans (show fixed A T ≤ _ from inf_le_right))

private lemma positive_fixed {s a b : ℕ} (hs : s.Prime) (ha : 0 < a)
    (hc : Nat.ModEq s (s^a) (s^b)) : 0 < b := by
  by_contra! hb
  have hd : s ∣ s^a := dvd_pow_self _ ha.ne'
  change s^a % s = s^b % s at hc
  rw [Nat.mod_eq_zero_of_dvd hd, Nat.eq_zero_of_le_zero hb, pow_zero,
    Nat.mod_eq_of_lt hs.one_lt] at hc
  omega

private lemma pGroup_action_dvd {r s a b : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hne : s ≠ r) (hb : b < a) (hc : Nat.ModEq r (s^a) (s^b)) :
    Nat.ModEq r (s^(a-b)) 1 := by
  have hco := ((Nat.coprime_primes hs hr).mpr hne).pow_left b
  apply Nat.ModEq.cancel_left_of_coprime hco.symm
  rw [← pow_add, Nat.add_sub_of_le hb.le, mul_one]
  exact hc

private lemma directed_test [Group.IsSolvable G] (bad : ¬ good G)
    (r : ℕ) (hr : r.Prime) (hd : r ∣ Nat.card G)
    (he : (Nat.card G).factorization r ≤ 2) :
    ∃ s i : ℕ, s.Prime ∧ s ∣ Nat.card G ∧ s ≠ r ∧
      0 < i ∧ i < (Nat.card G).factorization s ∧ Nat.ModEq r (s^i) 1 := by
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨F, hF, hf, hc⟩ := fitting (G := G)
  let P : Sylow r G := default
  let A := (P : Subgroup G)
  have ha : IsPGroup r A := P.isPGroup'
  have hout : ¬ A ≤ F := by
    intro hin
    have hdiv : Nat.card A ∣ Nat.card F := Subgroup.card_dvd_of_le hin
    have hge := (hr.pow_dvd_iff_le_factorization (Nat.card_pos (α := F)).ne').mp
      (show r^((Nat.card G).factorization r) ∣ Nat.card F by
        rw [← P.card_eq_multiplicity]; exact hdiv)
    obtain ⟨T, ht, _, hcard⟩ := normal_part F hf r
    obtain ⟨Q, hQ⟩ := full T hcard hge
    exact bad ⟨r, hr, Q, Q.ne_bot_of_dvd_card hd, by rw [hQ]; exact ht, small hd he Q⟩
  have hex : ∃ s : ℕ, s.Prime ∧ ∃ T : Subgroup G, T.Normal ∧
      Nat.card T = s^((Nat.card F).factorization s) ∧
      ¬ T ≤ Subgroup.centralizer (A : Set G) := by
    by_contra! h
    let K := fixed A F
    have hdvd : Nat.card F ∣ Nat.card K := by
      apply (Nat.factorization_le_iff_dvd (Nat.card_pos (α := F)).ne'
        (Nat.card_pos (α := K)).ne').mp
      intro s
      by_cases hs : s.Prime
      · letI : Fact s.Prime := ⟨hs⟩
        obtain ⟨T, ht, htf, heq⟩ := normal_part F hf s
        apply (hs.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
        rw [← heq]
        exact Subgroup.card_dvd_of_le (show T ≤ K from le_inf htf (h s hs T ht heq))
      · simp [Nat.factorization_eq_zero_of_not_prime _ hs]
    have hk : K = F := Subgroup.eq_of_le_of_card_ge inf_le_left
      (Nat.le_of_dvd Nat.card_pos hdvd)
    apply hout
    apply le_trans _ hc
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    have hy' : y ∈ K := hk.symm ▸ (show y ∈ F from hy)
    exact (Subgroup.mem_centralizer_iff.mp hy'.2 x hx).symm
  obtain ⟨s, hs, T, ht, hcard, hm⟩ := hex
  letI : Fact s.Prime := ⟨hs⟩
  let a := (Nat.card F).factorization s
  change Nat.card T = s^a at hcard
  obtain ⟨b, hb, hfix, hmod⟩ := moved A T ha hcard hm
  have hle := part_le hs Nat.card_pos.ne' T hcard (dvd_refl (Nat.card G))
  have hsd : s ∣ Nat.card G := by
    apply dvd_trans _ (Subgroup.card_subgroup_dvd_card T)
    rw [hcard]
    exact dvd_pow_self _ (by omega)
  have hne : s ≠ r := by
    intro eqsr
    subst r
    have hpos := positive_fixed hs (by omega) hmod
    obtain ⟨Q, hQ⟩ := full T hcard (by omega)
    exact bad ⟨s, hs, Q, Q.ne_bot_of_dvd_card hd, by rw [hQ]; exact ht, small hd he Q⟩
  by_cases hlt : a-b < (Nat.card G).factorization s
  · exact ⟨s, a-b, hs, hsd, hne, by omega, hlt, pGroup_action_dvd hr hs hne hb hmod⟩
  obtain ⟨Q, hQ⟩ := full T hcard (by omega)
  let Z := fixed T T
  haveI : Z.Normal := by unfold Z fixed; infer_instance
  have hp : IsPGroup s T := IsPGroup.iff_card.mpr ⟨a, hcard⟩
  obtain ⟨c, hca, hz, hzc⟩ := count_fixed T T hp hcard
  have hcp := positive_fixed hs (by omega) hzc
  have hcl : c < a := by
    by_contra! h
    have heq : Z = T := Subgroup.eq_of_le_of_card_ge inf_le_left
      (by change Nat.card T ≤ Nat.card (fixed T T); rw [hz, hcard, h.antisymm hca])
    apply bad
    refine ⟨s, hs, Q, Q.ne_bot_of_dvd_card hsd, by rw [hQ]; exact ht, ?_⟩
    rw [hQ]
    intro x hx y hy
    have hyz : y ∈ Z := heq.symm ▸ hy
    exact Subgroup.mem_centralizer_iff.mp hyz.2 x hx
  have hmove : ¬ Z ≤ Subgroup.centralizer (A : Set G) := by
    intro h
    have hsize : Nat.card Z ≤ Nat.card (fixed A T) :=
      Nat.le_of_dvd Nat.card_pos
        (Subgroup.card_dvd_of_le (show Z ≤ fixed A T from le_inf inf_le_left h))
    change Nat.card (fixed T T) ≤ _ at hsize
    rw [hz, hfix, show b = 0 by omega, pow_zero] at hsize
    exact (one_lt_pow₀ hs.one_lt hcp.ne').not_ge hsize
  obtain ⟨d, hd', _, hc'⟩ := moved A Z ha hz hmove
  exact ⟨s, c-d, hs, hsd, hne, by omega, by omega, pGroup_action_dvd hr hs hne hd' hc'⟩

private lemma exists_cube_dvd (n : ℕ) (hn : 1 < n)
    (test : ∀ r : ℕ, r.Prime → r ∣ n → n.factorization r ≤ 2 →
      ∃ s i : ℕ, s.Prime ∧ s ∣ n ∧ s ≠ r ∧
        0 < i ∧ i < n.factorization s ∧ Nat.ModEq r (s^i) 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q^3 ∣ n := by
  have hn0 : n ≠ 0 := by omega
  by_contra! h
  have bound (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : n.factorization q ≤ 2 := by
    have := mt (hq.pow_dvd_iff_le_factorization hn0).mpr (h q hq hd)
    omega
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  let S := n.primeFactors
  have hS : S.Nonempty := ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hd, hn0⟩⟩
  let r := S.max' hS
  obtain ⟨hr, hrd, _⟩ := Nat.mem_primeFactors.mp (S.max'_mem hS)
  obtain ⟨s, i, hs, hsd, hne, hi, hi', hm⟩ := test r hr hrd (bound r hr hrd)
  have hsr : s ≤ r := S.le_max' s (Nat.mem_primeFactors.mpr ⟨hs, hsd, hn0⟩)
  have := bound s hs hsd
  change s^i % r = 1 % r at hm
  rw [show i = 1 by omega, pow_one, Nat.mod_eq_of_lt (lt_of_le_of_ne hsr hne),
    Nat.mod_eq_of_lt hr.one_lt] at hm
  exact hs.ne_one hm

end Helpers

theorem main : H1 → H2 → OMA.R_mo_158476_R1.H1 := by
  intro h1 h2 p hp h13 h239
  let n := (p^2 + 1) / 2
  dsimp only
  intro harith G inst hcard
  obtain ⟨hn, _, hm, primes⟩ := arithmetic p hp h13
  change 1 < n at hn
  change Nat.card G = n at hcard
  let : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  let : Group.IsSolvable G := h1 p hp h13 h239 G hcard
  change good G
  by_contra bad
  have test := directed_test bad
  rw [hcard] at test
  obtain ⟨q, hq, hd, hc⟩ := exists_cube_dvd n hn test
  apply bad
  exact h2 p hp h13 h239 hm primes ⟨q, hq, primes q hq hd, hc⟩
    (fun r hr hrd he => ⟨(harith r hr hrd he).1, test r hr hrd he⟩) G hcard

end OMA.R_mo_158476_R1_H1_R1
