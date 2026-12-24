import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1_H1_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Proof of `Erdos1160.erdos_1160.variants.sum.R2.H2.R2.H2.R1.H1.R1.H2`:
eliminates all two-prime-power orders `q ^ a * p ^ b < 2 ^ m` with `q ^ a < p` (`5 ≤ p`)
via Sylow normality (`P ◁ G`), central-series `p`-group bounds (`g (p ^ b) ≤ p ^ ((b ^ 3 - b) / 6)`),
`CentralBasis` automorphism counting (`|Hom(Q, Aut(P))| ≤ (p ^ b) ^ (a * b)`), and Higman's lower bound.

Credits:
- Higman lower bound `higman_lower`: adapted from
  `proofs/Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H3.lean` (@jakearlen879).
- Central-series `p`-group bound and semidirect `q ^ a * p ^ b` bound: @Narden91.
-/

open CategoryTheory Filter Finset Erdos1160
open scoped BigOperators commutatorElement

namespace Erdos1160.R2H2R2H2R1H1H2

lemma nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) :
    Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

lemma finiteGrp_iso_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) :
    Nonempty (X ≅ Y) :=
  ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := X.toGrp) (Y := Y.toGrp) e)⟩

lemma card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv f)
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

/-- A central basis of a `p`-group `G` of order `p ^ a`. -/
structure CentralBasis (G : Type) [Group G] (p a : ℕ) where
  x : Fin a → G
  H : ℕ → Subgroup G
  hH_eq : ∀ k ≤ a, H k = Subgroup.closure {g : G | ∃ i : Fin a, i.val < k ∧ x i = g}
  hH_norm : ∀ k ≤ a, (H k).Normal
  hH_card : ∀ k ≤ a, Nat.card (H k) = p ^ k
  hpow : ∀ i : Fin a, (x i) ^ p ∈ H i.val
  hcomm : ∀ (i : Fin a) (g : G), g * x i * g⁻¹ * (x i)⁻¹ ∈ H i.val

lemma CentralBasis.H_mono {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ a) : cb.H j ≤ cb.H k := by
  rw [cb.hH_eq j (hjk.trans hk), cb.hH_eq k hk]
  apply Subgroup.closure_mono
  rintro g ⟨i, hi, rfl⟩
  exact ⟨i, lt_of_lt_of_le hi hjk, rfl⟩

lemma CentralBasis.H_zero {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a) :
    cb.H 0 = ⊥ := by
  rw [cb.hH_eq 0 (Nat.zero_le a)]
  have hempty : {g : G | ∃ i : Fin a, i.val < 0 ∧ cb.x i = g} = ∅ := by
    ext g; simp
  rw [hempty, Subgroup.closure_empty]

lemma CentralBasis.mem_H_succ {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a)
    (i : Fin a) : cb.x i ∈ cb.H (i.val + 1) := by
  rw [cb.hH_eq (i.val + 1) i.isLt]
  exact Subgroup.subset_closure ⟨i, Nat.lt_succ_self i.val, rfl⟩

lemma CentralBasis.not_mem_H {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) (i : Fin a) : cb.x i ∉ cb.H i.val := by
  intro hx
  have hle : cb.H (i.val + 1) ≤ cb.H i.val := by
    rw [cb.hH_eq (i.val + 1) i.isLt]
    rw [Subgroup.closure_le]
    rintro g ⟨j, hj, rfl⟩
    by_cases hji : j.val < i.val
    · rw [cb.hH_eq i.val (Nat.le_of_lt i.isLt)]
      exact Subgroup.subset_closure ⟨j, hji, rfl⟩
    · have heq : j = i := Fin.ext (by omega)
      subst heq; exact hx
  have hcard_le : Nat.card (cb.H (i.val + 1)) ≤ Nat.card (cb.H i.val) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
  rw [cb.hH_card (i.val + 1) i.isLt, cb.hH_card i.val (Nat.le_of_lt i.isLt), pow_succ] at hcard_le
  have hpos : 0 < p ^ i.val := pow_pos hp.pos _
  have hgt : 1 < p := hp.one_lt
  nlinarith

lemma exists_centralBasis {p : ℕ} (hp : p.Prime) :
    ∀ (a : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = p ^ a →
      Nonempty (CentralBasis G p a) := by
  intro a
  induction a with
  | zero =>
    intro G _ _ hG
    refine ⟨{
      x := Fin.elim0
      H := fun _ => ⊥
      hH_eq := fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0
        have he : {g : G | ∃ i : Fin 0, i.val < 0 ∧ Fin.elim0 i = g} = ∅ := by
          ext g; simp
        rw [he, Subgroup.closure_empty]
      hH_norm := fun _ _ => inferInstance
      hH_card := fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; simp
      hpow := fun i => Fin.elim0 i
      hcomm := fun i => Fin.elim0 i
    }⟩
  | succ a ih =>
    intro G _ _ hG
    classical
    letI : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p G := IsPGroup.of_card hG
    have hntG : Nontrivial G :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; exact one_lt_pow₀ hp.one_lt (by omega))
    have hntZ : Nontrivial ↥(Subgroup.center G) := hpg.center_nontrivial
    have hZ_dvd : Nat.card ↥(Subgroup.center G) ∣ p ^ (a + 1) :=
      hG ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center G)
    obtain ⟨c, hc_le, hZ_card⟩ := (Nat.dvd_prime_pow hp).mp hZ_dvd
    have hc_pos : 1 ≤ c := by
      have h1 : 1 < Nat.card ↥(Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hntZ
      rw [hZ_card] at h1
      by_contra h0
      have hc0 : c = 0 := by omega
      subst hc0; simp at h1
    have hpZ : p ∣ Nat.card ↥(Subgroup.center G) := by
      rw [hZ_card]; exact dvd_pow_self p (by omega)
    obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥(Subgroup.center G)) p hpZ
    let z : G := z₀.val
    have hz_mem : z ∈ Subgroup.center G := z₀.2
    have hz_ord : orderOf z = p := by
      simpa only [z, Subgroup.orderOf_coe] using hz₀_ord
    let Z : Subgroup G := Subgroup.zpowers z
    have hZ_le_center : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hz_mem
    haveI hZ_norm : Z.Normal := ⟨fun n hn g => by
      have hc : g * n = n * g := Subgroup.mem_center_iff.mp (hZ_le_center hn) g
      rw [hc, mul_inv_cancel_right]
      exact hn⟩
    have hZ_ord : Nat.card Z = p := by rw [Nat.card_zpowers, hz_ord]
    have hQ_card : Nat.card (G ⧸ Z) = p ^ a := by
      have hm := Subgroup.index_mul_card Z
      rw [Subgroup.index_eq_card, hZ_ord, hG, pow_succ] at hm
      exact Nat.eq_of_mul_eq_mul_right hp.pos hm
    obtain ⟨cbQ⟩ := ih (G ⧸ Z) hQ_card
    let π : G →* G ⧸ Z := QuotientGroup.mk' Z
    have hlift : ∀ j : Fin a, ∃ g : G, π g = cbQ.x j :=
      fun j => QuotientGroup.mk'_surjective Z (cbQ.x j)
    let x : Fin (a + 1) → G := fun i =>
      if h : i.val = 0 then z
      else (hlift ⟨i.val - 1, by have := i.isLt; omega⟩).choose
    have hx0 : x ⟨0, Nat.succ_pos a⟩ = z := by simp [x]
    have hxs (j : Fin a) : π (x j.succ) = cbQ.x j := by
      have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
      dsimp only [x]
      rw [dif_neg hne]
      exact (hlift j).choose_spec
    let H : ℕ → Subgroup G := fun k =>
      if k = 0 then ⊥ else (cbQ.H (k - 1)).comap π
    have hH_eq : ∀ k ≤ a + 1, H k = Subgroup.closure {g : G | ∃ i : Fin (a + 1), i.val < k ∧ x i = g} := by
      intro k hk
      cases k with
      | zero =>
        simp only [H, ↓reduceIte]
        have he : {g : G | ∃ i : Fin (a + 1), i.val < 0 ∧ x i = g} = ∅ := by ext g; simp
        rw [he, Subgroup.closure_empty]
      | succ k =>
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        apply le_antisymm
        · intro g hg
          have hmemQ : π g ∈ cbQ.H k := hg
          rw [cbQ.hH_eq k (by omega)] at hmemQ
          have himg : Subgroup.map π (Subgroup.closure {u : G | ∃ i : Fin (a + 1), i.val < k + 1 ∧ x i = u}) =
              Subgroup.closure {v : G ⧸ Z | ∃ j : Fin a, j.val < k ∧ cbQ.x j = v} := by
            rw [MonoidHom.map_closure]
            apply le_antisymm
            · rw [Subgroup.closure_le]
              rintro _ ⟨u, ⟨i, hi, rfl⟩, rfl⟩
              by_cases hi0 : i.val = 0
              · have hi_eq : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi0
                rw [hi_eq, hx0]
                have hker : π z = 1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
                rw [hker]; exact Subgroup.one_mem _
              · let j : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩
                have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
                rw [hi_eq, hxs j]
                exact Subgroup.subset_closure ⟨j, by simp [j]; omega, rfl⟩
            · rw [Subgroup.closure_le]
              rintro v ⟨j, hj, rfl⟩
              exact Subgroup.subset_closure ⟨x j.succ, ⟨j.succ, by simp; omega, rfl⟩, hxs j⟩
          rw [← himg] at hmemQ
          obtain ⟨u, hu_mem, hu_eq⟩ := hmemQ
          have hdiff : g * u⁻¹ ∈ Z := by
            rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker]
            change π (g * u⁻¹) = 1
            rw [map_mul, map_inv, hu_eq, mul_inv_cancel]
          have hZ_le : Z ≤ Subgroup.closure {u : G | ∃ i : Fin (a + 1), i.val < k + 1 ∧ x i = u} := by
            rw [Subgroup.zpowers_le]
            exact Subgroup.subset_closure ⟨⟨0, Nat.succ_pos a⟩, Nat.succ_pos k, hx0⟩
          have hgu := Subgroup.mul_mem _ (hZ_le hdiff) hu_mem
          simpa [mul_assoc] using hgu
        · rw [Subgroup.closure_le]
          rintro g ⟨i, hi, rfl⟩
          change π (x i) ∈ cbQ.H k
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi0
            rw [hi_eq, hx0]
            have hker : π z = 1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
            rw [hker]; exact Subgroup.one_mem _
          · let j : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩
            have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
            rw [hi_eq, hxs j, cbQ.hH_eq k (by omega)]
            exact Subgroup.subset_closure ⟨j, by simp [j]; omega, rfl⟩
    have hH_norm : ∀ k ≤ a + 1, (H k).Normal := by
      intro k hk
      cases k with
      | zero => simp only [H, ↓reduceIte]; infer_instance
      | succ k =>
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        letI : (cbQ.H k).Normal := cbQ.hH_norm k (by omega)
        exact Subgroup.Normal.comap inferInstance π
    have hH_card : ∀ k ≤ a + 1, Nat.card (H k) = p ^ k := by
      intro k hk
      cases k with
      | zero => simp [H]
      | succ k =>
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        let K := (cbQ.H k).comap π
        let f : K →* cbQ.H k :=
          { toFun := fun g => ⟨π g.val, g.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun u v => Subtype.ext (map_mul π u.val v.val) }
        have hf_surj : Function.Surjective f := by
          rintro ⟨q, hq⟩
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
          exact ⟨⟨g, hq⟩, rfl⟩
        have hker_card : Nat.card f.ker = p := by
          let eZ : f.ker ≃ Z :=
            { toFun := fun u => ⟨u.1.1, by
                have h1 : π u.1.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp u.2)
                exact (QuotientGroup.eq_one_iff u.1.1).mp h1⟩
              invFun := fun v => ⟨⟨v.1, by
                have hv1 : π v.1 = 1 := (QuotientGroup.eq_one_iff v.1).mpr v.2
                change π v.1 ∈ cbQ.H k
                rw [hv1]; exact Subgroup.one_mem _⟩,
                Subtype.ext (show π v.1 = 1 from (QuotientGroup.eq_one_iff v.1).mpr v.2)⟩
              left_inv := fun u => by ext; rfl
              right_inv := fun v => by ext; rfl }
          rw [Nat.card_congr eZ, hZ_ord]
        have hquot_card : Nat.card (K ⧸ f.ker) = p ^ k := by
          have e := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
          rw [Nat.card_congr e.toEquiv, cbQ.hH_card k (by omega)]
        have hm := Subgroup.index_mul_card f.ker
        rw [Subgroup.index_eq_card, hquot_card, hker_card, ← pow_succ] at hm
        exact hm.symm
    have hpow : ∀ i : Fin (a + 1), (x i) ^ p ∈ H i.val := by
      intro i
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi0
        rw [hi0, hi_eq, hx0]
        simp only [H, ↓reduceIte, Subgroup.mem_bot]
        rw [← hz_ord, pow_orderOf_eq_one]
      · let j : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
        have hval : i.val = j.val + 1 := by simp [j]; omega
        rw [hval, hi_eq]
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change π ((x j.succ) ^ p) ∈ cbQ.H j.val
        rw [map_pow, hxs j]
        exact cbQ.hpow j
    have hcomm : ∀ (i : Fin (a + 1)) (g : G), g * x i * g⁻¹ * (x i)⁻¹ ∈ H i.val := by
      intro i g
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, Nat.succ_pos a⟩ := Fin.ext hi0
        rw [hi0, hi_eq, hx0]
        simp only [H, ↓reduceIte, Subgroup.mem_bot]
        have hzg : g * z = z * g := Subgroup.mem_center_iff.mp hz_mem g
        calc g * z * g⁻¹ * z⁻¹ = (z * g) * g⁻¹ * z⁻¹ := by rw [hzg]
          _ = 1 := by group
      · let j : Fin a := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hi_eq : i = j.succ := Fin.ext (by simp [j]; omega)
        have hval : i.val = j.val + 1 := by simp [j]; omega
        rw [hval, hi_eq]
        simp only [H, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change π (g * x j.succ * g⁻¹ * (x j.succ)⁻¹) ∈ cbQ.H j.val
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hxs j]
        exact cbQ.hcomm j (π g)
    exact ⟨⟨x, H, hH_eq, hH_norm, hH_card, hpow, hcomm⟩⟩

/-- Normal-form evaluation `e ↦ x₀^(e₀) ⋯ x_{k-1}^(e_{k-1})`. -/
def eval {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a) :
    (k : ℕ) → k ≤ a → (Fin k → Fin p) → G
  | 0, _, _ => 1
  | k + 1, hk, e =>
      eval cb k (Nat.le_of_succ_le hk) (fun j => e j.castSucc) *
        (cb.x ⟨k, hk⟩) ^ (e (Fin.last k)).val

lemma eval_mem {G : Type} [Group G] {p a : ℕ} (cb : CentralBasis G p a) :
    ∀ (k : ℕ) (hk : k ≤ a) (e : Fin k → Fin p), eval cb k hk e ∈ cb.H k
  | 0, _, _ => Subgroup.one_mem _
  | k + 1, hk, e => by
    simp only [eval]
    refine Subgroup.mul_mem _
      (cb.H_mono (Nat.le_succ k) hk (eval_mem cb k (Nat.le_of_succ_le hk) _)) ?_
    exact Subgroup.pow_mem _ (cb.mem_H_succ ⟨k, hk⟩) _

lemma eval_inj {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) :
    ∀ (k : ℕ) (hk : k ≤ a), Function.Injective (eval cb k hk)
  | 0, _, e₁, e₂, _ => funext fun i => Fin.elim0 i
  | k + 1, hk, e₁, e₂, heq => by
    simp only [eval] at heq
    letI : (cb.H k).Normal := cb.hH_norm k (Nat.le_of_succ_le hk)
    let π := QuotientGroup.mk' (cb.H k)
    have hπ1 : π (eval cb k (Nat.le_of_succ_le hk) (fun j => e₁ j.castSucc)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (eval_mem cb k (Nat.le_of_succ_le hk) _)
    have hπ2 : π (eval cb k (Nat.le_of_succ_le hk) (fun j => e₂ j.castSucc)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (eval_mem cb k (Nat.le_of_succ_le hk) _)
    have hq := congrArg π heq
    simp only [map_mul, hπ1, hπ2, one_mul, map_pow] at hq
    have hord : orderOf (π (cb.x ⟨k, hk⟩)) = p := by
      have hp1 : (π (cb.x ⟨k, hk⟩)) ^ p = 1 := by
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (cb.hpow ⟨k, hk⟩)
      have hne1 : π (cb.x ⟨k, hk⟩) ≠ 1 := fun h =>
        cb.not_mem_H hp ⟨k, hk⟩ ((QuotientGroup.eq_one_iff _).mp h)
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp1) with h1 | hp'
      · exact False.elim (hne1 (orderOf_eq_one_iff.mp h1))
      · exact hp'
    have hlast : e₁ (Fin.last k) = e₂ (Fin.last k) := by
      have haux : ∀ u v : Fin p, u.val ≤ v.val →
          (π (cb.x ⟨k, hk⟩)) ^ u.val = (π (cb.x ⟨k, hk⟩)) ^ v.val → u = v := by
        intro u v huv he
        have hd : (π (cb.x ⟨k, hk⟩)) ^ (v.val - u.val) = 1 := by
          apply mul_right_cancel (b := (π (cb.x ⟨k, hk⟩)) ^ u.val)
          rw [← pow_add, Nat.sub_add_cancel huv, one_mul, he]
        have hdvd : p ∣ v.val - u.val := by
          have h := orderOf_dvd_of_pow_eq_one hd
          rwa [hord] at h
        have hlt : v.val - u.val < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.isLt
        have hz : v.val - u.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
      rcases le_total (e₁ (Fin.last k)).val (e₂ (Fin.last k)).val with hle | hle
      · exact haux _ _ hle hq
      · exact (haux _ _ hle hq.symm).symm
    rw [hlast] at heq
    have hinit := eval_inj hp cb k (Nat.le_of_succ_le hk) (mul_right_cancel heq)
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hinit j) i

noncomputable def evalEquiv {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) (k : ℕ) (hk : k ≤ a) : (Fin k → Fin p) ≃ cb.H k := by
  classical
  let f : (Fin k → Fin p) → cb.H k := fun e => ⟨eval cb k hk e, eval_mem cb k hk e⟩
  have hinj : Function.Injective f := fun e₁ e₂ h =>
    eval_inj hp cb k hk (congrArg Subtype.val h)
  letI : Fintype (cb.H k) := Fintype.ofFinite _
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, cb.hH_card k hk]
  exact Equiv.ofBijective f hbij

def padVec {p : ℕ} [NeZero p] {j k : ℕ} (hjk : j ≤ k) (e : Fin j → Fin p) : Fin k → Fin p :=
  fun i => if h : i.val < j then e ⟨i.val, h⟩ else 0

lemma eval_padVec {G : Type} [Group G] {p a : ℕ} [NeZero p] (cb : CentralBasis G p a) :
    ∀ {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ a) (e : Fin j → Fin p),
      eval cb k hk (padVec hjk e) = eval cb j (hjk.trans hk) e
  | j, 0, hjk, hk, e => by
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | j, k + 1, hjk, hk, e => by
    by_cases hjk' : j ≤ k
    · simp only [eval]
      have hlast : padVec hjk e (Fin.last k) = 0 := by
        dsimp [padVec]; rw [dif_neg (by simp; omega)]
      have hcast : (fun i : Fin k => padVec hjk e i.castSucc) = padVec hjk' e := by
        funext i; rfl
      rw [hlast, hcast, Fin.val_zero, pow_zero, mul_one]
      exact eval_padVec cb hjk' (Nat.le_of_succ_le hk) e
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      have hpad : padVec hjk e = e := by
        funext i; dsimp [padVec]; rw [if_pos i.isLt]
      rw [hpad]

def basisVec {p : ℕ} (hp : 1 < p) {k : ℕ} (i : Fin k) : Fin k → Fin p :=
  fun j => if j = i then ⟨1, hp⟩ else ⟨0, by omega⟩

lemma eval_basisVec {G : Type} [Group G] {p a : ℕ} (hp : 1 < p) (cb : CentralBasis G p a) :
    ∀ {k : ℕ} (hk : k ≤ a) (i : Fin k),
      eval cb k hk (basisVec hp i) = cb.x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i => by
    refine Fin.lastCases ?_ ?_ i
    · dsimp only [eval, basisVec]
      rw [if_pos rfl, pow_one]
      have hzero : ∀ (m : ℕ) (hm : m ≤ a), eval cb m hm (fun _ => ⟨0, by omega⟩) = 1 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          dsimp only [eval]
          rw [pow_zero, mul_one]
          exact ih (Nat.le_of_succ_le hm)
      have hcast : (fun j : Fin k => if j.castSucc = Fin.last k then (⟨1, hp⟩ : Fin p) else ⟨0, by omega⟩) =
          fun _ => ⟨0, by omega⟩ := by
        funext j; rw [if_neg (Fin.castSucc_ne_last j)]
      rw [hcast, hzero k (Nat.le_of_succ_le hk), one_mul]
      rfl
    · intro j
      dsimp only [eval]
      have hlast : basisVec hp j.castSucc (Fin.last k) = ⟨0, by omega⟩ := by
        dsimp [basisVec]; rw [if_neg (Fin.castSucc_ne_last j).symm]
      have hcast : (fun l : Fin k => basisVec hp j.castSucc l.castSucc) = basisVec hp j := by
        funext l; simp [basisVec, Fin.castSucc_inj]
      rw [hlast, hcast]
      dsimp only
      rw [pow_zero, mul_one]
      exact eval_basisVec hp cb (Nat.le_of_succ_le hk) j

/-- Power-commutator code type for a `p`-group of order `p ^ a`. -/
abbrev PCode (p a : ℕ) :=
  ((k : Fin a) → (Fin k.val → Fin p)) ×
  ((k : Fin a) → (j : Fin k.val) → (Fin j.val → Fin p))

noncomputable def pcode {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) : PCode p a :=
  (fun k => (evalEquiv hp cb k.val (Nat.le_of_lt k.isLt)).symm ⟨(cb.x k) ^ p, cb.hpow k⟩,
   fun k j => (evalEquiv hp cb j.val (Nat.le_of_lt (j.isLt.trans k.isLt))).symm
     ⟨cb.x k * cb.x ⟨j.val, j.isLt.trans k.isLt⟩ * (cb.x k)⁻¹ *
        (cb.x ⟨j.val, j.isLt.trans k.isLt⟩)⁻¹,
      cb.hcomm ⟨j.val, j.isLt.trans k.isLt⟩ (cb.x k)⟩)

lemma eval_pcode_pow {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) (k : Fin a) :
    eval cb k.val (Nat.le_of_lt k.isLt) ((pcode hp cb).1 k) = (cb.x k) ^ p := by
  have h := (evalEquiv hp cb k.val (Nat.le_of_lt k.isLt)).apply_symm_apply
    ⟨(cb.x k) ^ p, cb.hpow k⟩
  exact congrArg Subtype.val h

lemma eval_pcode_comm {G : Type} [Group G] [Finite G] {p a : ℕ} (hp : p.Prime)
    (cb : CentralBasis G p a) (k : Fin a) (j : Fin k.val) :
    eval cb j.val (Nat.le_of_lt (j.isLt.trans k.isLt)) ((pcode hp cb).2 k j) =
      cb.x k * cb.x ⟨j.val, j.isLt.trans k.isLt⟩ * (cb.x k)⁻¹ *
        (cb.x ⟨j.val, j.isLt.trans k.isLt⟩)⁻¹ := by
  have h := (evalEquiv hp cb j.val (Nat.le_of_lt (j.isLt.trans k.isLt))).apply_symm_apply
    ⟨cb.x k * cb.x ⟨j.val, j.isLt.trans k.isLt⟩ * (cb.x k)⁻¹ *
       (cb.x ⟨j.val, j.isLt.trans k.isLt⟩)⁻¹,
     cb.hcomm ⟨j.val, j.isLt.trans k.isLt⟩ (cb.x k)⟩
  exact congrArg Subtype.val h

lemma mulEquiv_H_of_same_pcode {G₁ G₂ : Type} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    {p a : ℕ} (hp : p.Prime)
    (cb₁ : CentralBasis G₁ p a) (cb₂ : CentralBasis G₂ p a)
    (hcode : pcode hp cb₁ = pcode hp cb₂) :
    ∀ (k : ℕ) (hk : k ≤ a),
      ∀ u v : cb₁.H k,
        ((evalEquiv hp cb₁ k hk).symm.trans (evalEquiv hp cb₂ k hk)) (u * v) =
          ((evalEquiv hp cb₁ k hk).symm.trans (evalEquiv hp cb₂ k hk)) u *
            ((evalEquiv hp cb₁ k hk).symm.trans (evalEquiv hp cb₂ k hk)) v := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro k
  induction k with
  | zero =>
    intro hk u v
    have hbot : ∀ {G : Type} [Group G] (K : Subgroup G), K = ⊥ → ∀ w : K, w = 1 := by
      intro G _ K hK w
      apply Subtype.ext
      subst hK
      exact Subgroup.mem_bot.mp w.2
    have h1 : ∀ w : cb₂.H 0, w = 1 := hbot (cb₂.H 0) cb₂.H_zero
    let Φ := (evalEquiv hp cb₁ 0 hk).symm.trans (evalEquiv hp cb₂ 0 hk)
    change Φ (u * v) = Φ u * Φ v
    rw [h1 (Φ (u * v)), h1 (Φ u), h1 (Φ v), mul_one]
  | succ k ih =>
    intro hk
    have hk' : k ≤ a := Nat.le_of_succ_le hk
    let f : cb₁.H k ≃* cb₂.H k :=
      { toEquiv := (evalEquiv hp cb₁ k hk').symm.trans (evalEquiv hp cb₂ k hk')
        map_mul' := ih hk' }
    have hf_eval (e : Fin k → Fin p) :
        (f ⟨eval cb₁ k hk' e, eval_mem cb₁ k hk' e⟩ : G₂) = eval cb₂ k hk' e := by
      change ((evalEquiv hp cb₂ k hk') ((evalEquiv hp cb₁ k hk').symm
        ((evalEquiv hp cb₁ k hk') e)) : G₂) = eval cb₂ k hk' e
      rw [Equiv.symm_apply_apply]; rfl
    have hf_sub {j : ℕ} (hjk : j ≤ k) (e : Fin j → Fin p) :
        (f ⟨eval cb₁ j (hjk.trans hk') e, cb₁.H_mono hjk hk' (eval_mem cb₁ j (hjk.trans hk') e)⟩ : G₂) =
          eval cb₂ j (hjk.trans hk') e := by
      have h1 : (⟨eval cb₁ j (hjk.trans hk') e, cb₁.H_mono hjk hk' (eval_mem cb₁ j (hjk.trans hk') e)⟩ : cb₁.H k) =
          ⟨eval cb₁ k hk' (padVec hjk e), eval_mem cb₁ k hk' (padVec hjk e)⟩ :=
        Subtype.ext (eval_padVec cb₁ hjk hk' e).symm
      rw [h1, hf_eval, eval_padVec cb₂ hjk hk' e]
    let x₁ := cb₁.x ⟨k, hk⟩
    let x₂ := cb₂.x ⟨k, hk⟩
    have hf_pow : (f ⟨x₁ ^ p, cb₁.hpow ⟨k, hk⟩⟩ : G₂) = x₂ ^ p := by
      have h1 : (⟨x₁ ^ p, cb₁.hpow ⟨k, hk⟩⟩ : cb₁.H k) =
          ⟨eval cb₁ k hk' ((pcode hp cb₁).1 ⟨k, hk⟩), eval_mem cb₁ k hk' _⟩ :=
        Subtype.ext (eval_pcode_pow hp cb₁ ⟨k, hk⟩).symm
      rw [h1, hf_eval, hcode, eval_pcode_pow hp cb₂ ⟨k, hk⟩]
    letI : (cb₁.H k).Normal := cb₁.hH_norm k hk'
    letI : (cb₂.H k).Normal := cb₂.hH_norm k hk'
    have hf_conj : ∀ h : cb₁.H k,
        (f ⟨x₁ * (h : G₁) * x₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 x₁⟩ : G₂) =
          x₂ * (f h : G₂) * x₂⁻¹ := by
      let c₁ : cb₁.H k →* cb₁.H k :=
        { toFun := fun h => ⟨x₁ * (h : G₁) * x₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 x₁⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      let c₂ : cb₂.H k →* cb₂.H k :=
        { toFun := fun h => ⟨x₂ * (h : G₂) * x₂⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 x₂⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      suffices hhom : f.toMonoidHom.comp c₁ = c₂.comp f.toMonoidHom by
        intro h
        exact congrArg Subtype.val (DFunLike.congr_fun hhom h)
      have hgen : Subgroup.closure {u : cb₁.H k | ∃ j : Fin k, cb₁.x ⟨j.val, j.isLt.trans hk⟩ = u.val} = ⊤ := by
        apply top_unique
        intro u _
        have hu : (u : G₁) ∈ Subgroup.closure {g : G₁ | ∃ i : Fin a, i.val < k ∧ cb₁.x i = g} := by
          rw [← cb₁.hH_eq k hk']; exact u.2
        refine Subgroup.closure_induction (p := fun g hg =>
          (⟨g, by rw [cb₁.hH_eq k hk']; exact hg⟩ : cb₁.H k) ∈
            Subgroup.closure {u : cb₁.H k | ∃ j : Fin k, cb₁.x ⟨j.val, j.isLt.trans hk⟩ = u.val})
          ?_ ?_ ?_ ?_ hu
        · rintro g ⟨i, hi, rfl⟩
          exact Subgroup.subset_closure ⟨⟨i.val, hi⟩, rfl⟩
        · exact Subgroup.one_mem _
        · intro a b ha hb iha ihb
          exact Subgroup.mul_mem _ iha ihb
        · intro a ha iha
          exact Subgroup.inv_mem _ iha
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro u ⟨j, hj⟩
      apply Subtype.ext
      let j_a : Fin a := ⟨j.val, j.isLt.trans hk⟩
      have hu_eq : u = ⟨eval cb₁ k hk' (basisVec hp.one_lt j), eval_mem cb₁ k hk' _⟩ := by
        apply Subtype.ext
        change (u : G₁) = eval cb₁ k hk' (basisVec hp.one_lt j)
        rw [eval_basisVec hp.one_lt cb₁ hk' j]
        exact hj.symm
      have hfu : (f u : G₂) = cb₂.x j_a := by
        rw [hu_eq, hf_eval, eval_basisVec hp.one_lt cb₂ hk' j]
      let w₁ : cb₁.H k := ⟨eval cb₁ j.val (Nat.le_of_lt (j.isLt.trans hk)) ((pcode hp cb₁).2 ⟨k, hk⟩ j),
        cb₁.H_mono (Nat.le_of_lt j.isLt) hk' (eval_mem cb₁ j.val _ _)⟩
      have hc₁u : c₁ u = w₁ * u := by
        apply Subtype.ext
        change x₁ * (u : G₁) * x₁⁻¹ = eval cb₁ j.val _ ((pcode hp cb₁).2 ⟨k, hk⟩ j) * (u : G₁)
        dsimp only [x₁]
        rw [eval_pcode_comm hp cb₁ ⟨k, hk⟩ j, ← hj]
        group
      have hfw : (f w₁ : G₂) = x₂ * cb₂.x j_a * x₂⁻¹ * (cb₂.x j_a)⁻¹ := by
        calc (f w₁ : G₂)
            = eval cb₂ j.val (Nat.le_of_lt (j.isLt.trans hk)) ((pcode hp cb₁).2 ⟨k, hk⟩ j) :=
              hf_sub (Nat.le_of_lt j.isLt) ((pcode hp cb₁).2 ⟨k, hk⟩ j)
          _ = eval cb₂ j.val (Nat.le_of_lt (j.isLt.trans hk)) ((pcode hp cb₂).2 ⟨k, hk⟩ j) := by
              rw [hcode]
          _ = x₂ * cb₂.x j_a * x₂⁻¹ * (cb₂.x j_a)⁻¹ :=
              eval_pcode_comm hp cb₂ ⟨k, hk⟩ j
      change (f (c₁ u) : G₂) = x₂ * (f u : G₂) * x₂⁻¹
      rw [hc₁u, map_mul, Subgroup.coe_mul, hfw, hfu]
      group
    have hf_conj_pow : ∀ (r : ℕ) (h : cb₁.H k),
        (f ⟨x₁ ^ r * (h : G₁) * (x₁ ^ r)⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 (x₁ ^ r)⟩ : G₂) =
          x₂ ^ r * (f h : G₂) * (x₂ ^ r)⁻¹ := by
      intro r
      induction r with
      | zero => intro h; simp
      | succ r ihr =>
        intro h
        let hr : cb₁.H k := ⟨x₁ ^ r * (h : G₁) * (x₁ ^ r)⁻¹,
          Subgroup.Normal.conj_mem inferInstance _ h.2 (x₁ ^ r)⟩
        have hstep : (⟨x₁ ^ (r + 1) * (h : G₁) * (x₁ ^ (r + 1))⁻¹,
            Subgroup.Normal.conj_mem inferInstance _ h.2 (x₁ ^ (r + 1))⟩ : cb₁.H k) =
            ⟨x₁ * (hr : G₁) * x₁⁻¹, Subgroup.Normal.conj_mem inferInstance _ hr.2 x₁⟩ := by
          apply Subtype.ext
          change x₁ ^ (r + 1) * (h : G₁) * (x₁ ^ (r + 1))⁻¹ =
            x₁ * (x₁ ^ r * (h : G₁) * (x₁ ^ r)⁻¹) * x₁⁻¹
          rw [pow_succ']
          group
        rw [hstep, hf_conj hr, ihr h, pow_succ']
        group
    let Φ := (evalEquiv hp cb₁ (k + 1) hk).symm.trans (evalEquiv hp cb₂ (k + 1) hk)
    have hΦ_mk (h : cb₁.H k) (r : Fin p) :
        (Φ ⟨(h : G₁) * x₁ ^ r.val,
          Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h.2)
            (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ : G₂) =
        (f h : G₂) * x₂ ^ r.val := by
      obtain ⟨e, he⟩ := (evalEquiv hp cb₁ k hk').surjective h
      let e' : Fin (k + 1) → Fin p := Fin.snoc e r
      have he'_val : eval cb₁ (k + 1) hk e' = (h : G₁) * x₁ ^ r.val := by
        simp only [eval, e', Fin.snoc_castSucc, Fin.snoc_last]
        rw [show eval cb₁ k hk' e = (h : G₁) from congrArg Subtype.val he]
      have harg : (⟨(h : G₁) * x₁ ^ r.val,
          Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h.2)
            (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ : cb₁.H (k + 1)) =
          evalEquiv hp cb₁ (k + 1) hk e' := Subtype.ext he'_val.symm
      rw [harg]
      change ((evalEquiv hp cb₂ (k + 1) hk) ((evalEquiv hp cb₁ (k + 1) hk).symm
        ((evalEquiv hp cb₁ (k + 1) hk) e')) : G₂) = _
      rw [Equiv.symm_apply_apply]
      change eval cb₂ (k + 1) hk e' = (f h : G₂) * x₂ ^ r.val
      simp only [eval, e', Fin.snoc_castSucc, Fin.snoc_last]
      have hh : h = ⟨eval cb₁ k hk' e, eval_mem cb₁ k hk' e⟩ :=
        Subtype.ext (congrArg Subtype.val he).symm
      rw [hh, hf_eval]
    intro u v
    obtain ⟨eu, rfl⟩ := (evalEquiv hp cb₁ (k + 1) hk).surjective u
    obtain ⟨ev, rfl⟩ := (evalEquiv hp cb₁ (k + 1) hk).surjective v
    let h₁ : cb₁.H k := ⟨eval cb₁ k hk' (fun j => eu j.castSucc), eval_mem cb₁ k hk' _⟩
    let h₂ : cb₁.H k := ⟨eval cb₁ k hk' (fun j => ev j.castSucc), eval_mem cb₁ k hk' _⟩
    let r₁ : Fin p := eu (Fin.last k)
    let r₂ : Fin p := ev (Fin.last k)
    have hu_eq : evalEquiv hp cb₁ (k + 1) hk eu =
        ⟨(h₁ : G₁) * x₁ ^ r₁.val,
          Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₁.2)
            (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ := Subtype.ext rfl
    have hv_eq : evalEquiv hp cb₁ (k + 1) hk ev =
        ⟨(h₂ : G₁) * x₁ ^ r₂.val,
          Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₂.2)
            (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ := Subtype.ext rfl
    apply Subtype.ext
    rw [hu_eq, hv_eq, Subgroup.coe_mul, hΦ_mk h₁ r₁, hΦ_mk h₂ r₂]
    let h₂' : cb₁.H k := ⟨x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹,
      Subgroup.Normal.conj_mem inferInstance _ h₂.2 (x₁ ^ r₁.val)⟩
    by_cases hsum : r₁.val + r₂.val < p
    · let r₃ : Fin p := ⟨r₁.val + r₂.val, hsum⟩
      have hprod : (⟨(h₁ : G₁) * x₁ ^ r₁.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₁.2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ : cb₁.H (k + 1)) *
          ⟨(h₂ : G₁) * x₁ ^ r₂.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₂.2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ =
          ⟨((h₁ * h₂' : cb₁.H k) : G₁) * x₁ ^ r₃.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk (h₁ * h₂').2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ := by
        apply Subtype.ext
        change ((h₁ : G₁) * x₁ ^ r₁.val) * ((h₂ : G₁) * x₁ ^ r₂.val) =
          ((h₁ : G₁) * (x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹)) * x₁ ^ (r₁.val + r₂.val)
        rw [pow_add]; group
      rw [hprod, hΦ_mk (h₁ * h₂') r₃, map_mul, Subgroup.coe_mul, hf_conj_pow r₁.val h₂]
      change ((f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹)) * x₂ ^ (r₁.val + r₂.val) =
        ((f h₁ : G₂) * x₂ ^ r₁.val) * ((f h₂ : G₂) * x₂ ^ r₂.val)
      rw [pow_add]; group
    · have hge : p ≤ r₁.val + r₂.val := by omega
      have hrem_lt : r₁.val + r₂.val - p < p := by have := r₁.isLt; have := r₂.isLt; omega
      let r₃ : Fin p := ⟨r₁.val + r₂.val - p, hrem_lt⟩
      let xp₁ : cb₁.H k := ⟨x₁ ^ p, cb₁.hpow ⟨k, hk⟩⟩
      have hprod : (⟨(h₁ : G₁) * x₁ ^ r₁.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₁.2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ : cb₁.H (k + 1)) *
          ⟨(h₂ : G₁) * x₁ ^ r₂.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk h₂.2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ =
          ⟨((h₁ * h₂' * xp₁ : cb₁.H k) : G₁) * x₁ ^ r₃.val,
            Subgroup.mul_mem _ (cb₁.H_mono (Nat.le_succ k) hk (h₁ * h₂' * xp₁).2)
              (Subgroup.pow_mem _ (cb₁.mem_H_succ ⟨k, hk⟩) _)⟩ := by
        apply Subtype.ext
        change ((h₁ : G₁) * x₁ ^ r₁.val) * ((h₂ : G₁) * x₁ ^ r₂.val) =
          ((h₁ : G₁) * (x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹) * x₁ ^ p) *
            x₁ ^ (r₁.val + r₂.val - p)
        have hsplit : p + (r₁.val + r₂.val - p) = r₁.val + r₂.val := by omega
        calc ((h₁ : G₁) * x₁ ^ r₁.val) * ((h₂ : G₁) * x₁ ^ r₂.val)
            = (h₁ : G₁) * (x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹) *
                (x₁ ^ r₁.val * x₁ ^ r₂.val) := by group
          _ = (h₁ : G₁) * (x₁ ^ r₁.val * (h₂ : G₁) * (x₁ ^ r₁.val)⁻¹) *
                (x₁ ^ p * x₁ ^ (r₁.val + r₂.val - p)) := by rw [← pow_add, ← pow_add, hsplit]
          _ = _ := by group
      rw [hprod, hΦ_mk (h₁ * h₂' * xp₁) r₃, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
        hf_conj_pow r₁.val h₂, hf_pow]
      change ((f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹) * x₂ ^ p) *
          x₂ ^ (r₁.val + r₂.val - p) =
        ((f h₁ : G₂) * x₂ ^ r₁.val) * ((f h₂ : G₂) * x₂ ^ r₂.val)
      have hsplit : p + (r₁.val + r₂.val - p) = r₁.val + r₂.val := by omega
      calc ((f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹) * x₂ ^ p) *
            x₂ ^ (r₁.val + r₂.val - p)
          = (f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹) *
              (x₂ ^ p * x₂ ^ (r₁.val + r₂.val - p)) := by group
        _ = (f h₁ : G₂) * (x₂ ^ r₁.val * (f h₂ : G₂) * (x₂ ^ r₁.val)⁻¹) *
              (x₂ ^ r₁.val * x₂ ^ r₂.val) := by rw [← pow_add, hsplit, pow_add]
        _ = _ := by group

lemma six_mul_pcode_exp (a : ℕ) :
    6 * (∑ k ∈ Finset.range a, (k + ∑ j ∈ Finset.range k, j)) = a ^ 3 - a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hsum : 2 * ∑ j ∈ Finset.range a, j = a * (a - 1) := by
      have h := Finset.sum_range_id_mul_two a
      omega
    have h1 : a ≤ a ^ 3 := by
      cases a with
      | zero => simp
      | succ n =>
        have hexp : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
        omega
    have h2 : a + 1 ≤ (a + 1) ^ 3 := by
      have hexp : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
      omega
    have h3 : 6 * (a + ∑ j ∈ Finset.range a, j) = 3 * a ^ 2 + 3 * a := by
      cases a with
      | zero => simp
      | succ n =>
        have hsum' : 2 * ∑ j ∈ Finset.range (n + 1), j = (n + 1) * n := by
          simpa using hsum
        nlinarith
    zify [h1, h2]
    have h3z : (6 * (a + ∑ j ∈ Finset.range a, j) : ℤ) = 3 * (a : ℤ) ^ 2 + 3 * (a : ℤ) := by
      exact_mod_cast h3
    linarith [h3z, show ((a + 1 : ℕ) : ℤ) ^ 3 - ((a + 1 : ℕ) : ℤ) =
      ((a : ℤ) ^ 3 - (a : ℤ)) + (3 * (a : ℤ) ^ 2 + 3 * (a : ℤ)) by push_cast; ring]

lemma card_pcode (p a : ℕ) :
    Nat.card (PCode p a) = p ^ ((a ^ 3 - a) / 6) := by
  rw [Nat.card_prod, Nat.card_pi, Nat.card_pi]
  have h1 : (∏ k : Fin a, Nat.card (Fin k.val → Fin p)) = ∏ k : Fin a, p ^ k.val :=
    Finset.prod_congr rfl fun k _ => by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  have h2 : (∏ k : Fin a, Nat.card ((j : Fin k.val) → Fin j.val → Fin p)) =
      ∏ k : Fin a, ∏ j : Fin k.val, p ^ j.val :=
    Finset.prod_congr rfl fun k _ => by
      rw [Nat.card_pi]
      exact Finset.prod_congr rfl fun j _ => by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  have hterm : ∀ k : Fin a, p ^ k.val * (∏ j : Fin k.val, p ^ j.val) =
      p ^ (k.val + ∑ j ∈ Finset.range k.val, j) := by
    intro k
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => j) k.val
  rw [Finset.prod_congr rfl fun k _ => hterm k, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => k + ∑ j ∈ Finset.range k, j) a]
  congr 1
  have h6 := six_mul_pcode_exp a
  omega

lemma g_prime_pow_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    g (p ^ a) ≤ p ^ ((a ^ 3 - a) / 6) := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = p ^ a}
  have hfinS : Finite S := (classes_finite (p ^ a)).to_subtype
  let cb (x : S) : CentralBasis (Quotient.out x.1 : FiniteGrp.{0}) p a :=
    (exists_centralBasis hp a (↥(Quotient.out x.1 : FiniteGrp.{0})) (card_out x.2)).some
  let enc (x : S) : PCode p a := pcode hp (cb x)
  have hinj : Function.Injective enc := by
    intro x y hxy
    have hmul := mulEquiv_H_of_same_pcode hp (cb x) (cb y) hxy a le_rfl
    let eH : (cb x).H a ≃* (cb y).H a :=
      { toEquiv := (evalEquiv hp (cb x) a le_rfl).symm.trans (evalEquiv hp (cb y) a le_rfl)
        map_mul' := hmul }
    have htop_x : (cb x).H a = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ((cb x).hH_card a le_rfl |>.trans (card_out x.2).symm)
    have htop_y : (cb y).H a = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ((cb y).hH_card a le_rfl |>.trans (card_out y.2).symm)
    let ex : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (cb x).H a :=
      Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop_x.symm)
    let ey : (cb y).H a ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      (MulEquiv.subgroupCongr htop_y).trans Subgroup.topEquiv
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv ((ex.trans eH).trans ey))
      _ = y.1 := Quotient.out_eq _
  change S.ncard ≤ _
  rw [← Nat.card_coe_set_eq, ← card_pcode p a]
  exact Nat.card_le_card_of_injective enc hinj

lemma card_le_of_relative_codes {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ g n * Nat.card C := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let : Finite S := (classes_finite n).to_subtype
  let cls (a : A) : S := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let representative (c : Set.range cls) : A := c.property.choose
  let mark (c : Set.range cls) (a : A) (h : cls a = c.val) : C :=
    code a (representative c) (((inducedFunctor FiniteGrp.toGrp).mapIso
      (Classical.choice (Quotient.exact (congrArg Subtype.val
        (h.trans c.property.choose_spec.symm))))).groupIsoToMulEquiv)
  let encode (a : A) : S × C := (cls a, mark ⟨cls a, a, rfl⟩ a rfl)
  have injective : Function.Injective encode := by
    intro a b h
    have hc : cls a = cls b := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    change mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls b, b, rfl⟩ b rfl at hm
    have hr : (⟨cls a, a, rfl⟩ : Set.range cls) = ⟨cls b, b, rfl⟩ := Subtype.ext hc
    have hm' : mark ⟨cls a, a, rfl⟩ a rfl = mark ⟨cls a, a, rfl⟩ b hc.symm := by
      have step (c : Set.range cls) (he : (⟨cls a, a, rfl⟩ : Set.range cls) = c)
          (hb : cls b = c.val) : mark ⟨cls a, a, rfl⟩ b hc.symm = mark c b hb := by
        subst c; rfl
      exact hm.trans (step _ hr rfl).symm
    exact sep _ _ _ _ _ hm'
  change Nat.card A ≤ S.ncard * Nat.card C
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective encode injective

lemma triangular_card (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

set_option maxHeartbeats 800000 in
lemma sharp_parameter_lower {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤ g (2 ^ (d + s)) * 2 ^ (d * d) := by
  let Slot := (Σ i : Fin d, Fin i.val) ⊕ Fin (d - s)
  let Param := Slot → (Fin s → ZMod 2)
  let basis {k : ℕ} (i : Fin k) : Fin k → ZMod 2 := Pi.single i 1
  let entry (t : Param) (i j : Fin d) : Fin s → ZMod 2 :=
    if h : j < i then t (.inl ⟨i, ⟨j.val, h⟩⟩)
    else if i = j then
      if hl : i.val < s then basis ⟨i.val, hl⟩
      else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
    else 0
  let form (t : Param) (a b : Fin d → ZMod 2) : Fin s → ZMod 2 :=
    fun k => ∑ i, ∑ j, a i * b j * entry t i j k
  have form_zero_left (t : Param) (b : Fin d → ZMod 2) : form t 0 b = 0 := by
    funext k; simp [form]
  have form_zero_right (t : Param) (a : Fin d → ZMod 2) : form t a 0 = 0 := by
    funext k; simp [form]
  have form_add_left (t : Param) (a₁ a₂ b : Fin d → ZMod 2) :
      form t (a₁ + a₂) b = form t a₁ b + form t a₂ b := by
    funext k; simp [form, add_mul, Finset.sum_add_distrib]
  have form_add_right (t : Param) (a b₁ b₂ : Fin d → ZMod 2) :
      form t a (b₁ + b₂) = form t a b₁ + form t a b₂ := by
    funext k; simp [form, mul_add, add_mul, Finset.sum_add_distrib]
  have form_neg_left (t : Param) (a b : Fin d → ZMod 2) : form t (-a) b = -form t a b := by
    funext k; simp [form]
  have form_neg_right (t : Param) (a b : Fin d → ZMod 2) : form t a (-b) = -form t a b := by
    funext k; simp [form]
  have double_zero {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 := by
    funext j; exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)
  let Carrier := PProd (Fin d → ZMod 2) (Fin s → ZMod 2)
  have pprod_ext {x y : Carrier} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
    cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
  let equivProd : Carrier ≃ (Fin d → ZMod 2) × (Fin s → ZMod 2) :=
    { toFun := fun x => (x.1, x.2)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let hfin : Finite Carrier := Finite.of_equiv _ equivProd.symm
  let grp (t : Param) : Group Carrier :=
    letI : Mul Carrier := ⟨fun x y => ⟨x.1 + y.1, x.2 + y.2 + form t x.1 y.1⟩⟩
    letI : One Carrier := ⟨⟨0, 0⟩⟩
    letI : Inv Carrier := ⟨fun x => ⟨-x.1, -x.2 + form t x.1 x.1⟩⟩
    { mul_assoc := fun x y z => pprod_ext
        (by change (x.1 + y.1) + z.1 = x.1 + (y.1 + z.1); abel)
        (by change (x.2 + y.2 + form t x.1 y.1) + z.2 + form t (x.1 + y.1) z.1 =
              x.2 + (y.2 + z.2 + form t y.1 z.1) + form t x.1 (y.1 + z.1)
            rw [form_add_left, form_add_right]; abel)
      one_mul := fun x => pprod_ext
        (by change 0 + x.1 = x.1; simp)
        (by change 0 + x.2 + form t 0 x.1 = x.2; simp [form_zero_left])
      mul_one := fun x => pprod_ext
        (by change x.1 + 0 = x.1; simp)
        (by change x.2 + 0 + form t x.1 0 = x.2; simp [form_zero_right])
      inv_mul_cancel := fun x => pprod_ext
        (by change -x.1 + x.1 = 0; abel)
        (by change (-x.2 + form t x.1 x.1) + x.2 + form t (-x.1) x.1 = 0
            rw [form_neg_left]; abel) }
  let bundled (t : Param) : FiniteGrp.{0} :=
    @FiniteGrp.of Carrier (grp t) hfin
  have hord (t : Param) : Nat.card (bundled t) = 2 ^ (d + s) := by
    change Nat.card Carrier = 2 ^ (d + s)
    rw [Nat.card_congr equivProd]
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
  have eval_basis (t : Param) (i j : Fin d) : form t (basis i) (basis j) = entry t i j := by
    funext k
    change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
    simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']
  have entry_fixed (t : Param) (i : Fin s) :
      entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
    simp [entry, i.isLt]
  have entry_upper (t : Param) {i j : Fin d} (h : i < j) : entry t i j = 0 := by
    simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]
  have entry_inj {t u : Param} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
    funext k
    rcases k with ⟨i, j⟩ | k
    · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
      have hj : j' < i := j.isLt
      simpa [entry, hj, j'] using h i j'
    · have hk : s + k.val < d := by have := k.isLt; omega
      let i : Fin d := ⟨s + k.val, hk⟩
      have hi : ¬ i.val < s := by simp [i]
      simpa [entry, hi, i] using h i i
  have comm_eq (t : Param) (x y : bundled t) :
      (⁅x, y⁆ : bundled t) = (⟨0, form t x.1 y.1 - form t y.1 x.1⟩ : Carrier) := by
    rw [commutatorElement_def]
    apply pprod_ext
    · change ((x.1 + y.1) + -x.1) + -y.1 = 0; abel
    · change (((x.2 + y.2 + form t x.1 y.1) + (-x.2 + form t x.1 x.1) + form t (x.1 + y.1) (-x.1))
        + (-y.2 + form t y.1 y.1) + form t ((x.1 + y.1) + -x.1) (-y.1)) =
        form t x.1 y.1 - form t y.1 x.1
      rw [form_add_left, form_neg_right, form_neg_right,
          show (x.1 + y.1) + -x.1 = y.1 by abel, form_neg_right]
      abel
  have sq_eq_of_base (t : Param) {a b : bundled t} (hab : a.1 = b.1) : a * a = b * b := by
    apply pprod_ext
    · change a.1 + a.1 = b.1 + b.1; rw [hab]
    · change a.2 + a.2 + form t a.1 a.1 = b.2 + b.2 + form t b.1 b.1
      rw [double_zero, double_zero, zero_add, zero_add, hab]
  let gen (t : Param) (i : Fin d) : bundled t := ⟨basis i, 0⟩
  let Z (t : Param) (z : Fin s → ZMod 2) : bundled t := ⟨0, z⟩
  have gen_sq (t : Param) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
    apply pprod_ext
    · exact double_zero (basis i)
    · change 0 + 0 + form t (basis i) (basis i) = entry t i i
      rw [zero_add, zero_add, eval_basis]
  have gen_comm (t : Param) (i j : Fin d) (h : j < i) :
      ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
    rw [comm_eq]
    apply pprod_ext
    · rfl
    · change form t (basis i) (basis j) - form t (basis j) (basis i) = entry t i j
      rw [eval_basis, eval_basis, entry_upper t h, sub_zero]
  have Z_add (t : Param) (u v : Fin s → ZMod 2) : Z t (u + v) = Z t u * Z t v := by
    apply pprod_ext
    · change 0 = (0 : Fin d → ZMod 2) + 0; simp
    · change u + v = u + v + form t 0 0; rw [form_zero_left, add_zero]
  let code (a r : Param) (e : bundled a ≃* bundled r) (i : Fin d) : Fin d → ZMod 2 :=
    (e (gen a i)).1
  have sep (a b r : Param) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b := by
    have hb : ∀ i : Fin d, (e (gen a i)).1 = (f (gen b i)).1 := congrFun h
    have hsquare (i : Fin d) : e (Z a (entry a i i)) = f (Z b (entry b i i)) := by
      rw [← gen_sq, ← gen_sq, map_mul, map_mul]
      exact sq_eq_of_base r (hb i)
    have hfix (i : Fin s) : e (Z a (basis i)) = f (Z b (basis i)) := by
      simpa only [entry_fixed a i, entry_fixed b i] using hsquare (Fin.castLE hs i)
    have hagree (w : Fin s → ZMod 2) : e (Z a w) = f (Z b w) := by
      have hz : e (Z a 0) = f (Z b 0) := e.map_one.trans f.map_one.symm
      induction w using Pi.single_induction with
      | zero => exact hz
      | add u v hu hv =>
        calc e (Z a (u + v)) = e (Z a u * Z a v) := congrArg e (Z_add a u v)
          _ = e (Z a u) * e (Z a v) := map_mul e _ _
          _ = f (Z b u) * f (Z b v) := by rw [hu, hv]
          _ = f (Z b u * Z b v) := (map_mul f _ _).symm
          _ = f (Z b (u + v)) := congrArg f (Z_add b u v).symm
      | single i x =>
        have bit : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
        rcases bit x with rfl | rfl
        · simpa only [Pi.single_zero] using hz
        · exact hfix i
    have recover {v w : Fin s → ZMod 2} (hv : e (Z a v) = f (Z b w)) : v = w :=
      congrArg PProd.snd (f.injective ((hagree v).symm.trans hv))
    apply entry_inj
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [entry_upper a hij, entry_upper b hij]
    · exact recover (hsquare i)
    · apply recover
      rw [← gen_comm a i j hji, ← gen_comm b i j hji, map_commutatorElement, map_commutatorElement,
          comm_eq, comm_eq, hb i, hb j]
  have hcount := card_le_of_relative_codes bundled hord code sep
  have hparam : Nat.card Param = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
    change Nat.card (Slot → Fin s → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
    dsimp only [Slot]
    rw [Nat.card_sum, triangular_card, Nat.card_fin]
    congr 2; omega
  rw [hparam] at hcount
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at hcount
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using hcount

lemma higman_converted (m d s : ℕ) (hs : s ≤ d) (horder : d + s = m)
    (hexp : 2 * m ^ 3 + (d * d) * 27 ≤ (s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :
    2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  have count := Nat.pow_le_pow_left (sharp_parameter_lower hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ ((d * d) * 27)) _ (Nat.pow_pos (by decide))
  calc
    2 ^ (2 * m ^ 3) * 2 ^ ((d * d) * 27) = 2 ^ (2 * m ^ 3 + (d * d) * 27) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((s * (d * (d - 1) / 2 + d - s)) * 27 + 12 * m ^ 2) :=
      Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (g (2 ^ m) ^ 27 * 2 ^ ((d * d) * 27)) * 2 ^ (12 * m ^ 2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

lemma higman_lower :
    ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  intro m hm
  let k := m / 3 - 1
  have cases_m : m = 3 * (k + 1) ∨ m = 3 * (k + 1) + 1 ∨ m = 3 * (k + 1) + 2 := by
    dsimp [k]; omega
  have teven (u : ℕ) : (2 * u) * (2 * u - 1) / 2 = u * (2 * u - 1) := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have todd (u : ℕ) : (2 * u + 1) * (2 * u + 1 - 1) / 2 = (2 * u + 1) * u := by
    rw [show 2 * u + 1 - 1 = 2 * u by omega,
        show (2 * u + 1) * (2 * u) = (2 * u + 1) * u * 2 by ring,
        Nat.mul_div_cancel _ (by decide)]
  have even_pred : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rcases cases_m with h | h | h
  · apply higman_converted m (2 * (k + 1)) (k + 1) (by omega) (by omega)
    rw [h, teven, even_pred,
        show (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 1) =
          (k + 1) * (2 * k + 1) + (k + 1) by omega]
    exact le_of_eq (by ring)
  · apply higman_converted m (2 * (k + 1)) (k + 2) (by omega) (by omega)
    rw [h, teven, even_pred,
        show (k + 1) * (2 * k + 1) + 2 * (k + 1) - (k + 2) =
          (k + 1) * (2 * k + 1) + k by omega]
    exact Nat.le.intro (k := 27 * k + 10) (by ring)
  · apply higman_converted m (2 * (k + 1) + 1) (k + 2) (by omega) (by omega)
    rw [h, todd,
        show (2 * (k + 1) + 1) * (k + 1) + (2 * (k + 1) + 1) - (k + 2) =
          (2 * (k + 1) + 1) * (k + 1) + (k + 1) by omega]
    exact Nat.le.intro (k := 18 * k + 23) (by ring)



/-- A finite group `Q` with a `CentralBasis` of length `a` has at most `|M| ^ a` homomorphisms into `M`. -/
lemma card_monoidHom_le_of_centralBasis {Q M : Type} [Group Q] [Finite Q] [Group M] [Finite M]
    {q a : ℕ} (hQ : Nat.card Q = q ^ a) (cb : CentralBasis Q q a) :
    Nat.card (Q →* M) ≤ (Nat.card M) ^ a := by
  classical
  have htop : cb.H a = ⊤ :=
    Subgroup.eq_top_of_card_eq _ ((cb.hH_card a le_rfl).trans hQ.symm)
  have hgen : Subgroup.closure {g : Q | ∃ i : Fin a, cb.x i = g} = ⊤ := by
    have hset : {g : Q | ∃ i : Fin a, i.val < a ∧ cb.x i = g} =
        {g : Q | ∃ i : Fin a, cb.x i = g} := by
      ext g
      simp only [Set.mem_setOf_eq]
      exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩⟩
    rw [← hset, ← cb.hH_eq a le_rfl, htop]
  let ev : (Q →* M) → (Fin a → M) := fun φ i => φ (cb.x i)
  have hinj : Function.Injective ev := by
    intro φ₁ φ₂ h
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro g ⟨i, rfl⟩
    exact congrFun h i
  haveI : Finite (Q →* M) := Finite.of_injective ev hinj
  calc Nat.card (Q →* M) ≤ Nat.card (Fin a → M) := Nat.card_le_card_of_injective ev hinj
    _ = (Nat.card M) ^ a := by rw [Nat.card_fun, Nat.card_fin]

/-- A finite `p`-group `P` of order `p ^ b` has `|MulAut P| ≤ (p ^ b) ^ b`. -/
lemma card_mulAut_le_pow_of_prime_pow {P : Type} [Group P] [Finite P]
    {p b : ℕ} (hp : p.Prime) (hP : Nat.card P = p ^ b) :
    Nat.card (MulAut P) ≤ (p ^ b) ^ b := by
  classical
  obtain ⟨cb⟩ := exists_centralBasis hp b P hP
  have hinj : Function.Injective (fun α : MulAut P => α.toMonoidHom) :=
    fun _ _ h => MulEquiv.ext (fun x => DFunLike.congr_fun h x)
  haveI : Finite (P →* P) := by
    let ev : (P →* P) → (Fin b → P) := fun φ i => φ (cb.x i)
    have htop : cb.H b = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ((cb.hH_card b le_rfl).trans hP.symm)
    have hgen : Subgroup.closure {g : P | ∃ i : Fin b, cb.x i = g} = ⊤ := by
      have hset : {g : P | ∃ i : Fin b, i.val < b ∧ cb.x i = g} =
          {g : P | ∃ i : Fin b, cb.x i = g} := by
        ext g
        simp only [Set.mem_setOf_eq]
        exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩⟩
      rw [← hset, ← cb.hH_eq b le_rfl, htop]
    exact Finite.of_injective ev (fun φ₁ φ₂ h =>
      MonoidHom.eq_of_eqOn_dense hgen (by rintro g ⟨i, rfl⟩; exact congrFun h i))
  calc Nat.card (MulAut P) ≤ Nat.card (P →* P) :=
        Nat.card_le_card_of_injective (fun α : MulAut P => α.toMonoidHom) hinj
    _ ≤ (Nat.card P) ^ b := card_monoidHom_le_of_centralBasis hP cb
    _ = (p ^ b) ^ b := by rw [hP]

/-- Every group `G` of order `q ^ a * p ^ b` (`q ^ a < p`, primes `q, p`) splits as `P ⋊ Q`
with normal Sylow `p`-subgroup `P` of order `p ^ b` and Sylow `q`-subgroup `Q` of order `q ^ a`. -/
lemma exists_normal_sylow_complement {G : Type} [Group G] [Finite G]
    {q p a b : ℕ} (hq : q.Prime) (hp : p.Prime) (ha : 1 ≤ a) (hlt : q ^ a < p)
    (hG : Nat.card G = q ^ a * p ^ b) :
    ∃ (P Q : Subgroup G), P.Normal ∧ Nat.card P = p ^ b ∧ Nat.card Q = q ^ a ∧
      Function.Bijective (fun x : P × Q => (x.1 : G) * (x.2 : G)) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hqp : q < p := lt_of_le_of_lt (le_self_pow₀ hq.one_le (by omega)) hlt
  have hpq_ne : p ≠ q := ne_of_gt hqp
  have hfac_p : (q ^ a * p ^ b).factorization p = b := by
    rw [Nat.factorization_mul (pow_ne_zero a hq.ne_zero) (pow_ne_zero b hp.ne_zero),
      Finsupp.add_apply, hq.factorization_pow, hp.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply, if_neg hpq_ne.symm, if_pos rfl, zero_add]
  have hfac_q : (q ^ a * p ^ b).factorization q = a := by
    rw [Nat.factorization_mul (pow_ne_zero a hq.ne_zero) (pow_ne_zero b hp.ne_zero),
      Finsupp.add_apply, hq.factorization_pow, hp.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg hpq_ne, add_zero]
  let SP : Sylow p G := default
  let SQ : Sylow q G := default
  have hSP_card : Nat.card SP = p ^ b := by rw [SP.card_eq_multiplicity, hG, hfac_p]
  have hSQ_card : Nat.card SQ = q ^ a := by rw [SQ.card_eq_multiplicity, hG, hfac_q]
  have hSP_idx : SP.index = q ^ a := by
    have hm := Subgroup.index_mul_card (SP : Subgroup G)
    change SP.index * Nat.card SP = Nat.card G at hm
    rw [hSP_card, hG] at hm
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos b) hm
  have hnP : Nat.card (Sylow p G) = 1 := by
    have hdvd : Nat.card (Sylow p G) ∣ q ^ a := hSP_idx ▸ SP.card_dvd_index
    have hle : Nat.card (Sylow p G) ≤ q ^ a := Nat.le_of_dvd (pow_pos hq.pos a) hdvd
    have hmod := _root_.card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_le_of_lt hle hlt),
      Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact hmod
  have hP_norm : (SP : Subgroup G).Normal := by
    constructor
    intro g hg z
    let P2 : Subgroup G := (SP : Subgroup G).map (MulAut.conj z).toMonoidHom
    have hP2card : Nat.card P2 = p ^ (Nat.card G).factorization p := by
      rw [hG, hfac_p, ← hSP_card]
      exact Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj z).injective).toEquiv.symm
    have hsub : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hnP).1
    have heq : P2 = (SP : Subgroup G) :=
      congrArg Sylow.toSubgroup (hsub.elim (Sylow.ofCard P2 hP2card) SP)
    rw [← heq]
    exact ⟨g, hg, rfl⟩
  let P : Subgroup G := (SP : Subgroup G)
  let Q : Subgroup G := (SQ : Subgroup G)
  have hP_card : Nat.card P = p ^ b := hSP_card
  have hQ_card : Nat.card Q = q ^ a := hSQ_card
  have hcop : Nat.Coprime (p ^ b) (q ^ a) :=
    ((hp.coprime_iff_not_dvd.mpr (fun hd => hpq_ne ((hq.dvd_iff_eq hp.ne_one).mp hd).symm)).pow b a)
  have hdisj : ∀ g : G, g ∈ P → g ∈ Q → g = 1 := by
    intro g hgP hgQ
    have h1 : orderOf g ∣ p ^ b := by
      have hd := orderOf_dvd_natCard (⟨g, hgP⟩ : P)
      rw [hP_card] at hd
      simpa [Subgroup.orderOf_coe] using hd
    have h2 : orderOf g ∣ q ^ a := by
      have hd := orderOf_dvd_natCard (⟨g, hgQ⟩ : Q)
      rw [hQ_card] at hd
      simpa [Subgroup.orderOf_coe] using hd
    have hgcd : orderOf g ∣ Nat.gcd (p ^ b) (q ^ a) := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hgcd
    exact orderOf_eq_one_iff.mp hgcd
  let φ : P × Q → G := fun x => x.1.1 * x.2.1
  have hinj : Function.Injective φ := by
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
    have h' : h₁.1 * k₁.1 = h₂.1 * k₂.1 := heq
    have hdiff : h₂.1⁻¹ * h₁.1 = k₂.1 * k₁.1⁻¹ := by
      calc h₂.1⁻¹ * h₁.1
          = h₂.1⁻¹ * (h₁.1 * k₁.1) * k₁.1⁻¹ := by group
        _ = h₂.1⁻¹ * (h₂.1 * k₂.1) * k₁.1⁻¹ := by rw [h']
        _ = k₂.1 * k₁.1⁻¹ := by group
    have hmemP : h₂.1⁻¹ * h₁.1 ∈ P := Subgroup.mul_mem _ (Subgroup.inv_mem _ h₂.2) h₁.2
    have hmemQ : h₂.1⁻¹ * h₁.1 ∈ Q := by
      rw [hdiff]
      exact Subgroup.mul_mem _ k₂.2 (Subgroup.inv_mem _ k₁.2)
    have h1 : h₂.1⁻¹ * h₁.1 = 1 := hdisj _ hmemP hmemQ
    have h2 : k₂.1 * k₁.1⁻¹ = 1 := hdiff.symm.trans h1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · calc h₁.1 = h₂.1 * (h₂.1⁻¹ * h₁.1) := by group
        _ = h₂.1 * 1 := by rw [h1]
        _ = h₂.1 := mul_one _
    · calc k₁.1 = (k₂.1 * k₁.1⁻¹)⁻¹ * k₂.1 := by group
        _ = 1⁻¹ * k₂.1 := by rw [h2]
        _ = k₂.1 := by simp
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype P := Fintype.ofFinite P
  letI : Fintype Q := Fintype.ofFinite Q
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hP_card, hQ_card, hG, Nat.mul_comm]
  exact ⟨P, Q, hP_norm, hP_card, hQ_card, hbij⟩

/-- Two split semidirect products `P₁ ⋊ Q₁` and `P₂ ⋊ Q₂` with matching conjugation actions are isomorphic. -/
lemma semidirect_mulEquiv_of_same_action {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (P₁ Q₁ : Subgroup G₁) [hP₁ : P₁.Normal]
    (hbij₁ : Function.Bijective (fun x : P₁ × Q₁ => (x.1 : G₁) * (x.2 : G₁)))
    (P₂ Q₂ : Subgroup G₂) [hP₂ : P₂.Normal]
    (hbij₂ : Function.Bijective (fun x : P₂ × Q₂ => (x.1 : G₂) * (x.2 : G₂)))
    (eP : P₁ ≃* P₂) (eQ : Q₁ ≃* Q₂)
    (hact : ∀ (k : Q₁) (h : P₁),
      (eP ⟨(k : G₁) * (h : G₁) * (k : G₁)⁻¹, hP₁.conj_mem _ h.2 k.1⟩ : G₂) =
        (eQ k : G₂) * (eP h : G₂) * (eQ k : G₂)⁻¹) :
    Nonempty (G₁ ≃* G₂) := by
  let eqv₁ : P₁ × Q₁ ≃ G₁ := Equiv.ofBijective _ hbij₁
  let eqv₂ : P₂ × Q₂ ≃ G₂ := Equiv.ofBijective _ hbij₂
  let e : G₁ ≃ G₂ := eqv₁.symm.trans ((eP.toEquiv.prodCongr eQ.toEquiv).trans eqv₂)
  have he_mk (h : P₁) (k : Q₁) : e ((h : G₁) * (k : G₁)) = (eP h : G₂) * (eQ k : G₂) := by
    change eqv₂ ((eP.toEquiv.prodCongr eQ.toEquiv) (eqv₁.symm (eqv₁ (h, k)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨{ toEquiv := e, map_mul' := ?_ }⟩
  intro g₁ g₂
  obtain ⟨⟨h₁, k₁⟩, rfl⟩ := eqv₁.surjective g₁
  obtain ⟨⟨h₂, k₂⟩, rfl⟩ := eqv₁.surjective g₂
  change e (((h₁ : G₁) * (k₁ : G₁)) * ((h₂ : G₁) * (k₂ : G₁))) =
    e ((h₁ : G₁) * (k₁ : G₁)) * e ((h₂ : G₁) * (k₂ : G₁))
  let c : P₁ := ⟨(k₁ : G₁) * (h₂ : G₁) * (k₁ : G₁)⁻¹, hP₁.conj_mem _ h₂.2 k₁.1⟩
  have hmul : ((h₁ : G₁) * (k₁ : G₁)) * ((h₂ : G₁) * (k₂ : G₁)) =
      ((h₁ * c : P₁) : G₁) * ((k₁ * k₂ : Q₁) : G₁) := by
    simp only [Subgroup.coe_mul, c]
    group
  rw [hmul, he_mk, he_mk, he_mk, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
    hact k₁ h₂]
  group

/-- For primes `q, p` with `1 ≤ a`, `q ^ a < p`:
`g (q ^ a * p ^ b) ≤ q ^ ((a ^ 3 - a) / 6) * p ^ ((b ^ 3 - b) / 6) * (p ^ b) ^ (a * b)`. -/
lemma g_prime_pow_mul_prime_pow_le {q p a b : ℕ}
    (hq : q.Prime) (hp : p.Prime) (ha : 1 ≤ a) (hlt : q ^ a < p) :
    Erdos1160.g (q ^ a * p ^ b) ≤
      q ^ ((a ^ 3 - a) / 6) * p ^ ((b ^ 3 - b) / 6) * (p ^ b) ^ (a * b) := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = q ^ a * p ^ b}
  set CP := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = p ^ b}
  set CQ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = q ^ a}
  haveI : Finite S := (classes_finite (q ^ a * p ^ b)).to_subtype
  haveI : Finite CP := (classes_finite (p ^ b)).to_subtype
  haveI : Finite CQ := (classes_finite (q ^ a)).to_subtype
  let repP (c : CP) : FiniteGrp.{0} := Quotient.out c.1
  let repQ (c : CQ) : FiniteGrp.{0} := Quotient.out c.1
  have hdecomp : ∀ x : S,
      ∃ (P Q : Subgroup (Quotient.out x.1 : FiniteGrp.{0})),
        P.Normal ∧ Nat.card P = p ^ b ∧ Nat.card Q = q ^ a ∧
        Function.Bijective (fun z : P × Q =>
          (z.1 : (Quotient.out x.1 : FiniteGrp.{0})) * (z.2 : (Quotient.out x.1 : FiniteGrp.{0}))) :=
    fun x => exists_normal_sylow_complement hq hp ha hlt (card_out x.2)
  let Psub (x : S) : Subgroup (Quotient.out x.1 : FiniteGrp.{0}) := (hdecomp x).choose
  let Qsub (x : S) : Subgroup (Quotient.out x.1 : FiniteGrp.{0}) := (hdecomp x).choose_spec.choose
  have hPnorm (x : S) : (Psub x).Normal := (hdecomp x).choose_spec.choose_spec.1
  have hPcard (x : S) : Nat.card (Psub x) = p ^ b := (hdecomp x).choose_spec.choose_spec.2.1
  have hQcard (x : S) : Nat.card (Qsub x) = q ^ a := (hdecomp x).choose_spec.choose_spec.2.2.1
  have hbij (x : S) := (hdecomp x).choose_spec.choose_spec.2.2.2
  let clsP (x : S) : CP :=
    ⟨Quotient.mk _ (FiniteGrp.of (Psub x)), FiniteGrp.of (Psub x), hPcard x, rfl⟩
  let clsQ (x : S) : CQ :=
    ⟨Quotient.mk _ (FiniteGrp.of (Qsub x)), FiniteGrp.of (Qsub x), hQcard x, rfl⟩
  let eqvP (x : S) : Psub x ≃* repP (clsP x) := by
    have hi : Nonempty (repP (clsP x) ≅ FiniteGrp.of (Psub x)) :=
      Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Psub x))
    exact (nonempty_mulEquiv_of_iso hi.some.symm).some
  let eqvQ (x : S) : Qsub x ≃* repQ (clsQ x) := by
    have hi : Nonempty (repQ (clsQ x) ≅ FiniteGrp.of (Qsub x)) :=
      Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (Qsub x))
    exact (nonempty_mulEquiv_of_iso hi.some.symm).some
  let actHom (x : S) : Qsub x →* MulAut (Psub x) :=
    letI : (Psub x).Normal := hPnorm x
    { toFun := fun k =>
        { toFun := fun h => ⟨k.1 * h.1 * k.1⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.2 k.1⟩
          invFun := fun h => ⟨k.1⁻¹ * h.1 * k.1, by simpa using Subgroup.Normal.conj_mem inferInstance _ h.2 k.1⁻¹⟩
          left_inv := fun h => Subtype.ext (by show k.1⁻¹ * (k.1 * h.1 * k.1⁻¹) * k.1 = h.1; group)
          right_inv := fun h => Subtype.ext (by show k.1 * (k.1⁻¹ * h.1 * k.1) * k.1⁻¹ = h.1; group)
          map_mul' := fun u v => Subtype.ext (by
            show k.1 * (u.1 * v.1) * k.1⁻¹ = (k.1 * u.1 * k.1⁻¹) * (k.1 * v.1 * k.1⁻¹); group) }
      map_one' := MulEquiv.ext (fun h => Subtype.ext (by show (1 : (Quotient.out x.1 : FiniteGrp.{0})) * h.1 * 1⁻¹ = h.1; group))
      map_mul' := fun k₁ k₂ => MulEquiv.ext (fun h => Subtype.ext (by
        show (k₁.1 * k₂.1) * h.1 * (k₁.1 * k₂.1)⁻¹ = k₁.1 * (k₂.1 * h.1 * k₂.1⁻¹) * k₁.1⁻¹; group)) }
  let conjAutEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B) : MulAut A →* MulAut B :=
    { toFun := fun α => e.symm.trans (α.trans e)
      map_one' := MulEquiv.ext (fun b => by simp)
      map_mul' := fun α β => MulEquiv.ext (fun b => by simp) }
  let code (x : S) : (c : CP × CQ) × (repQ c.2 →* MulAut (repP c.1)) :=
    ⟨(clsP x, clsQ x), (conjAutEquiv (eqvP x)).comp ((actHom x).comp (eqvQ x).symm.toMonoidHom)⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    have hc : (clsP x, clsQ x) = (clsP y, clsQ y) := congrArg Sigma.fst hxy
    have hcP : clsP x = clsP y := congrArg Prod.fst hc
    have hcQ : clsQ x = clsQ y := congrArg Prod.snd hc
    have hact_heq : HEq (code x).2 (code y).2 := by rw [hxy]
    let ePy : Psub y ≃* repP (clsP x) := (eqvP y).trans (hcP ▸ MulEquiv.refl _)
    let eQy : Qsub y ≃* repQ (clsQ x) := (eqvQ y).trans (hcQ ▸ MulEquiv.refl _)
    have hact_eq :
        (conjAutEquiv (eqvP x)).comp ((actHom x).comp (eqvQ x).symm.toMonoidHom) =
        (conjAutEquiv ePy).comp ((actHom y).comp eQy.symm.toMonoidHom) := by
      have step : ∀ (cP' : CP) (cQ' : CQ) (hP' : clsP x = cP') (hQ' : clsQ x = cQ')
          (ep : Psub y ≃* repP cP') (eq_ : Qsub y ≃* repQ cQ'),
          HEq ((conjAutEquiv (eqvP x)).comp ((actHom x).comp (eqvQ x).symm.toMonoidHom))
              ((conjAutEquiv ep).comp ((actHom y).comp eq_.symm.toMonoidHom)) →
          (conjAutEquiv (eqvP x)).comp ((actHom x).comp (eqvQ x).symm.toMonoidHom) =
            (conjAutEquiv (ep.trans (hP' ▸ MulEquiv.refl _))).comp
              ((actHom y).comp (eq_.trans (hQ' ▸ MulEquiv.refl _)).symm.toMonoidHom) := by
        rintro _ _ rfl rfl ep eq_ h
        apply MonoidHom.ext; intro k
        apply MulEquiv.ext; intro h'
        exact congrArg (fun φ => (φ k) h') (eq_of_heq h)
      exact step (clsP y) (clsQ y) hcP hcQ (eqvP y) (eqvQ y) hact_heq
    let eP : Psub x ≃* Psub y := (eqvP x).trans ePy.symm
    let eQ : Qsub x ≃* Qsub y := (eqvQ x).trans eQy.symm
    have hact_xy : ∀ (k : Qsub x) (h : Psub x),
        (eP ⟨k.1 * h.1 * k.1⁻¹, (hPnorm x).conj_mem _ h.2 k.1⟩ : (Quotient.out y.1 : FiniteGrp.{0})) =
          (eQ k : (Quotient.out y.1 : FiniteGrp.{0})) * (eP h : (Quotient.out y.1 : FiniteGrp.{0})) *
            (eQ k : (Quotient.out y.1 : FiniteGrp.{0}))⁻¹ := by
      intro k h
      have h1 := congrArg (fun φ => (φ (eqvQ x k)) (eqvP x h)) hact_eq
      have h2 := congrArg (fun u => (ePy.symm u : (Quotient.out y.1 : FiniteGrp.{0}))) h1
      simpa [conjAutEquiv, actHom, eP, eQ] using h2
    letI : (Psub x).Normal := hPnorm x
    letI : (Psub y).Normal := hPnorm y
    obtain ⟨eG⟩ := semidirect_mulEquiv_of_same_action (Psub x) (Qsub x) (hbij x)
      (Psub y) (Qsub y) (hbij y) eP eQ hact_xy
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound (finiteGrp_iso_of_mulEquiv eG)
      _ = y.1 := Quotient.out_eq _
  have hfiber (c : CP × CQ) :
      Nat.card (repQ c.2 →* MulAut (repP c.1)) ≤ (p ^ b) ^ (a * b) := by
    have hQc : Nat.card (repQ c.2) = q ^ a := card_out c.2.2
    have hPc : Nat.card (repP c.1) = p ^ b := card_out c.1.2
    obtain ⟨cbQ⟩ := exists_centralBasis hq a (↥(repQ c.2)) hQc
    haveI : Finite (MulAut (repP c.1)) := inferInstance
    calc Nat.card (repQ c.2 →* MulAut (repP c.1))
        ≤ (Nat.card (MulAut (repP c.1))) ^ a := card_monoidHom_le_of_centralBasis hQc cbQ
      _ ≤ ((p ^ b) ^ b) ^ a := Nat.pow_le_pow_left (card_mulAut_le_pow_of_prime_pow hp hPc) a
      _ = (p ^ b) ^ (a * b) := by rw [← pow_mul, Nat.mul_comm b a]
  haveI : ∀ c : CP × CQ, Finite (repQ c.2 →* MulAut (repP c.1)) := fun c => by
    have hQc : Nat.card (repQ c.2) = q ^ a := card_out c.2.2
    obtain ⟨cbQ⟩ := exists_centralBasis hq a (↥(repQ c.2)) hQc
    have htop : cbQ.H a = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ((cbQ.hH_card a le_rfl).trans hQc.symm)
    have hgen : Subgroup.closure {g : repQ c.2 | ∃ i : Fin a, cbQ.x i = g} = ⊤ := by
      have hset : {g : repQ c.2 | ∃ i : Fin a, i.val < a ∧ cbQ.x i = g} =
          {g : repQ c.2 | ∃ i : Fin a, cbQ.x i = g} := by
        ext g; simp only [Set.mem_setOf_eq]
        exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩⟩
      rw [← hset, ← cbQ.hH_eq a le_rfl, htop]
    exact Finite.of_injective (fun φ : repQ c.2 →* MulAut (repP c.1) => fun i : Fin a => φ (cbQ.x i))
      (fun φ₁ φ₂ h => MonoidHom.eq_of_eqOn_dense hgen (by rintro g ⟨i, rfl⟩; exact congrFun h i))
  letI : Fintype (CP × CQ) := Fintype.ofFinite _
  letI : ∀ c : CP × CQ, Fintype (repQ c.2 →* MulAut (repP c.1)) := fun _ => Fintype.ofFinite _
  have hcard_le : Nat.card S ≤ Nat.card CP * Nat.card CQ * (p ^ b) ^ (a * b) := by
    calc Nat.card S
        ≤ Nat.card ((c : CP × CQ) × (repQ c.2 →* MulAut (repP c.1))) :=
          Nat.card_le_card_of_injective code hinj
      _ = ∑ c : CP × CQ, Nat.card (repQ c.2 →* MulAut (repP c.1)) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
          refine Finset.sum_congr rfl fun c _ => (Nat.card_eq_fintype_card).symm
      _ ≤ ∑ _c : CP × CQ, (p ^ b) ^ (a * b) := Finset.sum_le_sum fun c _ => hfiber c
      _ = Fintype.card (CP × CQ) * (p ^ b) ^ (a * b) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Nat.card CP * Nat.card CQ * (p ^ b) ^ (a * b) := by
          rw [← Nat.card_eq_fintype_card, Nat.card_prod]
  have hS_eq : Erdos1160.g (q ^ a * p ^ b) = Nat.card S := by
    rw [Erdos1160.g, Nat.card_coe_set_eq]
  have hCP_eq : Erdos1160.g (p ^ b) = Nat.card CP := by
    rw [Erdos1160.g, Nat.card_coe_set_eq]
  have hCQ_eq : Erdos1160.g (q ^ a) = Nat.card CQ := by
    rw [Erdos1160.g, Nat.card_coe_set_eq]
  rw [hS_eq]
  calc Nat.card S
      ≤ Erdos1160.g (p ^ b) * Erdos1160.g (q ^ a) * (p ^ b) ^ (a * b) := by
        rw [hCP_eq, hCQ_eq]; exact hcard_le
    _ = Erdos1160.g (q ^ a) * Erdos1160.g (p ^ b) * (p ^ b) ^ (a * b) := by
        rw [Nat.mul_comm (Erdos1160.g (p ^ b))]
    _ ≤ q ^ ((a ^ 3 - a) / 6) * p ^ ((b ^ 3 - b) / 6) * (p ^ b) ^ (a * b) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (g_prime_pow_le hq a) (g_prime_pow_le hp b))

/-- Unified Higman domination for every `q ^ a * p ^ b < 2 ^ m` with primes `q, p`,
`1 ≤ a`, `1 ≤ b`, `q ^ a < p`, and `5 ≤ p`. -/
lemma g_prime_pow_mul_prime_pow_le_higman :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q p a b : ℕ,
      q.Prime → p.Prime → 1 ≤ a → 1 ≤ b → q ^ a < p → 5 ≤ p →
      q ^ a * p ^ b < 2 ^ m →
      Erdos1160.g (q ^ a * p ^ b) ≤ 2 ^ (m - 1) * Erdos1160.g (2 ^ (m - 2)) := by
  refine Filter.eventually_atTop.mpr ⟨200, fun m hm q p a b hq hp ha hb hlt hp5 hbound => ?_⟩
  have hpb_lt : p ^ b < 2 ^ m :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos hq.pos a)) hbound
  have hqa2_lt : (q ^ a) ^ 2 < 2 ^ m := by
    calc (q ^ a) ^ 2 = q ^ a * q ^ a := sq (q ^ a)
      _ ≤ q ^ a * p := Nat.mul_le_mul_left _ hlt.le
      _ ≤ q ^ a * p ^ b := Nat.mul_le_mul_left _ (le_self_pow₀ hp.one_le (by omega))
      _ < 2 ^ m := hbound
  have h9b : 9 * b ≤ 4 * m := by
    have h5b : 5 ^ b < 2 ^ m := lt_of_le_of_lt (Nat.pow_le_pow_left hp5 b) hpb_lt
    have hpow4 : (5 ^ b) ^ 4 < (2 ^ m) ^ 4 := Nat.pow_lt_pow_left h5b (by decide)
    have h29 : (2 : ℕ) ^ 9 < 5 ^ 4 := by decide
    have h2_9b : 2 ^ (9 * b) < 2 ^ (4 * m) := calc
      2 ^ (9 * b) = (2 ^ 9) ^ b := pow_mul 2 9 b
      _ ≤ (5 ^ 4) ^ b := Nat.pow_le_pow_left h29.le b
      _ = (5 ^ b) ^ 4 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 b]
      _ < (2 ^ m) ^ 4 := hpow4
      _ = 2 ^ (4 * m) := by rw [← pow_mul, Nat.mul_comm m 4]
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2_9b)
  have hab1 : a * (b + 1) ≤ m := by
    have h2q : 2 ^ a ≤ q ^ a := Nat.pow_le_pow_left hq.two_le a
    have h2ab : 2 ^ (a * (b + 1)) < 2 ^ m := calc
      2 ^ (a * (b + 1)) = 2 ^ (a + a * b) := by congr 1; ring
      _ = 2 ^ a * (2 ^ a) ^ b := by rw [pow_add, pow_mul]
      _ ≤ q ^ a * (q ^ a) ^ b :=
        Nat.mul_le_mul h2q (Nat.pow_le_pow_left h2q b)
      _ ≤ q ^ a * p ^ b :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le b)
      _ < 2 ^ m := hbound
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2ab)
  have hab_le : a * b ≤ m := by
    calc a * b ≤ a * (b + 1) := Nat.mul_le_mul_left a (Nat.le_succ b)
      _ ≤ m := hab1
  have hqa12 : (q ^ ((a ^ 3 - a) / 6)) ^ 12 ≤ 2 ^ (m * a ^ 2) := by
    have hexp : (a ^ 3 - a) / 6 * 12 ≤ 2 * a ^ 3 := by
      have h6 : (a ^ 3 - a) / 6 * 6 ≤ a ^ 3 :=
        (Nat.div_mul_le_self _ 6).trans (Nat.sub_le _ _)
      omega
    calc (q ^ ((a ^ 3 - a) / 6)) ^ 12
        = q ^ ((a ^ 3 - a) / 6 * 12) := (pow_mul _ _ _).symm
      _ ≤ q ^ (2 * a ^ 3) := Nat.pow_le_pow_right hq.pos hexp
      _ = ((q ^ a) ^ 2) ^ (a ^ 2) := by rw [← pow_mul (q ^ a), ← pow_mul q]; congr 1; ring
      _ ≤ (2 ^ m) ^ (a ^ 2) := Nat.pow_le_pow_left hqa2_lt.le _
      _ = 2 ^ (m * a ^ 2) := (pow_mul _ _ _).symm
  have hpb12 : (p ^ ((b ^ 3 - b) / 6)) ^ 12 ≤ 2 ^ (2 * m * b ^ 2) := by
    have hexp : (b ^ 3 - b) / 6 * 12 ≤ 2 * b ^ 3 := by
      have h6 : (b ^ 3 - b) / 6 * 6 ≤ b ^ 3 :=
        (Nat.div_mul_le_self _ 6).trans (Nat.sub_le _ _)
      omega
    calc (p ^ ((b ^ 3 - b) / 6)) ^ 12
        = p ^ ((b ^ 3 - b) / 6 * 12) := (pow_mul _ _ _).symm
      _ ≤ p ^ (2 * b ^ 3) := Nat.pow_le_pow_right hp.pos hexp
      _ = (p ^ b) ^ (2 * b ^ 2) := by rw [← pow_mul p]; congr 1; ring
      _ ≤ (2 ^ m) ^ (2 * b ^ 2) := Nat.pow_le_pow_left hpb_lt.le _
      _ = 2 ^ (2 * m * b ^ 2) := by rw [← pow_mul 2]; congr 1; ring
  have haut12 : ((p ^ b) ^ (a * b)) ^ 12 ≤ 2 ^ (12 * m ^ 2) := by
    calc ((p ^ b) ^ (a * b)) ^ 12
        ≤ ((2 ^ m) ^ (a * b)) ^ 12 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hpb_lt.le _) 12
      _ = 2 ^ (12 * (m * (a * b))) := by rw [← pow_mul 2, ← pow_mul 2, Nat.mul_comm _ 12]
      _ ≤ 2 ^ (12 * m ^ 2) := by
          apply Nat.pow_le_pow_right (by decide)
          have : m * (a * b) ≤ m * m := Nat.mul_le_mul_left m hab_le
          nlinarith
  have hg12 : Erdos1160.g (q ^ a * p ^ b) ^ 12 ≤ 2 ^ (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2) := by
    calc Erdos1160.g (q ^ a * p ^ b) ^ 12
        ≤ (q ^ ((a ^ 3 - a) / 6) * p ^ ((b ^ 3 - b) / 6) * (p ^ b) ^ (a * b)) ^ 12 :=
          Nat.pow_le_pow_left (g_prime_pow_mul_prime_pow_le hq hp ha hlt) 12
      _ = (q ^ ((a ^ 3 - a) / 6)) ^ 12 * (p ^ ((b ^ 3 - b) / 6)) ^ 12 * ((p ^ b) ^ (a * b)) ^ 12 := by
          rw [mul_pow, mul_pow]
      _ ≤ 2 ^ (m * a ^ 2) * 2 ^ (2 * m * b ^ 2) * 2 ^ (12 * m ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hqa12 hpb12) haut12
      _ = 2 ^ (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2) := by rw [← pow_add, ← pow_add]
  have hexp : 27 * (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2) + 144 * (m - 2) ^ 2 ≤
      24 * (m - 2) ^ 3 := by
    let t := m - 2
    have hm_eq : m = t + 2 := by omega
    have ht : 198 ≤ t := by omega
    have ht1 : 198 * t ≤ t ^ 2 := by
      have : t ^ 2 = t * t := by ring
      nlinarith
    have ht2 : 198 * t ^ 2 ≤ t ^ 3 := by
      have : t ^ 3 = t * t ^ 2 := by ring
      nlinarith
    have hm2 : m ^ 2 = t ^ 2 + 4 * t + 4 := by rw [hm_eq]; ring
    have hm3 : m ^ 3 = t ^ 3 + 6 * t ^ 2 + 12 * t + 8 := by rw [hm_eq]; ring
    have hmcub : m * m ^ 2 = m ^ 3 := by ring
    rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
    · have h2a : 2 * a ≤ m := by linarith
      have h4a2 : 4 * (m * a ^ 2) ≤ m ^ 3 := by
        have hsq : (2 * a) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h2a 2
        have hmul : m * (2 * a) ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_left m hsq
        have hrew : 4 * (m * a ^ 2) = m * (2 * a) ^ 2 := by ring
        omega
      change 27 * (m * a ^ 2 + 2 * m * 1 ^ 2 + 12 * m ^ 2) + 144 * t ^ 2 ≤ 24 * t ^ 3
      omega
    · have h3a : 3 * a ≤ m := by
        have : 3 * a ≤ a * (b + 1) := by nlinarith
        omega
      have h9a2 : 9 * (m * a ^ 2) ≤ m ^ 3 := by
        have hsq : (3 * a) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h3a 2
        have hmul : m * (3 * a) ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_left m hsq
        have hrew : 9 * (m * a ^ 2) = m * (3 * a) ^ 2 := by ring
        omega
      have h81b2 : 81 * (m * b ^ 2) ≤ 16 * m ^ 3 := by
        have hsq : (9 * b) ^ 2 ≤ (4 * m) ^ 2 := Nat.pow_le_pow_left h9b 2
        have hsq' : (9 * b) ^ 2 ≤ 16 * m ^ 2 := by
          have : (4 * m) ^ 2 = 16 * m ^ 2 := by ring
          omega
        have hmul : m * (9 * b) ^ 2 ≤ m * (16 * m ^ 2) := Nat.mul_le_mul_left m hsq'
        have hrew1 : 81 * (m * b ^ 2) = m * (9 * b) ^ 2 := by ring
        have hrew2 : m * (16 * m ^ 2) = 16 * m ^ 3 := by ring
        omega
      have hmb2 : 2 * m * b ^ 2 = 2 * (m * b ^ 2) := by ring
      change 27 * (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2) + 144 * t ^ 2 ≤ 24 * t ^ 3
      omega
  have hlow := higman_lower (m - 2) (by omega)
  have hlow12 : 2 ^ (24 * (m - 2) ^ 3) ≤ Erdos1160.g (2 ^ (m - 2)) ^ 324 * 2 ^ (144 * (m - 2) ^ 2) := by
    have h12 := Nat.pow_le_pow_left hlow 12
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h12
    convert h12 using 2 <;> ring
  have hg324 : Erdos1160.g (q ^ a * p ^ b) ^ 324 ≤
      2 ^ (27 * (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2)) := by
    calc Erdos1160.g (q ^ a * p ^ b) ^ 324
        = (Erdos1160.g (q ^ a * p ^ b) ^ 12) ^ 27 := by ring
      _ ≤ (2 ^ (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2)) ^ 27 := Nat.pow_le_pow_left hg12 27
      _ = 2 ^ (27 * (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2)) := by rw [← pow_mul, Nat.mul_comm]
  have hgoal : Erdos1160.g (q ^ a * p ^ b) ≤ Erdos1160.g (2 ^ (m - 2)) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 324 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (144 * (m - 2) ^ 2)) _ (Nat.two_pow_pos _)
    calc Erdos1160.g (q ^ a * p ^ b) ^ 324 * 2 ^ (144 * (m - 2) ^ 2)
        ≤ 2 ^ (27 * (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2)) * 2 ^ (144 * (m - 2) ^ 2) :=
          Nat.mul_le_mul_right _ hg324
      _ = 2 ^ (27 * (m * a ^ 2 + 2 * m * b ^ 2 + 12 * m ^ 2) + 144 * (m - 2) ^ 2) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ (24 * (m - 2) ^ 3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ Erdos1160.g (2 ^ (m - 2)) ^ 324 * 2 ^ (144 * (m - 2) ^ 2) := hlow12
  exact hgoal.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

end Erdos1160.R2H2R2H2R1H1H2

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R2_H2_R1_H1_R1.H2 := by
  filter_upwards [Erdos1160.R2H2R2H2R1H1H2.g_prime_pow_mul_prime_pow_le_higman] with m hm
  intro p a b hp ha hb hlt hbound
  have hp5 : 5 ≤ p := by
    have h3 : 3 ≤ 3 ^ a := le_self_pow₀ (by decide : 1 ≤ 3) (by omega)
    have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
    omega
  exact hm 3 p a b (by decide) hp ha hb hlt hp5 hbound
