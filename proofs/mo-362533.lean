import OMAStatements.S_mo_362533

open OMA.S_mo_362533
open scoped BigOperators

namespace OMA.P_mo_362533

def act {G : Type*} [Group G] (H K : Subgroup G) : MulAction (H × K) G where
  smul p x := (p.1 : G) * x * (p.2 : G)⁻¹
  one_smul x := by
    change (1 : G) * x * (1 : G)⁻¹ = x
    rw [inv_one, one_mul, mul_one]
  mul_smul p q x := by
    change ((p.1 : G) * (q.1 : G)) * x * ((p.2 : G) * (q.2 : G))⁻¹ =
      (p.1 : G) * ((q.1 : G) * x * (q.2 : G)⁻¹) * (p.2 : G)⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]

lemma conj_iff {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    IsConj a b ↔ cyclePartition a = cyclePartition b := by
  rw [Equiv.Perm.partition_eq_of_isConj]
  unfold cyclePartition
  exact (eq_rec_inj (Fintype.card_fin n) a.partition b.partition).symm

lemma conj_count {n : ℕ} (a b : Equiv.Perm (Fin n))
    (h : cyclePartition a = cyclePartition b) :
    (Nat.card {x : Equiv.Perm (Fin n) // x * b * x⁻¹ = a} : ℚ) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) / Nat.card ↥(cycleClass (cyclePartition b)) := by
  classical
  let G := Equiv.Perm (Fin n)
  let C := ↥(cycleClass (cyclePartition b))
  let f : G → C := fun x => ⟨x * b * x⁻¹, (conj_iff _ _).mp (isConj_iff.mpr ⟨x, rfl⟩) |>.symm⟩
  let A := {x : G // x * b * x⁻¹ = a}
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype A := Fintype.ofFinite A
  letI (y : C) : Fintype {x // f x = y} := Fintype.ofFinite _
  have he (y : C) : Fintype.card {x // f x = y} = Fintype.card A := by
    have hy : cyclePartition (y : G) = cyclePartition a := y.2.trans h.symm
    obtain ⟨c, hc⟩ := isConj_iff.mp ((conj_iff a y).mpr hy.symm)
    apply Fintype.card_congr
    refine ((Equiv.mulLeft c).subtypeEquiv (p := fun x : G => x * b * x⁻¹ = a)
      (q := fun x : G => f x = y) ?_).symm
    intro x
    change _ ↔ f (c * x) = y
    rw [Subtype.ext_iff]
    change x * b * x⁻¹ = a ↔ c * x * b * (c * x)⁻¹ = (y : G)
    rw [← hc, mul_inv_rev]
    constructor
    · intro hh
      simpa only [mul_assoc] using congrArg (fun z : G => c * z * c⁻¹) hh
    · intro hh
      have hh' : c * (x * b * x⁻¹) * c⁻¹ = c * a * c⁻¹ := by
        simpa only [mul_assoc] using hh
      exact mul_left_cancel (mul_right_cancel hh')
  have hc : Fintype.card G = Fintype.card C * Fintype.card A := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    simp [he]
  have hn : (Fintype.card C : ℚ) ≠ 0 := by
    haveI : Nonempty C := ⟨f 1⟩
    exact_mod_cast Fintype.card_ne_zero
  change (Nat.card A : ℚ) = (Nat.card G : ℚ) / Nat.card C
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, eq_div_iff hn]
  exact_mod_cast (mul_comm _ _).trans hc.symm

lemma sum_indicator {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) [Fintype H] (μ : n.Partition) :
    (∑ x : H, if cyclePartition (x : Equiv.Perm (Fin n)) = μ then (1 : ℚ) else 0) =
      Nat.card ↥((H : Set (Equiv.Perm (Fin n))) ∩ cycleClass μ) := by
  classical
  let p : H → Prop := fun x => cyclePartition (x : Equiv.Perm (Fin n)) = μ
  let e : {x : H // p x} ≃ ↥((H : Set (Equiv.Perm (Fin n))) ∩ cycleClass μ) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp [p]

end OMA.P_mo_362533

open OMA.P_mo_362533

theorem OMA.solution : type_of% @OMA.S_mo_362533.main := by
  classical
  intro n lam nu
  let G := Equiv.Perm (Fin n)
  let H := youngSubgroup lam
  let K := youngSubgroup nu
  letI := act H K
  let Q := DoubleCoset.Quotient (H : Set G) (K : Set G)
  let O := MulAction.orbitRel.Quotient (H × K) G
  letI : Fintype O := Fintype.ofFinite O
  letI (p : H × K) : Fintype (MulAction.fixedBy G p) := Fintype.ofFinite _
  have e : O ≃ Q := Quotient.congrRight fun a b => by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.rel_iff]
    constructor
    · rintro ⟨⟨h,k⟩, hh⟩
      change (h : G) * b * (k : G)⁻¹ = a at hh
      refine ⟨(h : G)⁻¹, H.inv_mem h.2, k, k.2, ?_⟩
      rw [← hh]
      group
      rw [inv_mul_cancel, one_mul]
    · rintro ⟨h,hh,k,hk,rfl⟩
      refine ⟨(⟨h⁻¹,H.inv_mem hh⟩, ⟨k,hk⟩), ?_⟩
      change h⁻¹ * (h * a * k) * k⁻¹ = a
      group
      rw [inv_mul_cancel, one_mul, mul_inv_cancel_right]
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (H × K) G
  rw [Fintype.card_prod] at hb
  have hbq : (∑ p : H × K, (Nat.card (MulAction.fixedBy G p) : ℚ)) =
      (Nat.card Q : ℚ) * (Nat.card H : ℚ) * (Nat.card K : ℚ) := by
    rw [← Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul, mul_assoc]
    exact_mod_cast hb
  have hf (p : H × K) : (Nat.card (MulAction.fixedBy G p) : ℚ) =
      ∑ μ : n.Partition, ((Nat.card G : ℚ) / Nat.card ↥(cycleClass μ)) *
        (if cyclePartition (p.1 : G) = μ then 1 else 0) *
        (if cyclePartition (p.2 : G) = μ then 1 else 0) := by
    have ee : MulAction.fixedBy G p ≃ {x : G // x * (p.2 : G) * x⁻¹ = (p.1 : G)} :=
      Equiv.subtypeEquivRight fun x => by
        change (p.1 : G) * x * (p.2 : G)⁻¹ = x ↔ _
        rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]
    rw [Nat.card_congr ee]
    by_cases h : cyclePartition (p.1 : G) = cyclePartition (p.2 : G)
    · rw [conj_count _ _ h]
      simp [h, G]
    · haveI : IsEmpty {x : G // x * (p.2 : G) * x⁻¹ = (p.1 : G)} :=
        ⟨fun x => h ((conj_iff _ _).mp (isConj_iff.mpr ⟨x, x.2⟩)).symm⟩
      rw [Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro μ _
      by_cases hh : cyclePartition (p.1 : G) = μ
      · have hk : cyclePartition (p.2 : G) ≠ μ := fun hk => h (hh.trans hk.symm)
        simp [hk]
      · simp [hh]
  simp_rw [hf] at hbq
  rw [Finset.sum_comm] at hbq
  have hs' (μ : n.Partition) :
      (∑ p : H × K, ((Nat.card G : ℚ) / Nat.card ↥(cycleClass μ)) *
        (if cyclePartition (p.1 : G) = μ then 1 else 0) *
        (if cyclePartition (p.2 : G) = μ then 1 else 0)) =
      (Nat.card G : ℚ) / Nat.card ↥(cycleClass μ) *
      Nat.card ↥((H : Set G) ∩ cycleClass μ) * Nat.card ↥((K : Set G) ∩ cycleClass μ) := by
    rw [Fintype.sum_prod_type]
    let c : ℚ := (Nat.card G : ℚ) / Nat.card ↥(cycleClass μ)
    let a : H → ℚ := fun h => if cyclePartition (h : G) = μ then 1 else 0
    let b : K → ℚ := fun k => if cyclePartition (k : G) = μ then 1 else 0
    change (∑ h : H, ∑ k : K, c * a h * b k) = _
    have ha : (∑ h : H, a h) = Nat.card ↥((H : Set G) ∩ cycleClass μ) := sum_indicator H μ
    have hb' : (∑ k : K, b k) = Nat.card ↥((K : Set G) ∩ cycleClass μ) := sum_indicator K μ
    change _ = c * _ * _
    rw [← ha, ← hb']
    calc
      (∑ h : H, ∑ k : K, c * a h * b k) = ∑ h : H, (c * a h) * ∑ k : K, b k := by
        apply Finset.sum_congr rfl
        intro h _
        rw [Finset.mul_sum]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hs'] at hbq
  change (Nat.card Q : ℚ) = _
  have hH : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  have hK : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := K)).ne'
  have hs : (∑ μ : n.Partition, (Nat.card G : ℚ) / Nat.card ↥(cycleClass μ) *
      Nat.card ↥((H : Set G) ∩ cycleClass μ) * Nat.card ↥((K : Set G) ∩ cycleClass μ)) =
      (Nat.card G : ℚ) * ∑ μ : n.Partition, (1 / (Nat.card ↥(cycleClass μ) : ℚ)) *
      Nat.card ↥((H : Set G) ∩ cycleClass μ) * Nat.card ↥((K : Set G) ∩ cycleClass μ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    ring
  rw [hs] at hbq
  change _ = (Nat.card G : ℚ) / ((Nat.card H : ℚ) * Nat.card K) *
    ∑ μ : n.Partition, (1 / (Nat.card ↥(cycleClass μ) : ℚ)) *
      Nat.card ↥((H : Set G) ∩ cycleClass μ) * Nat.card ↥((K : Set G) ∩ cycleClass μ)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero hH hK)).mpr
  simpa only [mul_assoc] using hbq.symm
