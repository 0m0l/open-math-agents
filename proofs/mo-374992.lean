import OMAStatements.S_mo_374992
import Mathlib

-- Problem: mo-374992
-- Upstream: https://mathoverflow.net/questions/374992
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_374992
open OMA.S_mo_374992 Fin.CommRing

variable {p n m : ℕ} [Fact p.Prime] {hp : IsPrime p}

lemma unitOfNe {x : Fin p} (h : x ≠ 0) : IsUnit x := by
  rw [← MulEquiv.isUnit_map (ZMod.finEquiv p), isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (ZMod.finEquiv p).injective).mpr h

lemma pos (a : (Fin p)ˣ) : 1 ≤ (a.val).val := by
  let : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr (Fact.out : p.Prime).two_le
  by_contra! h
  exact a.ne_zero (Fin.ext (by rw [Fin.val_zero]; omega))

noncomputable def index : Fin (p - 1) ≃ (Fin p)ˣ where
  toFun i := (unitOfNe (x := ⟨i.val + 1, by omega⟩) (by
    intro h
    have := congrArg Fin.val h
    simp at this)).unit
  invFun a := ⟨a.val.val - 1, by have := pos a; omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel i.val 1)
  right_inv a := Units.ext (Fin.ext (Nat.sub_add_cancel (pos a)))

lemma cardU : Fintype.card (Fin p)ˣ = p - 1 := by
  rw [← Fintype.card_congr (index (p := p)), Fintype.card_fin]

lemma power (h : p ≥ 2) (a k : ℕ) : fpPow p h a k = (a : Fin p)^k := by
  induction k with
  | zero => rw [fpPow, pow_zero]; exact Fin.ext (by change 1 % p = _; rfl)
  | succ k ih =>
    rw [fpPow, pow_succ']
    apply Fin.ext
    simp only [Fin.val_mul, Fin.val_natCast, Nat.mod_mul_mod, ih]

lemma sumV (h : p ≥ 2) (k : ℕ) (f : ℕ → Fin n → Fin p) :
    vecSum p h k f = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rw [vecSum, Finset.range_zero, Finset.sum_empty]; rfl
  | succ k ih => rw [vecSum, ih, Finset.sum_range_succ]; rfl

variable (M : DeltaModule p n hp)

def T (a : (Fin p)ˣ) : (Fin n → Fin p) →ₗ[Fin p] (Fin n → Fin p) where
  toFun := M.act a.val.val (pos a) a.val.isLt
  map_add' := M.act_add _ _ _
  map_smul' := M.act_smul _ _ _

lemma compT (a b : (Fin p)ˣ) v : T M a (T M b v) = T M (a*b) v :=
  (M.act_mul _ _ (pos a) _ (pos b) _ (pos (a*b)) (a*b).val.isLt v).symm

lemma Tnat (b : (Fin p)ˣ) (a : ℕ) (ha : 1 ≤ a) (hb : a < p)
    (e : b.val.val = a) (v : Fin n → Fin p) :
    T M b v = M.act a ha hb v := by
  subst a
  rfl

lemma eig (r : ℕ) (v : Fin n → Fin p) :
    InEigenspace M r v ↔ ∀ a : (Fin p)ˣ, T M a v = a.val^r • v := by
  constructor
  · intro h a
    specialize h _ (pos a) a.val.isLt
    rw [power, Fin.cast_val_eq_self] at h
    exact h
  · intro h a ha hb
    let i : Fin (p-1) := ⟨a-1, by omega⟩
    have e : (index i : (Fin p)ˣ).val.val = a := Nat.sub_add_cancel ha
    rw [power]
    have hb' : (index i : (Fin p)ˣ).val = (a : Fin p) :=
      Fin.ext (by rw [e, Fin.val_natCast, Nat.mod_eq_of_lt hb])
    have hh := h (index i)
    rw [hb'] at hh
    rw [Tnat M _ a ha hb e] at hh
    exact hh

lemma weight (a : (Fin p)ˣ) (r : ℕ) :
    a.val ^ (p-1-r%(p-1)) * a.val^r = 1 := by
  have ha : a.val^(p-1) = 1 := by
    rw [← cardU]
    exact congrArg Units.val (pow_card_eq_one (x := a))
  have hr : a.val^r = a.val^(r%(p-1)) := by
    calc
      _ = a.val^(r%(p-1) + (p-1)*(r/(p-1))) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, ha, one_pow, mul_one]
  rw [hr, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt _ (show 0 < p-1 by
    have := (Fact.out : p.Prime).two_le
    omega)).le, ha]

lemma negCast : ((p-1 : ℕ) : Fin p) = -1 := by
  rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Fin.natCast_self, Nat.cast_one, zero_sub]

lemma proj (r : ℕ) (v : Fin n → Fin p) :
    charProj M r v = - ∑ a : (Fin p)ˣ, a.val^(p-1-r%(p-1)) • T M a v := by
  unfold charProj
  dsimp only
  rw [sumV, Finset.sum_range]
  have he : (⟨p-1, by have := hp.1; omega⟩ : Fin p) = -1 := by
    rw [← negCast]
    exact Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by have := hp.1; omega)])
  rw [he]
  change (-1 : Fin p) • (_ : Fin n → Fin p) = _
  rw [neg_one_smul]
  congr 1
  apply Fintype.sum_equiv index
  intro i
  rw [dif_pos i.isLt, power]
  have hi : ((i.val+1 : ℕ) : Fin p) = (index i : (Fin p)ˣ).val :=
    Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; rfl)
  rw [hi]
  rfl

lemma intoE (r : ℕ) (v : Fin n → Fin p) :
    InEigenspace M r (charProj M r v) := by
  rw [eig, proj]
  intro b
  rw [map_neg, smul_neg, map_sum, Finset.smul_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft b)
  intro a
  have he : Equiv.mulLeft b a = b*a := rfl
  rw [he]
  rw [map_smul, compT, smul_smul, Units.val_mul, mul_pow]
  rw [← mul_assoc, mul_comm (b.val^r), weight, one_mul]

lemma fixedBy {V : Type} [AddCommGroup V] [Module (Fin p) V]
    (r : ℕ) (v : Fin n → Fin p) (f : (Fin n → Fin p) →ₗ[Fin p] V)
    (h : ∀ a : (Fin p)ˣ, f (T M a v) = a.val^r • f v) :
    f (charProj M r v) = f v := by
  rw [proj, map_neg, map_sum]
  simp only [map_smul, h, smul_smul, weight, one_smul, Finset.sum_const,
    Finset.card_univ, cardU]
  rw [← Nat.cast_smul_eq_nsmul (Fin p), negCast, neg_one_smul, neg_neg]

lemma fixes (r : ℕ) (v : Fin n → Fin p) (h : InEigenspace M r v) :
    charProj M r v = v :=
  fixedBy M r v LinearMap.id ((eig M r v).mp h)

lemma commutes (r : ℕ) (v : Fin n → Fin p) (b : (Fin p)ˣ) :
    charProj M r (T M b v) = T M b (charProj M r v) := by
  rw [proj, proj, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, compT, compT, mul_comm a b]

def P (r : ℕ) : (Fin n → Fin p) →ₗ[Fin p] (Fin n → Fin p) where
  toFun := charProj M r
  map_add' v w := by simp only [proj, map_add, smul_add, Finset.sum_add_distrib, neg_add]
  map_smul' c v := by
    simp only [proj, map_smul, RingHom.id_apply, smul_neg, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    exact smul_comm _ _ _

lemma quotient (r : ℕ) :
    HasNonzeroEigenspace M r ↔ HasDegreePQuotient M r := by
  constructor
  · rintro ⟨v, hv, he⟩
    change v ≠ 0 at hv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    let f := (LinearMap.proj i : (Fin n → Fin p) →ₗ[Fin p] Fin p).comp (P M r)
    refine ⟨f, f.map_add, f.map_smul, ?_, ?_⟩
    · intro y
      obtain ⟨u, hu⟩ := unitOfNe hi
      refine ⟨(y * (↑(u⁻¹) : Fin p)) • v, ?_⟩
      rw [map_smul]
      change y * _ * charProj M r v i = y
      rw [fixes M r v he, ← hu, mul_assoc, Units.inv_mul, mul_one]
    · intro a ha hb w
      let i' : Fin (p-1) := ⟨a-1, by omega⟩
      have e : (index i' : (Fin p)ˣ).val.val = a := Nat.sub_add_cancel ha
      change charProj M r (M.act a ha hb w) i = _
      rw [← Tnat M _ a ha hb e, commutes, Tnat M _ a ha hb e, intoE M r w a ha hb]
      rfl
  · rintro ⟨ψ, hadd, hsm, hsur, hact⟩
    let f : (Fin n → Fin p) →ₗ[Fin p] Fin p :=
      { toFun := ψ, map_add' := hadd, map_smul' := hsm }
    obtain ⟨v, hv⟩ := hsur 1
    change f v = 1 at hv
    refine ⟨charProj M r v, ?_, intoE M r v⟩
    have h : f (charProj M r v) = f v := by
      apply fixedBy
      intro a
      specialize hact _ (pos a) a.val.isLt v
      rw [power, Fin.cast_val_eq_self] at hact
      exact hact
    intro hz
    change charProj M r v = 0 at hz
    rw [hz, map_zero, hv] at h
    let : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp.1
    exact zero_ne_one h

lemma transfer (A : DeltaModule p m hp) (r : ℕ) (θ : ArtinIso A M) :
    HasNonzeroEigenspace A r ↔ HasNonzeroEigenspace M r := by
  let f : (Fin m → Fin p) ≃ₗ[Fin p] (Fin n → Fin p) :=
    { toFun := θ.toFun
      invFun := θ.invFun
      left_inv := θ.left_inv
      right_inv := θ.right_inv
      map_add' := θ.map_add
      map_smul' := θ.map_smul }
  have equiv (v : Fin m → Fin p) : InEigenspace A r v ↔ InEigenspace M r (f v) := by
    rw [eig, eig]
    have h (a : (Fin p)ˣ) : f (T A a v) = T M a (f v) := θ.map_act _ _ _ _
    simp only [← h, ← map_smul, f.injective.eq_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨f v, (map_ne_zero_iff f f.injective).mpr hv, (equiv v).mp he⟩
  · rintro ⟨w, hw, he⟩
    obtain ⟨v, rfl⟩ := f.surjective w
    exact ⟨v, (map_ne_zero_iff f f.injective).mp hw, (equiv v).mpr he⟩

end OMA.Aux_mo_374992

open OMA.Aux_mo_374992

theorem OMA.solution : type_of% @OMA.S_mo_374992.main := by
  constructor
  · intro p n hp M r v
    let : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    exact ⟨intoE M r v, fixes M r v⟩
  · intro p m n hp A G r θ
    let : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    exact (transfer G A r θ).trans (quotient G r)
