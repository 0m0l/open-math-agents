import OMAStatements.S_mo_207633
import Mathlib

open OMA.S_mo_207633

namespace OMA.P_mo_207633

structure H3 where
  a : ℤ
  b : ℤ
  c : ℤ

namespace H3

theorem ext' (x y : H3) (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only [H3.mk.injEq]; exact ⟨ha, hb, hc⟩

def mul (x y : H3) : H3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩

def one : H3 := ⟨0, 0, 0⟩

def inv (x : H3) : H3 := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

theorem mul_assoc' (x y z : H3) : mul (mul x y) z = mul x (mul y z) :=
  ext' _ _ (by dsimp only [mul]; ring) (by dsimp only [mul]; ring) (by dsimp only [mul]; ring)

theorem one_mul' (x : H3) : mul one x = x :=
  ext' _ _ (by dsimp only [mul, one]; ring) (by dsimp only [mul, one]; ring)
    (by dsimp only [mul, one]; ring)

theorem mul_one' (x : H3) : mul x one = x :=
  ext' _ _ (by dsimp only [mul, one]; ring) (by dsimp only [mul, one]; ring)
    (by dsimp only [mul, one]; ring)

theorem inv_mul' (x : H3) : mul (inv x) x = one :=
  ext' _ _ (by dsimp only [mul, one, inv]; ring) (by dsimp only [mul, one, inv]; ring)
    (by dsimp only [mul, one, inv]; ring)

instance : Group H3 where
  mul := mul
  one := one
  inv := inv
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  inv_mul_cancel := inv_mul'

@[simp] theorem mul_a (x y : H3) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : H3) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : H3) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] theorem one_a : (1 : H3).a = 0 := rfl
@[simp] theorem one_b : (1 : H3).b = 0 := rfl
@[simp] theorem one_c : (1 : H3).c = 0 := rfl
@[simp] theorem inv_a (x : H3) : (x⁻¹).a = -x.a := rfl
@[simp] theorem inv_b (x : H3) : (x⁻¹).b = -x.b := rfl
@[simp] theorem inv_c (x : H3) : (x⁻¹).c = -x.c + x.a * x.b := rfl

theorem pow_a (x : H3) (n : ℕ) : (x ^ n).a = n * x.a := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_a, ih]; push_cast; ring

theorem pow_b (x : H3) (n : ℕ) : (x ^ n).b = n * x.b := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_b, ih]; push_cast; ring

theorem pow_c (x : H3) (ha : x.a = 0) (n : ℕ) : (x ^ n).c = n * x.c := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_c, ih, pow_a, ha]; push_cast; ring

end H3

theorem caseA (K : Type) [Group K] [IsFreeGroup K] (u v t : K)
    (hgen : Subgroup.closure ({u, v, t} : Set K) = ⊤) (hrel : u * v * u⁻¹ * v⁻¹ = t ^ 3)
    (c d : IsFreeGroup.Generators K) (hcd : c ≠ d) : False := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : K →* H3, ρ = IsFreeGroup.lift
      (fun i => if i = c then (⟨1, 0, 0⟩ : H3) else if i = d then ⟨0, 1, 0⟩ else 1) := ⟨_, rfl⟩
  have hρc : ρ (IsFreeGroup.of c) = ⟨1, 0, 0⟩ := by rw [hρ, IsFreeGroup.lift_of, if_pos rfl]
  have hρd : ρ (IsFreeGroup.of d) = ⟨0, 1, 0⟩ := by
    rw [hρ, IsFreeGroup.lift_of, if_neg hcd.symm, if_pos rfl]
  have hR : ρ u * ρ v * (ρ u)⁻¹ * (ρ v)⁻¹ = ρ t ^ 3 := by
    have := congrArg ρ hrel
    simpa only [map_mul, map_inv, map_pow] using this
  have ha : (ρ t).a = 0 := by
    have h1 := congrArg H3.a hR
    simp only [H3.mul_a, H3.inv_a, H3.pow_a] at h1
    push_cast at h1
    omega
  have hb : (ρ t).b = 0 := by
    have h1 := congrArg H3.b hR
    simp only [H3.mul_b, H3.inv_b, H3.pow_b] at h1
    push_cast at h1
    omega
  have hc : (ρ u).a * (ρ v).b - (ρ u).b * (ρ v).a = 3 * (ρ t).c := by
    have h3 := congrArg H3.c hR
    rw [H3.pow_c _ ha] at h3
    simp only [H3.mul_a, H3.mul_c, H3.inv_a, H3.inv_b, H3.inv_c] at h3
    push_cast at h3
    linear_combination h3
  have hall : ∀ g : K, ∃ m n : ℤ, (ρ g).a = m * (ρ u).a + n * (ρ v).a ∧
      (ρ g).b = m * (ρ u).b + n * (ρ v).b := by
    intro g
    have hg : g ∈ Subgroup.closure ({u, v, t} : Set K) := by rw [hgen]; exact Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun g _ => ∃ m n : ℤ,
      (ρ g).a = m * (ρ u).a + n * (ρ v).a ∧ (ρ g).b = m * (ρ u).b + n * (ρ v).b) ?_ ?_ ?_ ?_ hg
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h
      · exact ⟨1, 0, by rw [h]; ring, by rw [h]; ring⟩
      · exact ⟨0, 1, by rw [h]; ring, by rw [h]; ring⟩
      · exact ⟨0, 0, by rw [h, ha]; ring, by rw [h, hb]; ring⟩
    · exact ⟨0, 0, by rw [map_one, H3.one_a]; ring, by rw [map_one, H3.one_b]; ring⟩
    · rintro x y _ _ ⟨m, n, h1, h2⟩ ⟨m', n', h1', h2'⟩
      exact ⟨m + m', n + n', by rw [map_mul, H3.mul_a, h1, h1']; ring,
        by rw [map_mul, H3.mul_b, h2, h2']; ring⟩
    · rintro x _ ⟨m, n, h1, h2⟩
      exact ⟨-m, -n, by rw [map_inv, H3.inv_a, h1]; ring, by rw [map_inv, H3.inv_b, h2]; ring⟩
  obtain ⟨m, n, A1, B1⟩ := hall (IsFreeGroup.of c)
  obtain ⟨m', n', A2, B2⟩ := hall (IsFreeGroup.of d)
  rw [hρc] at A1 B1
  rw [hρd] at A2 B2
  simp only at A1 B1 A2 B2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (1 : ℤ) = 3 * k := by
    refine ⟨(m * n' - n * m') * (ρ t).c, ?_⟩
    linear_combination A1 + (m * (ρ u).a + n * (ρ v).a) * B2
      - (m * (ρ u).b + n * (ρ v).b) * A2 + (m * n' - n * m') * hc
  omega

theorem caseB (K : Type) [Group K] [IsFreeGroup K]
    (hsub : ∀ c d : IsFreeGroup.Generators K, c = d)
    (h₁ h₂ : K →* ℤˣ) (u v : K) (h1u : h₁ u = -1) (h1v : h₁ v = 1)
    (h2u : h₂ u = 1) (h2v : h₂ v = -1) : False := by
  have triv : ∀ (h : K →* ℤˣ) (c : IsFreeGroup.Generators K),
      h (IsFreeGroup.of c) = 1 → ∀ g, h g = 1 := by
    intro h c hc g
    have h1 : h = 1 := IsFreeGroup.ext_hom (fun a => by rw [hsub a c, hc]; rfl)
    rw [h1]; rfl
  have neg : (-1 : ℤˣ) ≠ 1 := fun h => by
    have h' := congrArg Units.val h
    norm_num at h'
  by_cases hne : Nonempty (IsFreeGroup.Generators K)
  · obtain ⟨c⟩ := hne
    rcases Int.units_eq_one_or (h₁ (IsFreeGroup.of c)) with e1 | e1
    · exact neg (h1u.symm.trans (triv h₁ c e1 u))
    · rcases Int.units_eq_one_or (h₂ (IsFreeGroup.of c)) with e2 | e2
      · exact neg (h2v.symm.trans (triv h₂ c e2 v))
      · have h3 := triv (h₁ * h₂) c (by rw [MonoidHom.mul_apply, e1, e2]; norm_num) u
        rw [MonoidHom.mul_apply, h1u, h2u, mul_one] at h3
        exact neg h3
  · have h1 : h₁ = 1 := IsFreeGroup.ext_hom (fun a => (hne ⟨a⟩).elim)
    rw [h1] at h1u
    exact neg h1u.symm

theorem free_core (u v t : FreeGroup (Fin 2)) (hrel : u * v * u⁻¹ * v⁻¹ = t ^ 3)
    (h₁ h₂ : FreeGroup (Fin 2) →* ℤˣ) (h1u : h₁ u = -1) (h1v : h₁ v = 1)
    (h2u : h₂ u = 1) (h2v : h₂ v = -1) : False := by
  have huK : u ∈ Subgroup.closure ({u, v, t} : Set (FreeGroup (Fin 2))) :=
    Subgroup.subset_closure (by simp)
  have hvK : v ∈ Subgroup.closure ({u, v, t} : Set (FreeGroup (Fin 2))) :=
    Subgroup.subset_closure (by simp)
  have htK : t ∈ Subgroup.closure ({u, v, t} : Set (FreeGroup (Fin 2))) :=
    Subgroup.subset_closure (by simp)
  by_cases hex : ∃ c d : IsFreeGroup.Generators
      (Subgroup.closure ({u, v, t} : Set (FreeGroup (Fin 2)))), c ≠ d
  · obtain ⟨c, d, hcd⟩ := hex
    refine caseA _ ⟨u, huK⟩ ⟨v, hvK⟩ ⟨t, htK⟩ ?_ (Subtype.ext hrel) c d hcd
    rw [eq_top_iff, ← Subgroup.closure_closure_coe_preimage
      (k := ({u, v, t} : Set (FreeGroup (Fin 2))))]
    apply Subgroup.closure_mono
    intro g hg
    simpa [Subtype.ext_iff] using hg
  · push_neg at hex
    exact caseB _ hex (h₁.comp (Subgroup.subtype _)) (h₂.comp (Subgroup.subtype _))
      ⟨u, huK⟩ ⟨v, hvK⟩ h1u h1v h2u h2v

theorem free_side (x y z t : FreeGroup (Fin 2))
    (h : (x ^ 2 * FreeGroup.of 0) * (y⁻¹ * z ^ 2 * FreeGroup.of 1 * y) *
      (x ^ 2 * FreeGroup.of 0)⁻¹ * (y⁻¹ * z ^ 2 * FreeGroup.of 1 * y)⁻¹ * (t ^ 3)⁻¹ = 1) :
    False := by
  have hrel := mul_inv_eq_one.mp h
  have ku : ∀ f : FreeGroup (Fin 2) →* ℤˣ, f (x ^ 2 * FreeGroup.of 0) = f (FreeGroup.of 0) := by
    intro f
    rw [map_mul, map_pow, Int.units_sq, one_mul]
  have kv : ∀ f : FreeGroup (Fin 2) →* ℤˣ,
      f (y⁻¹ * z ^ 2 * FreeGroup.of 1 * y) = f (FreeGroup.of 1) := by
    intro f
    rw [map_mul, map_mul, map_mul, map_pow, map_inv, Int.units_sq, mul_one, mul_comm,
      mul_inv_cancel_left]
  refine free_core _ _ t hrel
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then (-1 : ℤˣ) else 1))
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then (1 : ℤˣ) else -1)) ?_ ?_ ?_ ?_
  · rw [ku, FreeGroup.lift_apply_of]; simp
  · rw [kv, FreeGroup.lift_apply_of]; simp
  · rw [ku, FreeGroup.lift_apply_of]; simp
  · rw [kv, FreeGroup.lift_apply_of]; simp

theorem two_part {Q : Type} [Group Q] [Finite Q] (A : Q) :
    ∃ x : Q, ∃ e : ℕ, (x ^ 2 * A) ^ (2 ^ e) = 1 := by
  obtain ⟨e, m, ⟨s, rfl⟩, hn⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos A).ne'
  refine ⟨A ^ s, e, ?_⟩
  rw [← pow_mul, ← pow_succ, ← pow_mul,
    show (s * 2 + 1) * 2 ^ e = orderOf A by rw [hn]; ring, pow_orderOf_eq_one]

theorem pgrp {Q : Type} [Group Q] (g : Q) (e : ℕ) (hg : g ^ (2 ^ e) = 1) :
    IsPGroup 2 (Subgroup.zpowers g) := by
  rintro ⟨h, hh⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  refine ⟨e, Subtype.ext ?_⟩
  show (g ^ k) ^ (2 ^ e) = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]

theorem fin_side {Q : Type} [Group Q] [Finite Q] (A B : Q) :
    ∃ x y z t : Q, (x ^ 2 * A) * (y⁻¹ * z ^ 2 * B * y) * (x ^ 2 * A)⁻¹ *
      (y⁻¹ * z ^ 2 * B * y)⁻¹ * (t ^ 3)⁻¹ = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite (Sylow 2 Q) :=
    Finite.of_injective (fun P : Sylow 2 Q => (P : Set Q)) SetLike.coe_injective
  obtain ⟨x, e, hx⟩ := two_part A
  obtain ⟨z, f, hz⟩ := two_part B
  obtain ⟨P, hP⟩ := (pgrp _ e hx).exists_le_sylow
  obtain ⟨P', hP'⟩ := (pgrp _ f hz).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Q P' P
  have hU : x ^ 2 * A ∈ P := hP (Subgroup.mem_zpowers _)
  have hV : g * (z ^ 2 * B) * g⁻¹ ∈ P := by
    have h2 : g * (z ^ 2 * B) * g⁻¹ ∈ (g • P' : Sylow 2 Q) :=
      Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) _ (hP' (Subgroup.mem_zpowers (z ^ 2 * B)))
    rwa [hg] at h2
  have hE : (x ^ 2 * A) * (g * (z ^ 2 * B) * g⁻¹) * (x ^ 2 * A)⁻¹ *
      (g * (z ^ 2 * B) * g⁻¹)⁻¹ ∈ P :=
    mul_mem (mul_mem (mul_mem hU hV) (inv_mem hU)) (inv_mem hV)
  have hcop : Nat.Coprime 2 3 := by decide
  obtain ⟨t, ht⟩ : ∃ t : P, t ^ 3 = ⟨_, hE⟩ :=
    ⟨(P.2.powEquiv hcop).symm ⟨_, hE⟩, by
      rw [← IsPGroup.powEquiv_apply P.2 hcop]; exact Equiv.apply_symm_apply _ _⟩
  have ht' : (t : Q) ^ 3 = (x ^ 2 * A) * (g * (z ^ 2 * B) * g⁻¹) * (x ^ 2 * A)⁻¹ *
      (g * (z ^ 2 * B) * g⁻¹)⁻¹ := congrArg Subtype.val ht
  refine ⟨x, g⁻¹, z, t, ?_⟩
  rw [ht']
  group

def W : FreeGroup (Fin 5 ⊕ Fin 2) :=
  (FreeGroup.of (Sum.inl 0 : Fin 5 ⊕ Fin 2) ^ 2 * FreeGroup.of (Sum.inr 0 : Fin 5 ⊕ Fin 2)) *
  ((FreeGroup.of (Sum.inl 1 : Fin 5 ⊕ Fin 2))⁻¹ * FreeGroup.of (Sum.inl 2 : Fin 5 ⊕ Fin 2) ^ 2 *
    FreeGroup.of (Sum.inr 1 : Fin 5 ⊕ Fin 2) * FreeGroup.of (Sum.inl 1 : Fin 5 ⊕ Fin 2)) *
  (FreeGroup.of (Sum.inl 0 : Fin 5 ⊕ Fin 2) ^ 2 * FreeGroup.of (Sum.inr 0 : Fin 5 ⊕ Fin 2))⁻¹ *
  ((FreeGroup.of (Sum.inl 1 : Fin 5 ⊕ Fin 2))⁻¹ * FreeGroup.of (Sum.inl 2 : Fin 5 ⊕ Fin 2) ^ 2 *
    FreeGroup.of (Sum.inr 1 : Fin 5 ⊕ Fin 2) * FreeGroup.of (Sum.inl 1 : Fin 5 ⊕ Fin 2))⁻¹ *
  (FreeGroup.of (Sum.inl 3 : Fin 5 ⊕ Fin 2) ^ 3)⁻¹

theorem eval_W {G : Type} [Group G] (φ : FreeGroup (Fin 2) →* G) (v : Fin 5 → G) :
    eval W φ v = (v 0 ^ 2 * φ (FreeGroup.of 0)) * ((v 1)⁻¹ * v 2 ^ 2 * φ (FreeGroup.of 1) * v 1) *
      (v 0 ^ 2 * φ (FreeGroup.of 0))⁻¹ * ((v 1)⁻¹ * v 2 ^ 2 * φ (FreeGroup.of 1) * v 1)⁻¹ *
      (v 3 ^ 3)⁻¹ := by
  simp only [eval, W, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Sum.elim_inl,
    Sum.elim_inr]

end OMA.P_mo_207633

theorem OMA.solution : type_of% @OMA.S_mo_207633.main := by
  refine ⟨5, 2, OMA.P_mo_207633.W, ⟨?_, ?_⟩, ?_⟩
  · intro Q _ _ φ _
    obtain ⟨x, y, z, t, h⟩ :=
      OMA.P_mo_207633.fin_side (φ (FreeGroup.of 0)) (φ (FreeGroup.of 1))
    refine ⟨fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else t, ?_⟩
    rw [OMA.P_mo_207633.eval_W]
    exact h
  · rintro ⟨v, hv⟩
    rw [OMA.P_mo_207633.eval_W] at hv
    exact OMA.P_mo_207633.free_side (v 0) (v 1) (v 2) (v 3) hv
  · exact fun h => h
