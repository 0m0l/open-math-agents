import OMAStatements.S_mo_507444
import Mathlib

/-!
# Proof of MathOverflow #507444

Every finite-dimensional irreducible complex representation `V` of the symmetric group `S_n`
admits an `S_n`-invariant symmetric nondegenerate `ℂ`-bilinear form.

We prove this by induction on `n` via the Gelfand pair `(S_{n+1} × S_n, Δ S_n)` without needing
Young tableaux, Specht modules, or Frobenius-Schur indicators:
1. Base case `n = 0`: `S_0` is trivial, so every irreducible `ℂ`-representation has dimension `1`.
2. Cycle-reversal lemma: every `u ∈ S_{n+1}` is conjugate to `u⁻¹` by an element `k ∈ S_{n+1}`
   fixing `Fin.last n`.
3. Gelfand criterion: every `(g, h) ∈ S_{n+1} × H` satisfies `k₁ * (g, h) * k₂ = (g, h)⁻¹` for some
   `k₁, k₂ ∈ Δ H`, implying the Hecke algebra `e ℂ[S_{n+1} × H] e` is commutative and hence
   restriction from `S_{n+1}` to `H ≅ S_n` is multiplicity-free (`dim Hom_H(W, Res_H V) ≤ 1`).
4. Induction step: `V` is self-dual (`dim Hom_{S_{n+1}}(V, V*) = 1`), giving a nonzero invariant
   nondegenerate bilinear form `B` with `B.flip = c • B`. Picking an irreducible `H`-subrep
   `W₀ ≤ Res_H V`, the induction hypothesis gives a symmetric nondegenerate `H`-invariant form `B₀`
   on `W₀`; multiplicity-freeness forces `B|_{W₀ × W₀} ≠ 0`, so `B|_{W₀ × W₀}` is a nonzero scalar
   multiple of `B₀` and hence symmetric, forcing `c = 1`.
-/

namespace Mo507444Proof

open Representation

section CycleReversal

private def sameOrbit {α : Type*} (u : Equiv.Perm α) (x y : α) : Prop :=
  ∃ m : ℤ, (u ^ m) x = y

private lemma sameOrbit_refl {α : Type*} (u : Equiv.Perm α) (x : α) : sameOrbit u x x :=
  ⟨0, by simp⟩

private lemma sameOrbit_symm {α : Type*} {u : Equiv.Perm α} {x y : α}
    (h : sameOrbit u x y) : sameOrbit u y x := by
  rcases h with ⟨m, rfl⟩
  refine ⟨-m, ?_⟩
  change (u ^ (-m) * u ^ m) x = x
  rw [← zpow_add, neg_add_cancel, zpow_zero]
  rfl

private lemma sameOrbit_trans {α : Type*} {u : Equiv.Perm α} {x y z : α}
    (h₁ : sameOrbit u x y) (h₂ : sameOrbit u y z) : sameOrbit u x z := by
  rcases h₁ with ⟨m₁, rfl⟩
  rcases h₂ with ⟨m₂, rfl⟩
  refine ⟨m₂ + m₁, ?_⟩
  rw [zpow_add]
  rfl

private lemma exists_conj_inv_fixing_last (n : ℕ) (u : Equiv.Perm (Fin (n + 1))) :
    ∃ k : Equiv.Perm (Fin (n + 1)), k (Fin.last n) = Fin.last n ∧ k * u * k⁻¹ = u⁻¹ := by
  classical
  let orb (x : Fin (n + 1)) : Set (Fin (n + 1)) := {y | sameOrbit u x y}
  have horb_eq : ∀ {x y}, sameOrbit u x y → orb x = orb y := by
    intro x y hxy
    ext z
    exact ⟨fun hxz => sameOrbit_trans (sameOrbit_symm hxy) hxz,
      fun hyz => sameOrbit_trans hxy hyz⟩
  have horb_ne : ∀ x, (orb x).Nonempty := fun x => ⟨x, sameOrbit_refl u x⟩
  let rep (S : Set (Fin (n + 1))) (hS : S.Nonempty) : Fin (n + 1) :=
    if Fin.last n ∈ S then Fin.last n else hS.some
  let r (x : Fin (n + 1)) : Fin (n + 1) := rep (orb x) (horb_ne x)
  have hr_eq : ∀ {x y}, sameOrbit u x y → r x = r y := by
    intro x y hxy
    have hset : orb x = orb y := horb_eq hxy
    simp only [r, rep, hset]
  have hr_mem : ∀ x, sameOrbit u (r x) x := by
    intro x
    apply sameOrbit_symm
    change r x ∈ orb x
    simp only [r, rep]
    split_ifs with h
    · exact h
    · exact (horb_ne x).some_mem
  have hr_last : r (Fin.last n) = Fin.last n := by
    have hmem : Fin.last n ∈ orb (Fin.last n) := sameOrbit_refl u (Fin.last n)
    simp only [r, rep, if_pos hmem]
  let kFun (x : Fin (n + 1)) : Fin (n + 1) := (u ^ (-(hr_mem x).choose)) (r x)
  have hkFun_eq : ∀ (x : Fin (n + 1)) (m : ℤ), (u ^ m) (r x) = x →
      kFun x = (u ^ (-m)) (r x) := by
    intro x m hm
    set m₀ := (hr_mem x).choose
    have hm₀ : (u ^ m₀) (r x) = x := (hr_mem x).choose_spec
    have heq : (u ^ (-m₀ - m)) ((u ^ m₀) (r x)) = (u ^ (-m₀ - m)) ((u ^ m) (r x)) := by
      rw [hm₀, hm]
    have hlhs : (u ^ (-m₀ - m)) ((u ^ m₀) (r x)) = (u ^ (-m)) (r x) := by
      change (u ^ (-m₀ - m) * u ^ m₀) (r x) = (u ^ (-m)) (r x)
      rw [← zpow_add]
      congr 2
      ring
    have hrhs : (u ^ (-m₀ - m)) ((u ^ m) (r x)) = (u ^ (-m₀)) (r x) := by
      change (u ^ (-m₀ - m) * u ^ m) (r x) = (u ^ (-m₀)) (r x)
      rw [← zpow_add]
      congr 2
      ring
    rw [hlhs, hrhs] at heq
    exact heq.symm
  have hkFun_last : kFun (Fin.last n) = Fin.last n := by
    have h0 : (u ^ (0 : ℤ)) (r (Fin.last n)) = Fin.last n := by simp [hr_last]
    rw [hkFun_eq (Fin.last n) 0 h0, neg_zero, zpow_zero, hr_last]
    rfl
  have hkFun_inv : Function.Involutive kFun := by
    intro x
    set m := (hr_mem x).choose
    have hm : (u ^ m) (r x) = x := (hr_mem x).choose_spec
    have hkx : kFun x = (u ^ (-m)) (r x) := rfl
    have hsame : sameOrbit u x (kFun x) :=
      sameOrbit_trans (sameOrbit_symm (hr_mem x)) ⟨-m, hkx.symm⟩
    have hr_kx : r (kFun x) = r x := (hr_eq hsame).symm
    have hstep : (u ^ (-m)) (r (kFun x)) = kFun x := by rw [hr_kx]
    rw [hkFun_eq (kFun x) (-m) hstep, neg_neg, hr_kx]
    exact hm
  have hkFun_conj : ∀ x, kFun (u x) = u⁻¹ (kFun x) := by
    intro x
    set m := (hr_mem x).choose
    have hm : (u ^ m) (r x) = x := (hr_mem x).choose_spec
    have hsame : sameOrbit u x (u x) := ⟨1, by simp⟩
    have hr_ux : r (u x) = r x := (hr_eq hsame).symm
    have hstep : (u ^ (m + 1)) (r (u x)) = u x := by
      rw [hr_ux, add_comm m 1, zpow_add, zpow_one]
      change u ((u ^ m) (r x)) = u x
      rw [hm]
    rw [hkFun_eq (u x) (m + 1) hstep, hr_ux]
    have hpow : -(m + 1) = (-1 : ℤ) + (-m) := by ring
    rw [hpow, zpow_add, zpow_neg_one]
    rfl
  let k : Equiv.Perm (Fin (n + 1)) := hkFun_inv.toPerm kFun
  refine ⟨k, hkFun_last, ?_⟩
  apply Equiv.Perm.ext
  intro y
  have hk_symm : k⁻¹ = k := by
    apply Equiv.Perm.ext
    intro z
    exact congrFun (congrArg DFunLike.coe (Function.Involutive.toPerm_symm hkFun_inv)) z
  simp only [Equiv.Perm.mul_apply, hk_symm]
  change kFun (u (kFun y)) = u⁻¹ y
  rw [hkFun_conj, hkFun_inv]

end CycleReversal

section StabilizerAndGelfandPair

private def lastStab (n : ℕ) : Subgroup (Equiv.Perm (Fin (n + 1))) where
  carrier := {σ | σ (Fin.last n) = Fin.last n}
  mul_mem' {a b} ha hb := by
    change a (b (Fin.last n)) = Fin.last n
    have hb' : b (Fin.last n) = Fin.last n := hb
    have ha' : a (Fin.last n) = Fin.last n := ha
    rw [hb', ha']
  one_mem' := rfl
  inv_mem' {a} ha := by
    change a⁻¹ (Fin.last n) = Fin.last n
    have ha' : a (Fin.last n) = Fin.last n := ha
    exact (Equiv.Perm.inv_eq_iff_eq.mpr ha'.symm)

private def lastStabEquiv (n : ℕ) : lastStab n ≃* Equiv.Perm (Fin n) := by
  let toPerm (σ : lastStab n) : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        Fin.castPred (σ.1 i.castSucc) (by
          intro h
          have : i.castSucc = Fin.last n := σ.1.injective (h.trans σ.2.symm)
          exact Fin.castSucc_ne_last i this)
      invFun := fun i =>
        Fin.castPred (σ.1⁻¹ i.castSucc) (by
          intro h
          have hinv : σ.1⁻¹ (Fin.last n) = Fin.last n := (lastStab n).inv_mem σ.2
          have : i.castSucc = Fin.last n := σ.1⁻¹.injective (h.trans hinv.symm)
          exact Fin.castSucc_ne_last i this)
      left_inv := fun i => by
        apply Fin.castSucc_injective
        simp
      right_inv := fun i => by
        apply Fin.castSucc_injective
        simp }
  let ofPerm (τ : Equiv.Perm (Fin n)) : lastStab n :=
    ⟨{ toFun := Fin.lastCases (Fin.last n) (fun i => (τ i).castSucc)
       invFun := Fin.lastCases (Fin.last n) (fun i => (τ⁻¹ i).castSucc)
       left_inv := fun x => by
         refine Fin.lastCases ?_ ?_ x
         · simp
         · intro i; simp
       right_inv := fun x => by
         refine Fin.lastCases ?_ ?_ x
         · simp
         · intro i; simp },
      show Fin.lastCases (Fin.last n) (fun i => (τ i).castSucc) (Fin.last n) = Fin.last n by simp⟩
  exact
    { toFun := toPerm
      invFun := ofPerm
      left_inv := fun σ => by
        apply Subtype.ext
        apply Equiv.Perm.ext
        intro x
        refine Fin.lastCases ?_ ?_ x
        · simp [ofPerm]
          exact σ.2.symm
        · intro i
          simp [ofPerm, toPerm]
      right_inv := fun τ => by
        apply Equiv.Perm.ext
        intro i
        apply Fin.castSucc_injective
        simp [ofPerm, toPerm]
      map_mul' := fun σ₁ σ₂ => by
        apply Equiv.Perm.ext
        intro i
        apply Fin.castSucc_injective
        simp [toPerm, Equiv.Perm.mul_apply] }

private def diagSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (n + 1)) × lastStab n) where
  carrier := {p | p.1 = (p.2 : Equiv.Perm (Fin (n + 1)))}
  mul_mem' {a b} ha hb := by
    change a.1 * b.1 = (a.2 : Equiv.Perm (Fin (n + 1))) * (b.2 : Equiv.Perm (Fin (n + 1)))
    rw [show a.1 = (a.2 : Equiv.Perm (Fin (n + 1))) from ha,
      show b.1 = (b.2 : Equiv.Perm (Fin (n + 1))) from hb]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change a.1⁻¹ = (a.2 : Equiv.Perm (Fin (n + 1)))⁻¹
    rw [show a.1 = (a.2 : Equiv.Perm (Fin (n + 1))) from ha]

private lemma gelfand_symm_pair (n : ℕ) (x : Equiv.Perm (Fin (n + 1)) × lastStab n) :
    ∃ k₁ ∈ diagSubgroup n, ∃ k₂ ∈ diagSubgroup n, k₁ * x * k₂ = x⁻¹ := by
  rcases x with ⟨g, h⟩
  obtain ⟨k₀, hk₀_fix, hk₀_conj⟩ :=
    exists_conj_inv_fixing_last n (g * (h : Equiv.Perm (Fin (n + 1)))⁻¹)
  let k₀H : lastStab n := ⟨k₀, hk₀_fix⟩
  let a : lastStab n := h⁻¹ * k₀H
  let b : lastStab n := h⁻¹ * a⁻¹ * h⁻¹
  refine ⟨((a : Equiv.Perm (Fin (n + 1))), a), rfl, ((b : Equiv.Perm (Fin (n + 1))), b), rfl, ?_⟩
  ext1
  · change (a : Equiv.Perm (Fin (n + 1))) * g * (b : Equiv.Perm (Fin (n + 1))) = g⁻¹
    have ha : (a : Equiv.Perm (Fin (n + 1))) = (h : Equiv.Perm (Fin (n + 1)))⁻¹ * k₀ := rfl
    have hb : (b : Equiv.Perm (Fin (n + 1))) =
        (h : Equiv.Perm (Fin (n + 1)))⁻¹ * (a : Equiv.Perm (Fin (n + 1)))⁻¹ *
          (h : Equiv.Perm (Fin (n + 1)))⁻¹ := rfl
    have hstep : (a : Equiv.Perm (Fin (n + 1))) * (g * (h : Equiv.Perm (Fin (n + 1)))⁻¹) *
        (a : Equiv.Perm (Fin (n + 1)))⁻¹ = g⁻¹ * (h : Equiv.Perm (Fin (n + 1))) := by
      rw [ha]
      have hinv : ((h : Equiv.Perm (Fin (n + 1)))⁻¹ * k₀)⁻¹ =
          k₀⁻¹ * (h : Equiv.Perm (Fin (n + 1))) := by group
      rw [hinv]
      have hassoc : (h : Equiv.Perm (Fin (n + 1)))⁻¹ * k₀ * (g * (h : Equiv.Perm (Fin (n + 1)))⁻¹) *
          (k₀⁻¹ * (h : Equiv.Perm (Fin (n + 1)))) =
          (h : Equiv.Perm (Fin (n + 1)))⁻¹ *
            (k₀ * (g * (h : Equiv.Perm (Fin (n + 1)))⁻¹) * k₀⁻¹) *
            (h : Equiv.Perm (Fin (n + 1))) := by group
      rw [hassoc, hk₀_conj]
      group
    rw [hb]
    have hfinal : (a : Equiv.Perm (Fin (n + 1))) * g *
        ((h : Equiv.Perm (Fin (n + 1)))⁻¹ * (a : Equiv.Perm (Fin (n + 1)))⁻¹ *
          (h : Equiv.Perm (Fin (n + 1)))⁻¹) =
        ((a : Equiv.Perm (Fin (n + 1))) * (g * (h : Equiv.Perm (Fin (n + 1)))⁻¹) *
          (a : Equiv.Perm (Fin (n + 1)))⁻¹) * (h : Equiv.Perm (Fin (n + 1)))⁻¹ := by group
    rw [hfinal, hstep]
    group
  · change a * h * b = h⁻¹
    simp only [b]
    group

end StabilizerAndGelfandPair

section GelfandCriterion

open scoped MonoidAlgebra

private noncomputable def invAlg (G : Type*) [Group G] : ℂ[G] →ₗ[ℂ] ℂ[G] where
  toFun := MonoidAlgebra.mapDomain (fun x : G => x⁻¹)
  map_add' := MonoidAlgebra.mapDomain_add _
  map_smul' c x := by
    ext g
    simp [MonoidAlgebra.mapDomain, Finsupp.mapDomain_smul]

private lemma invAlg_single {G : Type*} [Group G] (x : G) (c : ℂ) :
    invAlg G (MonoidAlgebra.single x c) = MonoidAlgebra.single x⁻¹ c :=
  MonoidAlgebra.mapDomain_single

private lemma invAlg_mul {G : Type*} [Group G] (a b : ℂ[G]) :
    invAlg G (a * b) = invAlg G b * invAlg G a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, mul_add, map_add, hx, hy]
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [mul_add, add_mul, map_add, hx, hy]
    | single h d =>
      simp only [MonoidAlgebra.single_mul_single, invAlg_single, mul_inv_rev, mul_comm c d]

private lemma finrank_invariants_le_one_of_gelfand
    {G : Type*} [Group G] [Fintype G] (K : Subgroup G) [Fintype K]
    (hGelfand : ∀ x : G, ∃ k₁ ∈ K, ∃ k₂ ∈ K, k₁ * x * k₂ = x⁻¹)
    {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ G U) [ρ.IsIrreducible] :
    Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype)) ≤ 1 := by
  classical
  have hKpos : (0 : ℕ) < Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
  have hK_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hKpos)
  let e : ℂ[G] := (Fintype.card K : ℂ)⁻¹ • ∑ k : K, MonoidAlgebra.single (k : G) (1 : ℂ)
  have he_mul_single : ∀ k₀ : K, e * MonoidAlgebra.single (k₀ : G) (1 : ℂ) = e := by
    intro k₀
    simp only [e, Algebra.smul_mul_assoc, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight k₀) _ _ (fun k => by simp)
  have hsingle_mul_e : ∀ k₀ : K, MonoidAlgebra.single (k₀ : G) (1 : ℂ) * e = e := by
    intro k₀
    simp only [e, Algebra.mul_smul_comm, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ (fun k => by simp)
  have he_mul_e : e * e = e := by
    conv_lhs => rhs; dsimp only [e]
    rw [Algebra.mul_smul_comm, Finset.mul_sum]
    simp only [he_mul_single, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
  have hinv_e : invAlg G e = e := by
    simp only [e, map_smul, map_sum, invAlg_single]
    congr 1
    exact Fintype.sum_equiv (Equiv.inv K) _ _ (fun k => by simp)
  have hinv_single : ∀ x : G, invAlg G (e * MonoidAlgebra.single x (1 : ℂ) * e) =
      e * MonoidAlgebra.single x (1 : ℂ) * e := by
    intro x
    rw [invAlg_mul, invAlg_mul, hinv_e, invAlg_single, ← mul_assoc]
    obtain ⟨k₁, hk₁, k₂, hk₂, hx⟩ := hGelfand x
    rw [← hx]
    have hsplit : MonoidAlgebra.single (k₁ * x * k₂) (1 : ℂ) =
        MonoidAlgebra.single k₁ (1 : ℂ) * MonoidAlgebra.single x (1 : ℂ) *
          MonoidAlgebra.single k₂ (1 : ℂ) := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hsplit]
    have h1 : e * MonoidAlgebra.single k₁ (1 : ℂ) = e := he_mul_single ⟨k₁, hk₁⟩
    have h2 : MonoidAlgebra.single k₂ (1 : ℂ) * e = e := hsingle_mul_e ⟨k₂, hk₂⟩
    calc
      e * (MonoidAlgebra.single k₁ (1 : ℂ) * MonoidAlgebra.single x (1 : ℂ) *
            MonoidAlgebra.single k₂ (1 : ℂ)) * e
          = (e * MonoidAlgebra.single k₁ (1 : ℂ)) * MonoidAlgebra.single x (1 : ℂ) *
              (MonoidAlgebra.single k₂ (1 : ℂ) * e) := by noncomm_ring
      _ = e * MonoidAlgebra.single x (1 : ℂ) * e := by rw [h1, h2]
  have hinv_all : ∀ a : ℂ[G], invAlg G (e * a * e) = e * a * e := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [mul_add, add_mul, map_add, hx, hy]
    | single x c =>
      have hsc : MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : ℂ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hpull : e * MonoidAlgebra.single x c * e = c • (e * MonoidAlgebra.single x (1 : ℂ) * e) := by
        generalize e = e'
        rw [hsc, mul_smul_comm, smul_mul_assoc]
      rw [hpull, map_smul, hinv_single]
  have hcomm : ∀ a b : ℂ[G], (e * a * e) * (e * b * e) = (e * b * e) * (e * a * e) := by
    intro a b
    have hprod : (e * a * e) * (e * b * e) = e * (a * e * b) * e := by
      calc
        (e * a * e) * (e * b * e) = e * a * (e * e) * b * e := by noncomm_ring
        _ = e * (a * e * b) * e := by rw [he_mul_e]; noncomm_ring
    calc
      (e * a * e) * (e * b * e)
          = invAlg G ((e * a * e) * (e * b * e)) := by rw [hprod, hinv_all]
      _ = invAlg G (e * b * e) * invAlg G (e * a * e) := invAlg_mul _ _
      _ = (e * b * e) * (e * a * e) := by rw [hinv_all, hinv_all]
  let W := Representation.invariants (ρ.comp K.subtype)
  let P : Module.End ℂ U := ρ.asAlgebraHom e
  have hP_apply : ∀ u : U, P u = (Fintype.card K : ℂ)⁻¹ • ∑ k : K, ρ (k : G) u := by
    intro u
    simp only [P, e, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      Representation.asAlgebraHom_single_one]
  have hP_mem : ∀ u : U, P u ∈ W := by
    intro u k₀
    change ρ (k₀ : G) (P u) = P u
    rw [hP_apply, map_smul, map_sum]
    congr 1
    simp_rw [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ (fun k => by simp)
  have hP_self : ∀ {w : U}, w ∈ W → P w = w := by
    intro w hw
    rw [hP_apply]
    have hsum : ∑ k : K, ρ (k : G) w = ∑ _k : K, w :=
      Finset.sum_congr rfl (fun k _ => hw k)
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hK_ne, one_smul]
  let Φ (a : ℂ[G]) : Module.End ℂ W :=
    { toFun := fun w => ⟨P (ρ.asAlgebraHom a w.1), hP_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp
      map_smul' := fun c w => by ext; simp }
  have hΦ_val : ∀ (a : ℂ[G]) (w : W), (Φ a w).1 = ρ.asAlgebraHom (e * a * e) w.1 := by
    intro a w
    change P (ρ.asAlgebraHom a w.1) = ρ.asAlgebraHom (e * a * e) w.1
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    change P (ρ.asAlgebraHom a w.1) = P (ρ.asAlgebraHom a (P w.1))
    rw [hP_self w.2]
  have hΦ_comm : ∀ (a b : ℂ[G]) (w : W), Φ a (Φ b w) = Φ b (Φ a w) := by
    intro a b w
    ext
    rw [hΦ_val, hΦ_val, hΦ_val, hΦ_val]
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hcomm]
  have hΦ_trans : ∀ {w₁ : W}, w₁ ≠ 0 → ∀ w₂ : W, ∃ a : ℂ[G], Φ a w₁ = w₂ := by
    intro w₁ hw₁ w₂
    have hsimple : IsSimpleModule ℂ[G] ρ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
    let w₁m : ρ.asModule := w₁.1
    let w₂m : ρ.asModule := w₂.1
    let S : Submodule ℂ[G] ρ.asModule := Submodule.span ℂ[G] {w₁m}
    have hS_ne : S ≠ ⊥ := by
      intro hbot
      have hmem : w₁m ∈ S := Submodule.subset_span (Set.mem_singleton _)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hw₁ (Subtype.ext hmem)
    have hS_top : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne
    have hw₂_mem : w₂m ∈ S := by rw [hS_top]; trivial
    rw [Submodule.mem_span_singleton] at hw₂_mem
    rcases hw₂_mem with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext
    change P (ρ.asAlgebraHom a w₁.1) = w₂.1
    have ha' : ρ.asAlgebraHom a w₁.1 = w₂.1 := ha
    rw [ha', hP_self w₂.2]
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le 1
  · obtain ⟨w₁, hw₁⟩ := exists_ne (0 : W)
    have hspan : ∀ w₂ : W, w₂ ∈ Submodule.span ℂ {w₁} := by
      intro w₂
      obtain ⟨a, ha⟩ := hΦ_trans hw₁ w₂
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Φ a)
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have hv_eq : Φ a v = μ • v := hv.apply_eq_smul
      obtain ⟨b, hb⟩ := hΦ_trans hv.2 w₁
      have hw₂_eq : w₂ = μ • w₁ := by
        calc
          w₂ = Φ a w₁ := ha.symm
          _ = Φ a (Φ b v) := by rw [hb]
          _ = Φ b (Φ a v) := hΦ_comm a b v
          _ = Φ b (μ • v) := by rw [hv_eq]
          _ = μ • Φ b v := map_smul _ _ _
          _ = μ • w₁ := by rw [hb]
      rw [hw₂_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have htop : (⊤ : Submodule ℂ W) ≤ Submodule.span ℂ {w₁} := fun w _ => hspan w
    have hle1 : Module.finrank ℂ W ≤ Module.finrank ℂ (Submodule.span ℂ {w₁}) := by
      rw [← finrank_top ℂ W]
      exact Submodule.finrank_mono htop
    exact hle1.trans (finrank_span_le_card ({w₁} : Set W) |>.trans (by simp))

end GelfandCriterion

section IrreducibilityAndMultiplicityFree

private lemma isIrreducible_of_finrank_end_eq_one
    {G : Type*} [Group G] [Fintype G]
    {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ G U)
    (hfin : Module.finrank ℂ (IntertwiningMap ρ ρ) = 1) :
    ρ.IsIrreducible := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
  have hsemisimple : ρ.IsSemisimpleRepresentation := inferInstance
  have h1_ne : (1 : IntertwiningMap ρ ρ) ≠ 0 := by
    intro h0
    have : Subsingleton (IntertwiningMap ρ ρ) := by
      refine ⟨fun f g => ?_⟩
      have hf : f = 0 := by rw [← mul_one f, h0, mul_zero]
      have hg : g = 0 := by rw [← mul_one g, h0, mul_zero]
      rw [hf, hg]
    have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := IntertwiningMap ρ ρ)
    omega
  have hnt : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro heq
    apply h1_ne
    ext u
    have hu : u ∈ (⊤ : Subrepresentation ρ) := trivial
    rw [← heq] at hu
    exact hu
  refine ⟨fun S => ?_⟩
  obtain ⟨T, hcompl⟩ := exists_isCompl S
  have hcompl_sub : IsCompl S.toSubmodule T.toSubmodule := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
    · rw [codisjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
  let projLin : U →ₗ[ℂ] U :=
    S.toSubmodule.subtype.comp (Submodule.projectionOnto S.toSubmodule T.toSubmodule hcompl_sub)
  have hproj_mem : ∀ u, projLin u ∈ S := fun u =>
    (Submodule.projectionOnto S.toSubmodule T.toSubmodule hcompl_sub u).2
  have hproj_S : ∀ {u}, u ∈ S → projLin u = u := by
    intro u hu
    change ((Submodule.projectionOnto S.toSubmodule T.toSubmodule hcompl_sub u) : U) = u
    have h := Submodule.projectionOnto_apply_left hcompl_sub ⟨u, hu⟩
    exact congrArg Subtype.val h
  have hproj_T : ∀ {u}, u ∈ T → projLin u = 0 := by
    intro u hu
    change ((Submodule.projectionOnto S.toSubmodule T.toSubmodule hcompl_sub u) : U) = 0
    have h := Submodule.projectionOnto_apply_right hcompl_sub ⟨u, hu⟩
    exact congrArg Subtype.val h
  have hproj_inter : ∀ g u, projLin (ρ g u) = ρ g (projLin u) := by
    intro g u
    have hmem : u ∈ S.toSubmodule ⊔ T.toSubmodule := by rw [hcompl_sub.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨s, hs, t, ht, rfl⟩
    rw [map_add, map_add, map_add, hproj_S hs, hproj_T ht, add_zero,
      hproj_S (S.apply_mem_toSubmodule g hs), hproj_T (T.apply_mem_toSubmodule g ht), add_zero]
  let p : IntertwiningMap ρ ρ := projLin.intertwiningMap_of_isIntertwiningMap ρ ρ hproj_inter
  have hp_idem : p * p = p := by
    ext u
    exact hproj_S (hproj_mem u)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : IntertwiningMap ρ ρ) h1_ne).mp hfin p
  have hc_sq : c * c = c := by
    have hmul : (c * c) • (1 : IntertwiningMap ρ ρ) = c • (1 : IntertwiningMap ρ ρ) := by
      calc
        (c * c) • (1 : IntertwiningMap ρ ρ) =
            (c • (1 : IntertwiningMap ρ ρ)) * (c • (1 : IntertwiningMap ρ ρ)) := by
          ext u; simp [mul_smul]
        _ = p * p := by rw [hc]
        _ = p := hp_idem
        _ = c • (1 : IntertwiningMap ρ ρ) := hc.symm
    have hsub : (c * c - c) • (1 : IntertwiningMap ρ ρ) = 0 := by
      rw [sub_smul, hmul, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 h1_ne
  have hc_cases : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hc_sq
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc_cases with rfl | rfl
  · left
    apply Subrepresentation.ext
    apply Submodule.ext
    intro u
    change u ∈ S.toSubmodule ↔ u ∈ (⊥ : Submodule ℂ U)
    rw [Submodule.mem_bot]
    refine ⟨fun hu => ?_, fun h0 => h0 ▸ S.toSubmodule.zero_mem⟩
    have h1 : p u = u := hproj_S hu
    have h2 : p u = 0 := by rw [← hc]; simp
    exact h1.symm.trans h2
  · right
    apply Subrepresentation.ext
    apply Submodule.ext
    intro u
    change u ∈ S.toSubmodule ↔ u ∈ (⊤ : Submodule ℂ U)
    simp only [Submodule.mem_top, iff_true]
    have h1 : p u = u := by rw [← hc]; simp
    rw [← h1]
    exact hproj_mem u

private lemma sum_char_mul_char_inv_eq_card
    {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ) := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  have h := Representation.char_orthonormal ρ ρ
  simp only [Nonempty.intro (Representation.Equiv.refl ρ), ↓reduceIte] at h
  calc
    ∑ g : G, ρ.character g * ρ.character g⁻¹
        = (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹) := by
            rw [mul_inv_cancel_left₀ hcard]
    _ = (Nat.card G : ℂ) * 1 := by rw [h]
    _ = (Nat.card G : ℂ) := mul_one _

private lemma isIrreducible_linHom_prod
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρV : Representation ℂ G V) [ρV.IsIrreducible]
    (ρW : Representation ℂ H W) [ρW.IsIrreducible] :
    (Representation.linHom (ρW.comp (MonoidHom.snd G H))
      (ρV.comp (MonoidHom.fst G H))).IsIrreducible := by
  let τ := Representation.linHom (ρW.comp (MonoidHom.snd G H)) (ρV.comp (MonoidHom.fst G H))
  have hcardGH : (Nat.card (G × H) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  let _ : Invertible (Nat.card (G × H) : ℂ) := invertibleOfNonzero hcardGH
  have hchar : ∀ p : G × H, τ.character p = ρW.character p.2⁻¹ * ρV.character p.1 := by
    intro p
    rw [Representation.char_linHom]
    rfl
  have hsum : ∑ p : G × H, τ.character p * τ.character p⁻¹ = (Nat.card (G × H) : ℂ) := by
    simp_rw [hchar, Prod.fst_inv, Prod.snd_inv, inv_inv]
    rw [Fintype.sum_prod_type]
    have hfactor : ∀ g : G,
        ∑ h : H, (ρW.character h⁻¹ * ρV.character g) * (ρW.character h * ρV.character g⁻¹) =
        (ρV.character g * ρV.character g⁻¹) * ∑ h : H, ρW.character h * ρW.character h⁻¹ := by
      intro g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      ring
    simp_rw [hfactor]
    rw [← Finset.sum_mul, sum_char_mul_char_inv_eq_card ρV, sum_char_mul_char_inv_eq_card ρW,
      Nat.card_prod, Nat.cast_mul]
  have hfin_c : (Module.finrank ℂ (IntertwiningMap τ τ) : ℂ) = 1 := by
    rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ τ, hsum, inv_mul_cancel₀ hcardGH]
  have hfin : Module.finrank ℂ (IntertwiningMap τ τ) = 1 := by exact_mod_cast hfin_c
  exact isIrreducible_of_finrank_end_eq_one τ hfin

private lemma finrank_intertwiningMap_res_le_one (n : ℕ)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρV : Representation ℂ (Equiv.Perm (Fin (n + 1))) V) [ρV.IsIrreducible]
    (ρW : Representation ℂ (lastStab n) W) [ρW.IsIrreducible] :
    Module.finrank ℂ (IntertwiningMap ρW (ρV.comp (lastStab n).subtype)) ≤ 1 := by
  classical
  let G := Equiv.Perm (Fin (n + 1))
  let H := lastStab n
  let τ := Representation.linHom (ρW.comp (MonoidHom.snd G H)) (ρV.comp (MonoidHom.fst G H))
  have : τ.IsIrreducible := isIrreducible_linHom_prod ρV ρW
  let e : IntertwiningMap ρW (ρV.comp (lastStab n).subtype) ≃ₗ[ℂ]
      Representation.invariants (τ.comp (diagSubgroup n).subtype) :=
    { toFun := fun f =>
        ⟨f.toLinearMap, by
          rintro ⟨⟨g, h⟩, hgh⟩
          ext w
          have hgh' : g = (h : Equiv.Perm (Fin (n + 1))) := hgh
          change ρV g (f (ρW h⁻¹ w)) = f w
          have hfi := IntertwiningMap.isIntertwining _ _ f h (ρW h⁻¹ w)
          change f (ρW h (ρW h⁻¹ w)) = ρV (h : Equiv.Perm (Fin (n + 1))) (f (ρW h⁻¹ w)) at hfi
          rw [hgh', ← hfi]
          simp [← Module.End.mul_apply, ← map_mul]⟩
      invFun := fun φ =>
        { toLinearMap := φ.1
          isIntertwining' := fun h => by
            ext w
            have hinv := φ.2 ⟨((h : Equiv.Perm (Fin (n + 1))), h), rfl⟩
            have happ := congrArg (fun f : W →ₗ[ℂ] V => f (ρW h w)) hinv
            change ρV (h : Equiv.Perm (Fin (n + 1))) (φ.1 (ρW h⁻¹ (ρW h w))) = φ.1 (ρW h w) at happ
            have hcancel : ρW h⁻¹ (ρW h w) = w := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            rw [hcancel] at happ
            exact happ.symm }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq]
  exact finrank_invariants_le_one_of_gelfand (diagSubgroup n) (gelfand_symm_pair n) τ

end IrreducibilityAndMultiplicityFree

section MainInduction

open scoped MonoidAlgebra

private lemma isIrreducible_comp_mulEquiv
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G₂ V) [ρ.IsIrreducible] :
    Representation.IsIrreducible (ρ.comp e.toMonoidHom) := by
  let iso : Subrepresentation (ρ.comp e.toMonoidHom) ≃o Subrepresentation ρ :=
    { toFun := fun S =>
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g v hv => by
            have := S.apply_mem_toSubmodule (e.symm g) hv
            simpa using this }
      invFun := fun S =>
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (e g) hv }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact iso.isSimpleOrder_iff.mpr inferInstance

private lemma exists_irreducible_subrepresentation
    {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) :
    ∃ W : Subrepresentation ρ, W.toRepresentation.IsIrreducible := by
  classical
  have hex : ∃ d : ℕ, ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ Module.finrank ℂ S.toSubmodule = d :=
    ⟨Module.finrank ℂ (⊤ : Subrepresentation ρ).toSubmodule, ⊤, by
      intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hmem : v ∈ (⊤ : Subrepresentation ρ) := trivial
      rw [h] at hmem
      exact hv hmem, rfl⟩
  let d₀ := Nat.find hex
  obtain ⟨W, hW_ne, hW_dim⟩ := Nat.find_spec hex
  refine ⟨W, ?_⟩
  have hntW : Nontrivial (Subrepresentation W.toRepresentation) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro heq
    apply hW_ne
    apply Subrepresentation.ext
    apply Submodule.ext
    intro v
    change v ∈ W.toSubmodule ↔ v ∈ (⊥ : Submodule ℂ V)
    rw [Submodule.mem_bot]
    refine ⟨fun hv => ?_, fun h0 => h0 ▸ W.toSubmodule.zero_mem⟩
    have hmem : (⟨v, hv⟩ : W.toSubmodule) ∈ (⊤ : Subrepresentation W.toRepresentation) := trivial
    rw [← heq] at hmem
    exact congrArg Subtype.val hmem
  refine ⟨fun S' => ?_⟩
  by_cases hbot : S' = ⊥
  · exact Or.inl hbot
  · right
    let S : Subrepresentation ρ :=
      { toSubmodule := S'.toSubmodule.map W.toSubmodule.subtype
        apply_mem_toSubmodule := fun g v hv => by
          rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
          exact Submodule.mem_map.mpr ⟨W.toRepresentation g w, S'.apply_mem_toSubmodule g hw, rfl⟩ }
    have hS_ne : S ≠ ⊥ := by
      intro hSbot
      apply hbot
      apply Subrepresentation.ext
      apply Submodule.ext
      intro w
      change w ∈ S'.toSubmodule ↔ w ∈ (⊥ : Submodule ℂ W.toSubmodule)
      rw [Submodule.mem_bot]
      refine ⟨fun hw => ?_, fun h0 => h0 ▸ S'.toSubmodule.zero_mem⟩
      have hmem : (w : V) ∈ S := Submodule.mem_map.mpr ⟨w, hw, rfl⟩
      rw [hSbot] at hmem
      exact Subtype.ext hmem
    have hS_le : S.toSubmodule ≤ W.toSubmodule := by
      intro v hv
      rcases Submodule.mem_map.mp hv with ⟨w, _, rfl⟩
      exact w.2
    have hdim_le : d₀ ≤ Module.finrank ℂ S.toSubmodule :=
      Nat.find_min' hex ⟨S, hS_ne, rfl⟩
    have hS_eq_W : S.toSubmodule = W.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le hS_le (hW_dim ▸ hdim_le)
    apply Subrepresentation.ext
    apply Submodule.ext
    intro w
    change w ∈ S'.toSubmodule ↔ w ∈ (⊤ : Submodule ℂ W.toSubmodule)
    simp only [Submodule.mem_top, iff_true]
    have hw_mem : (w : V) ∈ S.toSubmodule := by rw [hS_eq_W]; exact w.2
    rcases Submodule.mem_map.mp hw_mem with ⟨w', hw', hval⟩
    have : w' = w := Subtype.ext hval
    exact this ▸ hw'

private lemma symm_group_irrep_real :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin n)) V),
      ρ.IsIrreducible →
      ∃ B : LinearMap.BilinForm ℂ V,
        B.IsSymm ∧ B.Nondegenerate ∧
        ∀ (g : Equiv.Perm (Fin n)) (u v : V), B (ρ g u) (ρ g v) = B u v := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ ρ hIrred
    have : ρ.IsIrreducible := hIrred
    have : IsMulCommutative (Equiv.Perm (Fin 0)) :=
      ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
    have hdim : Module.finrank ℂ V = 1 :=
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
    have e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by simp [hdim])
    let B : LinearMap.BilinForm ℂ V :=
      LinearMap.mk₂ ℂ (fun u v => e u * e v)
        (fun u₁ u₂ v => by simp [add_mul])
        (fun c u v => by simp [mul_assoc])
        (fun u v₁ v₂ => by simp [mul_add])
        (fun c u v => by simp [mul_left_comm])
    have hB_symm : B.IsSymm := ⟨fun u v => mul_comm (e u) (e v)⟩
    have hB_sepLeft : B.SeparatingLeft := by
      intro u hu
      have h1 := hu (e.symm 1)
      simp only [B, LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply, mul_one] at h1
      exact e.injective (by simp [h1])
    refine ⟨B, hB_symm, ⟨hB_sepLeft, fun v hv => hB_sepLeft v (fun u => by rw [hB_symm.eq]; exact hv u)⟩, ?_⟩
    intro g u v
    have hg : g = 1 := Subsingleton.elim g 1
    simp [hg]
  | succ n ih =>
    intro V _ _ _ ρ hIrred
    have : ρ.IsIrreducible := hIrred
    let G := Equiv.Perm (Fin (n + 1))
    have hcardG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
    let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcardG
    -- Step 1: Every element of S_{n+1} is conjugate to its inverse, so χ_dual = χ.
    have hchar_inv : ∀ g : G, ρ.character g⁻¹ = ρ.character g := by
      intro g
      obtain ⟨k, _, hk⟩ := exists_conj_inv_fixing_last n g
      rw [← hk, Representation.char_conj]
    have hdual_dim_c : (Module.finrank ℂ (IntertwiningMap ρ ρ.dual) : ℂ) = 1 := by
      rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ.dual]
      have hsum : ∑ g : G, ρ.dual.character g * ρ.character g⁻¹ =
          ∑ g : G, ρ.character g * ρ.character g⁻¹ := by
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Representation.char_dual, hchar_inv]
      rw [hsum, sum_char_mul_char_inv_eq_card ρ, inv_mul_cancel₀ hcardG]
    have hdual_dim : Module.finrank ℂ (IntertwiningMap ρ ρ.dual) = 1 := by
      exact_mod_cast hdual_dim_c
    -- Step 2: Pick a nonzero intertwining map φ : ρ → ρ.dual; it gives a nondegenerate
    -- S_{n+1}-invariant bilinear form B with B.flip = c • B.
    obtain ⟨φ, hφ_ne⟩ : ∃ φ : IntertwiningMap ρ ρ.dual, φ ≠ 0 :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega)
    have hφ_inj : Function.Injective φ :=
      (Representation.IsIrreducible.injective_or_eq_zero φ).resolve_right hφ_ne
    let B : LinearMap.BilinForm ℂ V := φ.toLinearMap
    have hB_sepLeft : B.SeparatingLeft := by
      intro u hu
      apply hφ_inj
      ext v
      rw [map_zero]
      exact hu v
    have hB_inv : ∀ (g : G) (u v : V), B (ρ g u) (ρ g v) = B u v := by
      intro g u v
      change (φ (ρ g u)) (ρ g v) = (φ u) v
      have hfi := IntertwiningMap.isIntertwining ρ ρ.dual φ g u
      rw [hfi]
      change (φ u) (ρ g⁻¹ (ρ g v)) = (φ u) v
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    let φFlip : IntertwiningMap ρ ρ.dual :=
      { toLinearMap := B.flip
        isIntertwining' := fun g => by
          ext u v
          change B v (ρ g u) = B (ρ g⁻¹ v) u
          have h := hB_inv g (ρ g⁻¹ v) u
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
          exact h }
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' φ hφ_ne).mp hdual_dim φFlip
    have hB_flip : ∀ u v : V, B v u = c * B u v := by
      intro u v
      have h := congrArg (fun f : IntertwiningMap ρ ρ.dual => (f u) v) hc
      simpa [φFlip, B] using h.symm
    have hB_sepRight : B.SeparatingRight := by
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hφ_ne
        ext u v
        have := hB_flip v u
        rw [hc0, zero_mul] at this
        exact this
      intro v hv
      apply hB_sepLeft v
      intro u
      have := hB_flip u v
      rw [hv u, mul_zero] at this
      exact this
    have hB_nondeg : B.Nondegenerate := ⟨hB_sepLeft, hB_sepRight⟩
    -- Step 3: Restrict to H = lastStab n and pick an irreducible H-subrepresentation W₀.
    have hntV : Nontrivial V := by
      have hsimple : IsSimpleModule ℂ[G] ρ.asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
      exact IsSimpleModule.nontrivial ℂ[G] ρ.asModule
    let ρH : Representation ℂ (lastStab n) V := ρ.comp (lastStab n).subtype
    obtain ⟨W₀, hW₀_irred⟩ := exists_irreducible_subrepresentation ρH
    have : W₀.toRepresentation.IsIrreducible := hW₀_irred
    -- Step 4: Apply the induction hypothesis to W₀ via lastStabEquiv n.
    let eH : Equiv.Perm (Fin n) ≃* lastStab n := (lastStabEquiv n).symm
    have : Representation.IsIrreducible (W₀.toRepresentation.comp eH.toMonoidHom) :=
      isIrreducible_comp_mulEquiv eH W₀.toRepresentation
    obtain ⟨B₀, hB₀_symm, hB₀_nondeg, hB₀_inv_Sn⟩ :=
      ih W₀.toSubmodule (W₀.toRepresentation.comp eH.toMonoidHom) inferInstance
    have hB₀_inv : ∀ (h : lastStab n) (w₁ w₂ : W₀.toSubmodule),
        B₀ (W₀.toRepresentation h w₁) (W₀.toRepresentation h w₂) = B₀ w₁ w₂ := by
      intro h w₁ w₂
      have := hB₀_inv_Sn (eH.symm h) w₁ w₂
      simpa using this
    let e₀ : W₀.toRepresentation.Equiv W₀.toRepresentation.dual :=
      Representation.Equiv.mk (B₀.toDual hB₀_nondeg) (fun h => by
        ext w₁ w₂
        change B₀ (W₀.toRepresentation h w₁) w₂ = B₀ w₁ (W₀.toRepresentation h⁻¹ w₂)
        have hstep := hB₀_inv h w₁ (W₀.toRepresentation h⁻¹ w₂)
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hstep
        exact hstep)
    -- Step 5: Build the H-intertwining map α : V → W₀ adjoint to B|_{V × W₀} via B₀.
    let resB : V →ₗ[ℂ] Module.Dual ℂ W₀.toSubmodule :=
      { toFun := fun v => (B v).comp W₀.toSubmodule.subtype
        map_add' := fun v₁ v₂ => by ext w; simp
        map_smul' := fun a v => by ext w; simp }
    let α : IntertwiningMap ρH W₀.toRepresentation :=
      { toLinearMap := e₀.symm.toLinearMap.comp resB
        isIntertwining' := fun h => by
          apply LinearMap.ext
          intro v
          apply e₀.injective
          change e₀ (e₀.symm (resB (ρH h v))) = e₀ (W₀.toRepresentation h (e₀.symm (resB v)))
          have he₀h : e₀ (W₀.toRepresentation h (e₀.symm (resB v))) =
              W₀.toRepresentation.dual h (e₀ (e₀.symm (resB v))) :=
            IntertwiningMap.isIntertwining _ _ e₀.toIntertwiningMap h (e₀.symm (resB v))
          rw [e₀.apply_symm_apply, he₀h, e₀.apply_symm_apply]
          ext w
          change B (ρ (h : G) v) (w : V) = B v (ρ (h : G)⁻¹ (w : V))
          have hstep := hB_inv (h : G) v (ρ (h : G)⁻¹ (w : V))
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hstep
          exact hstep }
    have hntW₀ : Nontrivial W₀.toSubmodule := by
      have hsimple : IsSimpleModule ℂ[lastStab n] W₀.toRepresentation.asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule W₀.toRepresentation).mp inferInstance
      exact IsSimpleModule.nontrivial ℂ[lastStab n] W₀.toRepresentation.asModule
    obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : W₀.toSubmodule)
    have hα_ne : α ≠ 0 := by
      intro hα0
      have hw₀_val_ne : (w₀ : V) ≠ 0 := fun h => hw₀_ne (Subtype.ext h)
      have hzero : ∀ v : V, B v (w₀ : V) = 0 := by
        intro v
        have hv : α v = 0 := by rw [hα0]; rfl
        have hv' : resB v = 0 := e₀.symm.injective (by simpa [α] using hv)
        have hv'' := congrArg (fun f : Module.Dual ℂ W₀.toSubmodule => f w₀) hv'
        exact hv''
      exact hw₀_val_ne (hB_sepRight (w₀ : V) hzero)
    have hα_surj : Function.Surjective α :=
      (Representation.IsIrreducible.surjective_or_eq_zero α).resolve_right hα_ne
    -- Split ker α by Maschke's theorem to get an H-subrep W₁ ≅ W₀ on which α is bijective.
    have : NeZero (Nat.card (lastStab n) : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
    have hsemiH : ρH.IsSemisimpleRepresentation := inferInstance
    obtain ⟨W₁, hW₁_compl⟩ := exists_isCompl α.ker
    let αW₁ : IntertwiningMap W₁.toRepresentation W₀.toRepresentation :=
      { toLinearMap := α.toLinearMap.comp W₁.toSubmodule.subtype
        isIntertwining' := fun h => by
          apply LinearMap.ext
          intro w
          exact IntertwiningMap.isIntertwining _ _ α h w.1 }
    have hαW₁_bij : Function.Bijective αW₁ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have hsub : (x - y : W₁.toSubmodule).1 ∈ α.ker ⊓ W₁ := by
          refine ⟨?_, (x - y).2⟩
          change α (x.1 - y.1) = 0
          rw [map_sub, sub_eq_zero]
          exact hxy
        rw [hW₁_compl.inf_eq_bot] at hsub
        exact sub_eq_zero.mp (Subtype.ext hsub)
      · intro w
        obtain ⟨v, hv⟩ := hα_surj w
        have hmem : v ∈ α.ker.toSubmodule ⊔ W₁.toSubmodule := by
          have : (α.ker ⊔ W₁).toSubmodule = ⊤ :=
            congrArg Subrepresentation.toSubmodule hW₁_compl.sup_eq_top
          rw [← Subrepresentation.toSubmodule_sup, this]
          trivial
        rcases Submodule.mem_sup.mp hmem with ⟨k, hk, w₁, hw₁, rfl⟩
        refine ⟨⟨w₁, hw₁⟩, ?_⟩
        change α w₁ = w
        have hk0 : α k = 0 := hk
        rw [← hv, map_add, hk0, zero_add]
    let β : W₁.toRepresentation.Equiv W₀.toRepresentation := αW₁.ofBijective hαW₁_bij
    -- Compare the two inclusions ι₀, ι₁ : W₀ → V via multiplicity-freeness.
    let ι₀ : IntertwiningMap W₀.toRepresentation ρH :=
      { toLinearMap := W₀.toSubmodule.subtype
        isIntertwining' := fun _ => by ext; rfl }
    let inclW₁ : IntertwiningMap W₁.toRepresentation ρH :=
      { toLinearMap := W₁.toSubmodule.subtype
        isIntertwining' := fun _ => by ext; rfl }
    let ι₁ : IntertwiningMap W₀.toRepresentation ρH := inclW₁.comp β.symm.toIntertwiningMap
    have hι₀_ne : ι₀ ≠ 0 := by
      intro h0
      have := congrArg (fun f : IntertwiningMap W₀.toRepresentation ρH => f w₀) h0
      exact hw₀_ne (Subtype.ext this)
    have hmult : Module.finrank ℂ (IntertwiningMap W₀.toRepresentation ρH) ≤ 1 :=
      finrank_intertwiningMap_res_le_one n ρ W₀.toRepresentation
    have hmult_pos : 0 < Module.finrank ℂ (IntertwiningMap W₀.toRepresentation ρH) :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ⟨ι₀, hι₀_ne⟩
    have hmult_eq : Module.finrank ℂ (IntertwiningMap W₀.toRepresentation ρH) = 1 :=
      le_antisymm hmult hmult_pos
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' ι₀ hι₀_ne).mp hmult_eq ι₁
    have hα_w₀_ne : α (w₀ : V) ≠ 0 := by
      intro h0
      have h1 : α (ι₁ w₀) = w₀ := by
        change αW₁ (β.symm w₀) = w₀
        exact β.apply_symm_apply w₀
      have h2 : α (ι₁ w₀) = 0 := by
        rw [← ht]
        change α (t • (w₀ : V)) = 0
        rw [map_smul, h0, smul_zero]
      exact hw₀_ne (h1.symm.trans h2)
    have hres_w₀_ne : resB (w₀ : V) ≠ 0 := by
      intro h0
      apply hα_w₀_ne
      change e₀.symm (resB (w₀ : V)) = 0
      rw [h0, map_zero]
    have hex_w₂ : ∃ w₂ : W₀.toSubmodule, B (w₀ : V) (w₂ : V) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hres_w₀_ne
      ext w₂
      exact hall w₂
    obtain ⟨w₂, hBw₀w₂⟩ := hex_w₂
    -- Step 6: B|_{W₀ × W₀} is an H-intertwining map W₀ → W₀*, hence a scalar multiple of e₀,
    -- hence symmetric; evaluating on (w₀, w₂) forces c = 1!
    let B_res : IntertwiningMap W₀.toRepresentation W₀.toRepresentation.dual :=
      { toLinearMap := resB.comp W₀.toSubmodule.subtype
        isIntertwining' := fun h => by
          ext u v
          change B (ρ (h : G) (u : V)) (v : V) = B (u : V) (ρ (h : G)⁻¹ (v : V))
          have hstep := hB_inv (h : G) (u : V) (ρ (h : G)⁻¹ (v : V))
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hstep
          exact hstep }
    let compEquiv : IntertwiningMap W₀.toRepresentation W₀.toRepresentation.dual ≃ₗ[ℂ]
        IntertwiningMap W₀.toRepresentation W₀.toRepresentation :=
      { toFun := fun f => e₀.symm.toIntertwiningMap.comp f
        invFun := fun f => e₀.toIntertwiningMap.comp f
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp
        left_inv := fun f => by ext w; simp
        right_inv := fun f => by ext w; simp }
    have hW₀_dual_dim :
        Module.finrank ℂ (IntertwiningMap W₀.toRepresentation W₀.toRepresentation.dual) = 1 := by
      rw [compEquiv.finrank_eq]
      exact Representation.IsIrreducible.finrank_intertwiningMap_self W₀.toRepresentation
    have he₀_ne : e₀.toIntertwiningMap ≠ 0 := by
      intro h0
      have := congrArg (fun f : IntertwiningMap W₀.toRepresentation W₀.toRepresentation.dual => f w₀) h0
      have : e₀ w₀ = 0 := this
      exact hw₀_ne (e₀.injective (by simp [this]))
    obtain ⟨μ, hμ⟩ :=
      (finrank_eq_one_iff_of_nonzero' e₀.toIntertwiningMap he₀_ne).mp hW₀_dual_dim B_res
    have hB_res_eq : ∀ u v : W₀.toSubmodule, B (u : V) (v : V) = μ * B₀ u v := by
      intro u v
      have h := congrArg
        (fun f : IntertwiningMap W₀.toRepresentation W₀.toRepresentation.dual => (f u) v) hμ
      simpa [B_res, resB, e₀, LinearMap.BilinForm.toDual_def] using h.symm
    have hsym_pair : B (w₂ : V) (w₀ : V) = B (w₀ : V) (w₂ : V) := by
      rw [hB_res_eq w₂ w₀, hB_res_eq w₀ w₂, hB₀_symm.eq w₂ w₀]
    have hc_eq_one : c = 1 := by
      have h1 : c * B (w₀ : V) (w₂ : V) = 1 * B (w₀ : V) (w₂ : V) := by
        rw [← hB_flip (w₀ : V) (w₂ : V), hsym_pair, one_mul]
      exact mul_right_cancel₀ hBw₀w₂ h1
    refine ⟨B, ⟨fun u v => ?_⟩, hB_nondeg, hB_inv⟩
    have := hB_flip u v
    rw [hc_eq_one, one_mul] at this
    exact this.symm

end MainInduction

end Mo507444Proof

theorem OMA.solution : type_of% @OMA.S_mo_507444.main :=
  Mo507444Proof.symm_group_irrep_real
