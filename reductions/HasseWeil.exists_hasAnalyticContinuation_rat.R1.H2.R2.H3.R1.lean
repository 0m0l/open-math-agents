import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1
-- Credit: @drdedge

/-!
# Non-semistable modularity from finite residual tests

At a fixed level, lift finite Hecke congruences by correcting a vector in
the integral lattice of defects. Finite-dimensionality gives a single
form solving every coprime-index equation. Depleting the level primes
then supplies a normalised eigenform after level raising. At the least
level carrying its system away from the exceptional set, recover the
conductor support and remaining local coefficients.

The local arithmetic calculations adapt the Hasse–Weil semistable
Euler coefficient proof and minimal-level reduction by @drdedge.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1

open scoped Classical
open IsDedekindDomain NumberField Rat.HeightOneSpectrum
/-- Bounded tests at unbounded residual primes with first coefficient nonzero modulo ℓ. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ N : ℕ, 0 < N ∧ ∀ bound b : ℕ, ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        ∃ u : ℤ, a 1 = u ∧ ¬ (ℓ : ℤ) ∣ u ∧
        ∀ p : ℕ, p.Prime → p ≤ bound → ¬ p ∣ N →
          ∀ n : ℕ, 0 < n → n ≤ bound → n.Coprime N → ∃ z : ℤ,
          a (p*n) + (if p ∣ n then (p : ℂ) * a (n/p) else 0) -
            (E.LFunction p : ℂ) * a n = (ℓ : ℂ) * z


/-- General-level Eichler–Shimura with descent from oldforms. If the prime
eigenvalues are integral outside a finite set, the primitive constituent
at some level D ≤ N is realised by a rational elliptic curve. At equal
level there is no oldform ambiguity. -/
def H2 : Prop :=
  ∀ S N : ℕ, 0 < S → 0 < N →
  ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    a 1 = 1 →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) =
        a p * a n) →
    (∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ z : ℤ, a p = (z : ℂ)) →
    ∃ D : ℕ, 0 < D ∧ D ≤ N ∧
      ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      c 1 = 1 ∧
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        c (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) =
          c p * c n) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ S*N → c p = a p) ∧
      (D = N → c = a) ∧
      ∃ A : WeierstrassCurve ℚ, A.IsElliptic ∧
        ∀ p : ℕ, p.Prime → c p = (A.LFunction p : ℂ) ∧
          c (p^2) = (A.LFunction (p^2) : ℂ)

/-- Equality of traces off a finite set controls the first two coefficients
everywhere. It suffices to compare torsion at arbitrarily large primes. -/
def H3 : Prop :=
  ∀ E A : WeierstrassCurve ℚ, E.IsElliptic → A.IsElliptic →
  ∀ B : ℕ, 0 < B → (∀ q : ℕ, q.Prime → ¬ q ∣ B → E.LFunction q = A.LFunction q) →
  ∀ p : ℕ, p.Prime →
    E.LFunction p = A.LFunction p ∧ E.LFunction (p ^ 2) = A.LFunction (p ^ 2)

/-- Simultaneously deplete the level primes, preserving every coprime-index coefficient. -/
def H4 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ M : ℕ, 0 < M ∧ (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∣ N)) ∧
      ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (∀ n : ℕ, (∃ p ∈ N.primeFactors, p ∣ n) → (UpperHalfPlane.qExpansion 1 g).coeff n = 0) ∧
        ∀ n : ℕ, (∀ p ∈ N.primeFactors, ¬ p ∣ n) → (UpperHalfPlane.qExpansion 1 g).coeff n = (UpperHalfPlane.qExpansion 1 f).coeff n

section Dimensions
open UpperHalfPlane
open scoped ModularForm MatrixGroups

namespace HasseDimension
noncomputable section

/-- A finite set of point evaluations detects level-one forms of a fixed weight. -/
theorem detects (k : ℤ) : ∃ S : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ S, f z = 0) → f = 0 := by
  classical
  let K (S : Finset ℍ) : Submodule ℂ (ModularForm 𝒮ℒ k) := {
    carrier := { f | ∀ z ∈ S, f z = 0 }
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg z hz
      change f z + g z = 0
      rw [hf z hz, hg z hz, add_zero]
    smul_mem' := by
      intro c f hf z hz
      change c • f z = 0
      rw [hf z hz, smul_zero] }
  obtain ⟨_, ⟨S, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (Set.range K) ⟨_, ∅, rfl⟩
  refine ⟨S, fun f hf => ?_⟩
  ext z
  have le : K (insert z S) ≤ K S := fun _ h x hx => h x (Finset.mem_insert_of_mem hx)
  have eq : K (insert z S) = K S :=
    le.eq_or_lt.resolve_right (hmin _ ⟨_, rfl⟩)
  have hf' : f ∈ K (insert z S) := eq.symm ▸ (show f ∈ K S from hf)
  exact hf' z (Finset.mem_insert_self _ _)

/-- The norm takes a cusp form to a level-one modular form, detecting nonvanishing.
Its value at a point vanishes whenever the input does, by the identity coset. -/
theorem cuspFinite (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm Γ k) := by
  classical
  obtain ⟨S, hs⟩ := detects (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  let ev : CuspForm Γ k →ₗ[ℂ] (↥S → ℂ) := {
    toFun := fun f z => f z.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective ev
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  suffices h : ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff] using h
  apply hs
  intro z hz
  have h : f z = 0 := congrFun hf ⟨z, hz⟩
  simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa using h⟩

end
end HasseDimension
end Dimensions
section Lift
open UpperHalfPlane
open scoped nonZeroDivisors
variable {N : ℕ} [NeZero N]
/-- There is one form satisfying every bounded test at the fixed level. -/
lemma stabilise (t : ℕ → ℂ) (tests : ∀ bound : ℕ,
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        a 1 = 1 ∧
        ∀ p : ℕ, p.Prime → p ≤ bound → ¬ p ∣ N →
          ∀ n : ℕ, 0 < n → n ≤ bound → n.Coprime N →
          a (p*n) + (if p ∣ n then (p : ℂ) * a (n/p) else 0) =
            t p * a n) :
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        a 1 = 1 ∧
        ∀ p : ℕ, p.Prime → ¬ p ∣ N →
          ∀ n : ℕ, 0 < n → n.Coprime N →
          a (p*n) + (if p ∣ n then (p : ℂ) * a (n/p) else 0) =
            t p * a n := by
  have period : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods; simp
  have := HasseDimension.cuspFinite ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
  let c : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ] (ℕ → ℂ) := {
    toFun := fun f n => (UpperHalfPlane.qExpansion 1 f).coeff n
    map_add' := by
      intro f g
      ext n
      change (UpperHalfPlane.qExpansion 1 (⇑f + ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos period f g]
      simp
    map_smul' := by
      intro a f
      ext n
      change (UpperHalfPlane.qExpansion 1 (a • ⇑f)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos period a f]
      simp }
  let K : ℕ → Submodule ℂ (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) := fun B => {
    carrier := {f | ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ N →
          ∀ n : ℕ, 0 < n → n ≤ B → n.Coprime N →
          c f (p*n) + (if p ∣ n then (p : ℂ) * c f (n/p) else 0) =
            t p * c f n}
    zero_mem' := by simp
    add_mem' := by
      intro a b ea eb p hp hpb hpn n hn hnb hc
      have e := ea p hp hpb hpn n hn hnb hc
      have e' := eb p hp hpb hpn n hn hnb hc
      simp only [map_add, Pi.add_apply]
      split_ifs at * <;> linear_combination e + e'
    smul_mem' := by
      intro x a ea p hp hpb hpn n hn hnb hc
      have e := ea p hp hpb hpn n hn hnb hc
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs at * <;> linear_combination x * e }
  have anti : Antitone K := by
    intro i j hij a ha p hp hpi hpn n hn hni hc
    exact ha p hp (hpi.trans hij) hpn n hn (hni.trans hij) hc
  have ex : ∃ d, ∃ B, Module.finrank ℂ (K B) = d := ⟨_, 0, rfl⟩
  obtain ⟨B, hB⟩ := Nat.find_spec ex
  obtain ⟨f,h1,he⟩ := tests B
  have hf : f ∈ K B := he
  refine ⟨f,h1,?_⟩
  intro p hp hpn n hn hc
  let D := B + p + n
  have sub := anti (show B ≤ D by unfold D; omega)
  have eq : K D = K B := Submodule.eq_of_le_of_finrank_eq sub
    (le_antisymm (Submodule.finrank_mono sub) (hB ▸ Nat.find_min' ex ⟨D, rfl⟩))
  have hd : f ∈ K D := eq.symm ▸ hf
  exact hd p hp (by unfold D; omega) hpn n hn (by unfold D; omega) hc

/-- Any fixed integral lattice is saturated at all sufficiently large primes. -/
theorem eventually_saturated {ι : Type} [Finite ι] (D : Submodule ℤ (ι → ℤ)) :
    ∃ b : ℕ, ∀ ℓ : ℕ, b < ℓ → ℓ.Prime → ∀ z : ι → ℤ, ℓ • z ∈ D → z ∈ D := by
  let Q := (ι → ℤ) ⧸ D
  let T := Submodule.torsion ℤ Q
  let : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  refine ⟨Nat.card T, ?_⟩
  intro ℓ hℓ hp z hz
  have hc : (Nat.card T).Coprime ℓ :=
    (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hℓ)
      (Nat.le_of_dvd Nat.card_pos h))).symm
  let x : Q := D.mkQ z
  have hx : ℓ • x = 0 := by
    change ℓ • D.mkQ z = 0
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero D).mpr hz
  have ht : x ∈ T := by
    apply (Submodule.mem_torsion_iff x).mpr
    refine ⟨⟨(ℓ : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)⟩, ?_⟩
    change (ℓ : ℤ) • x = 0
    rwa [Nat.cast_smul_eq_nsmul ℤ]
  have h0 : (⟨x, ht⟩ : T) = 0 := by
    apply hc.nsmul_right_bijective.injective
    change ℓ • (⟨x, ht⟩ : T) = ℓ • (0 : T)
    rw [smul_zero]
    exact Subtype.ext hx
  exact (Submodule.Quotient.mk_eq_zero D).mp (congrArg Subtype.val h0)

/-- Lift a vector with nonzero first coefficient modulo ℓ to the exact kernel.
Only the first coefficient and the defects have to be integral. -/
theorem exact_of_residual {ι : Type} [Finite ι] (V : Submodule ℂ (ℕ → ℂ))
    (d : (ℕ → ℂ) →ₗ[ℂ] (ι → ℂ))
    (h : ∀ b : ℕ, ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ∃ a ∈ V, ∃ u : ℤ, a 1 = u ∧ ¬ (ℓ : ℤ) ∣ u ∧
      ∀ i, ∃ z : ℤ, d a i = (ℓ : ℂ) * z) :
    ∃ a ∈ V, a 1 ≠ 0 ∧ d a = 0 := by
  let D : Submodule ℤ (ι → ℤ) := {
    carrier := {z | ∃ a ∈ V, ∃ r : ℤ, a 1 = (r : ℂ) ∧ ∀ i, d a i = (z i : ℂ)}
    zero_mem' := by
      refine ⟨0, V.zero_mem, 0, ?_, ?_⟩ <;> simp
    add_mem' := by
      rintro z w ⟨a, ha, r, ar, da⟩ ⟨c, hc, s, cs, dc⟩
      refine ⟨a + c, V.add_mem ha hc, r + s, ?_, ?_⟩
      · simp [ar, cs]
      · intro i
        simp [da, dc]
    smul_mem' := by
      rintro m z ⟨a, ha, r, ar, da⟩
      refine ⟨(m : ℂ) • a, V.smul_mem _ ha, m*r, ?_, ?_⟩
      · simp [ar]
      · intro i
        simp [da] }
  obtain ⟨b, sat⟩ := eventually_saturated D
  obtain ⟨ℓ, hb, hp, a, ha, u, h1, hu, hd⟩ := h b
  choose z hz using hd
  have hd' : ℓ • z ∈ D := by
    refine ⟨a, ha, u, h1, ?_⟩
    intro i
    simp only [hz, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  obtain ⟨c, hc, r, cr, dc⟩ := sat ℓ hb hp z hd'
  refine ⟨a - (ℓ : ℂ) • c, V.sub_mem ha (V.smul_mem _ hc), ?_, ?_⟩
  · intro hz0
    have e := hz0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, cr,
      sub_eq_zero] at e
    have e' : u = (ℓ : ℤ) * r := by exact_mod_cast e
    exact hu ⟨r, e'⟩

  · ext i
    simp [hz, dc]

theorem finite_tests (h : H1) :
    ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ N : ℕ, 0 < N ∧ ∀ bound : ℕ,
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        a 1 = 1 ∧
        ∀ p : ℕ, p.Prime → p ≤ bound → ¬ p ∣ N →
          ∀ n : ℕ, 0 < n → n ≤ bound → n.Coprime N →
          a (p*n) + (if p ∣ n then (p : ℂ) * a (n/p) else 0) =
            (E.LFunction p : ℂ) * a n := by
  intro A B hAB E hns
  obtain ⟨N,hN,ht⟩ := h A B hAB hns
  refine ⟨N,hN,?_⟩
  intro bound
  let : NeZero N := ⟨hN.ne'⟩
  have period : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods; simp
  let c : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ] (ℕ → ℂ) := {
    toFun := fun f n => (UpperHalfPlane.qExpansion 1 f).coeff n
    map_add' := by
      intro f g
      ext n
      change (UpperHalfPlane.qExpansion 1 (⇑f + ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos period f g]
      simp
    map_smul' := by
      intro a f
      ext n
      change (UpperHalfPlane.qExpansion 1 (a • ⇑f)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos period a f]
      simp }

  let I := { i : Fin (bound+1) × Fin (bound+1) //
    i.1.val.Prime ∧ ¬ i.1.val ∣ N ∧ 0 < i.2.val ∧ i.2.val.Coprime N }
  let p : I → ℕ := fun i => i.val.1.val
  let n : I → ℕ := fun i => i.val.2.val
  let t := fun i : I => (E.LFunction (p i) : ℂ)
  let d : (ℕ → ℂ) →ₗ[ℂ] (I → ℂ) := {
    toFun := fun a i => a (p i * n i) +
      (if p i ∣ n i then (p i : ℂ) * a (n i / p i) else 0) - t i * a (n i)
    map_add' := by
      intro a b
      ext i
      simp only [Pi.add_apply]
      split <;> ring
    map_smul' := by
      intro x a
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split <;> ring }
  obtain ⟨a, ha, hne, heq⟩ := exact_of_residual (LinearMap.range c) d (by
    intro b
    obtain ⟨ℓ, hl, hp, f, u, h1, hu, hf⟩ := ht bound b
    refine ⟨ℓ, hl, hp, c f, ⟨f,rfl⟩, u, h1, hu, ?_⟩
    intro i
    exact hf (p i) i.property.1 (Nat.le_of_lt_succ i.val.1.isLt) i.property.2.1
      (n i) i.property.2.2.1 (Nat.le_of_lt_succ i.val.2.isLt) i.property.2.2.2)
  obtain ⟨f, hf⟩ := ha
  let g := (a 1)⁻¹ • f
  have hcg : c g = (a 1)⁻¹ • a := by rw [show g = (a 1)⁻¹ • f from rfl,map_smul,hf]
  have hg : d (c g) = 0 := by rw [hcg, map_smul, heq,smul_zero]
  refine ⟨g,?_,?_⟩
  · change c g 1 = 1
    rw [hcg,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hne]
  · intro q hq hqb hgood m hm hmb hcop
    let i : I := ⟨(⟨q, Nat.lt_succ_of_le hqb⟩, ⟨m, Nat.lt_succ_of_le hmb⟩), hq, hgood, hm, hcop⟩
    exact sub_eq_zero.mp (congrFun hg i)

lemma weak (residual : H1) (depletion : H4) :
    ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ S N : ℕ, 0 < S ∧ 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        a 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
          a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) =
            a p * a n) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ S → a p = (E.LFunction p : ℂ)) := by
  intro A B hAB E hns
  have tests := finite_tests residual
  obtain ⟨N,hN,forms⟩ := tests A B hAB hns
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨f,hone,he⟩ := stabilise (N := N) (fun p => (E.LFunction p : ℂ)) forms
  obtain ⟨M,hM,hlev,g,hz,hk⟩ := depletion N hN f
  let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
  let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
  have good (n : ℕ) (hn : n.Coprime N) : b n = a n := by
    apply hk
    intro p hp hd
    have cp := Nat.Coprime.of_dvd_left hd hn
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp cp
      (Nat.dvd_of_mem_primeFactors hp)
  have bad (n : ℕ) (hn : ¬ n.Coprime N) : b n = 0 := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n.gcd N ≠ 1 from hn)
    obtain ⟨hp1,hp2⟩ := Nat.dvd_gcd_iff.mp hd
    exact hz n ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp2,hN.ne'⟩,hp1⟩
  have prime (p : ℕ) (hp : p.Prime) (h : ¬ p ∣ N) : b p = (E.LFunction p : ℂ) := by
    rw [good p (hp.coprime_iff_not_dvd.mpr h)]
    have e := he p hp h 1 Nat.one_pos (Nat.coprime_one_left _)
    simpa [a,hp.not_dvd_one,hone] using e
  refine ⟨N,M,hN,hM,g,(good 1 (Nat.coprime_one_left _)).trans hone,?_,prime⟩
  intro p hp n hn
  change b (p*n) + (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n
  simp only [hlev p hp]
  by_cases hd : p ∣ N
  · have notcp : ¬ p.Coprime N := mt hp.coprime_iff_not_dvd.mp (not_not.mpr hd)
    have notprod : ¬ (p*n).Coprime N := fun h =>
      notcp (Nat.Coprime.of_dvd_left (dvd_mul_right p n) h)
    rw [if_pos hd,bad p notcp,bad _ notprod,zero_mul,add_zero]
  rw [if_neg hd, prime p hp hd]
  have cp := hp.coprime_iff_not_dvd.mpr hd
  by_cases hc : n.Coprime N
  · rw [good _ (cp.mul_left hc),good n hc]
    have e := he p hp hd n hn hc
    by_cases h : p ∣ n
    · rw [if_pos h,good _ (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd h) hc)]
      rw [if_pos h] at e
      exact e
    · rw [if_neg h] at e ⊢
      exact e
  · have notprod : ¬ (p*n).Coprime N := fun h =>
      hc (Nat.Coprime.of_dvd_left (dvd_mul_left n p) h)
    rw [bad _ notprod,bad n hc,mul_zero]
    split_ifs with h
    · have hnc : ¬ (n/p).Coprime N := by
        intro hh
        have h' := cp.mul_left hh
        rw [Nat.mul_div_cancel' h] at h'
        exact hc h'
      rw [bad _ hnc,mul_zero,zero_add]
    · exact zero_add _

end Lift
open IsDedekindDomain NumberField ArithmeticFunction Filter
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

/-- Away from p a local factor acts as the identity at p^k. -/
lemma away {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (F : PowerSeries ℤ) (hF : F.constantCoeff = 1) (g : ArithmeticFunction ℤ) (k : ℕ) :
    (ofPowerSeries q F * g) (p ^ k) = g (p ^ k) := by
  rw [mul_apply, Finset.sum_eq_single (1, p ^ k)]
  · simp [ofPowerSeries_apply_one, hF]
  · rintro ⟨a,b⟩ hab hne'
    have he : a * b = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have ha : a ≠ 1 := by
      rintro rfl
      simp at he
      exact hne' (by simp [he])
    change ofPowerSeries q F a * g b = 0
    rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply', Pi.zero_apply, zero_mul]
    rintro ⟨j, rfl⟩
    have hj : j ≠ 0 := by rintro rfl; simp at ha
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (show q ∣ p ^ k by rw [← he]; exact dvd_mul_of_dvd_left (dvd_pow_self q hj) b)))
  · simp [Nat.mem_divisorsAntidiagonal, hp.ne_zero]

/-- Only one factor of the Euler product contributes at powers of its prime. -/
lemma extractFactor {ι : Type} (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (hi : Function.Injective q) (F : ι → PowerSeries ℤ) (hF : ∀ i, (F i).constantCoeff = 1)
    (i : ι) (k : ℕ) :
    eulerProduct (fun j => ofPowerSeries (q j) (F j)) (q i ^ k) =
      PowerSeries.coeff k (F i) := by
  classical
  let hNorth : Northcott q := ⟨fun b => (Set.finite_Iic b).preimage hi.injOn⟩
  obtain ⟨s, hs, his⟩ := ((tendsTo_eulerProduct_ofPowerSeries q F hF (q i ^ k)).and
    (eventually_ge_atTop ({i} : Finset ι))).exists
  have hm : i ∈ s := his (Finset.mem_singleton_self i)
  rw [← hs, ← Finset.prod_erase_mul _ _ hm]
  generalize ht : s.erase i = t
  have hn : i ∉ t := by simp [← ht]
  clear ht
  induction t using Finset.induction_on with
  | empty => simp [ofPowerSeries_apply_pow (hq i).one_lt]
  | @insert j t hj ih =>
    simp only [Finset.mem_insert, not_or] at hn
    rw [Finset.prod_insert hj, mul_assoc, away (hq i) (hq j) (fun h => hn.1 (hi h).symm)
      _ (hF j), ih hn.2]

open PowerSeries in
/-- Extract the first coefficient and the order-two recurrence at once. -/
lemma inverseRec (a d : ℤ) (F : PowerSeries ℤ)
    (h : F * (1 - C a * X + C d * X ^ 2) = 1) (h0 : F.constantCoeff = 1) :
    coeff 1 F = a ∧ ∀ k : ℕ, coeff (k + 2) F =
      a * coeff (k + 1) F - d * coeff k F := by
  rw [mul_add, mul_sub, mul_one, ← mul_assoc F (C a), pow_two, ← mul_assoc F (C d),
    ← mul_assoc (F * C d)] at h
  constructor
  · have h1 := congrArg (coeff (0 + 1)) h
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_zero_mul_X,
      coeff_zero_eq_constantCoeff, h0, one_mul, add_zero, coeff_one, if_neg (by decide : 0+1 ≠ (0:ℕ))] at h1
    exact sub_eq_zero.mp h1
  · intro k
    have h2 := congrArg (coeff (k + 1 + 1)) h
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_one,
      if_neg (Nat.succ_ne_zero _)] at h2
    linear_combination h2

open Rat.HeightOneSpectrum
lemma residueSize (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v).val := by
  let p := primesEquiv v
  let hp : Fact p.val.Prime := ⟨p.property⟩
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p.val))
  rw [Nat.card_congr e'.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

lemma localCoeff (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    W.LFunction ((primesEquiv v).val ^ k) =
      PowerSeries.coeff k ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)) := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp_rw [residueSize]
  exact extractFactor (fun w : HeightOneSpectrum (𝓞 ℚ) => (primesEquiv w).val)
    (fun w => (primesEquiv w).property) (fun _ _ h => primesEquiv.injective (Subtype.ext h))
    (fun w => (W.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun _ => localPowerSeries_constantCoeff _) v k

open Polynomial in
lemma localShape {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (d : ℤ) (hd : ((W.minimal R).HasGoodReduction R →
      d = Nat.card (IsLocalRing.ResidueField R)) ∧
      (¬ (W.minimal R).HasGoodReduction R → d = 0)) :
    let F := W.localPowerSeries R
    ((W.minimal R).HasGoodReduction R → PowerSeries.coeff 1 F =
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
      Nat.card ((W.minimal R).reduction R).toAffine.Point) ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) F =
      PowerSeries.coeff 1 F * PowerSeries.coeff (k + 1) F - d * PowerSeries.coeff k F := by
  classical
  let t := (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
    Nat.card ((W.minimal R).reduction R).toAffine.Point
  have hs : ∃ a : ℤ, W.localPolynomial R = 1 - C a * X + C d * X ^ 2 ∧
      ((W.minimal R).HasGoodReduction R → a = t) := by
    by_cases h : (W.minimal R).HasGoodReduction R
    · exact ⟨t, by simp [WeierstrassCurve.localPolynomial, h, hd.1 h, t], fun _ => rfl⟩
    · rw [hd.2 h]
      unfold WeierstrassCurve.localPolynomial
      simp only [if_neg h]
      split_ifs
      · exact ⟨1, by simp, fun h' => (h h').elim⟩
      · exact ⟨-1, by simp, fun h' => (h h').elim⟩
      · exact ⟨0, by simp, fun h' => (h h').elim⟩
  obtain ⟨a, ha, ht⟩ := hs
  have hc : (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hi : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 hc
  rw [ha] at hi
  obtain ⟨h1, hr⟩ := inverseRec a d (W.localPowerSeries R)
    (by simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hi)
    (localPowerSeries_constantCoeff W)
  exact ⟨fun hg => h1.trans (ht hg), fun k => by rw [h1]; exact hr k⟩

lemma peel (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, n = p ^ k * m ∧ p.Coprime m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨k, m, hk, hm⟩ := ih (n / p) (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn h) hp.pos)
      exact ⟨k+1, m, by rw [pow_succ', mul_assoc, ← hk, Nat.mul_div_cancel' h], hm⟩
    · exact ⟨0, n, by simp, hp.coprime_iff_not_dvd.mpr h⟩

/-- The T and U equations on all positive Fourier indices. -/
lemma hecke (a : ℕ → ℂ) (N : ℕ)
    (hm : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n)
    (hr : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      a (p ^ (k+2)) = a p * a (p ^ (k+1)) -
        (if p ∣ N then 0 else (p : ℂ)) * a (p ^ k))
    (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) =
      a p * a n := by
  by_cases h : p ∣ n
  · obtain ⟨k, m, hk, hc⟩ := peel p hp (n / p) (Nat.div_pos (Nat.le_of_dvd hn h) hp.pos)
    have he : n = p ^ (k+1) * m := by rw [pow_succ', mul_assoc, ← hk, Nat.mul_div_cancel' h]
    have he' : p * n = p ^ (k+2) * m := by rw [he, pow_succ' p (k+1), mul_assoc]
    rw [if_pos h, hk, he', he, hm _ _ (hc.pow_left _), hm _ _ (hc.pow_left _),
      hm _ _ (hc.pow_left _), hr p hp k]
    split_ifs <;> ring
  · rw [hm _ _ (hp.coprime_iff_not_dvd.mpr h), if_neg h, ite_self, add_zero]

/-- The Hecke equations determine every positive index from prime data. -/
lemma determine (a b : ℕ → ℂ) (N : ℕ) (h1 : a 1 = b 1)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) = a p * a n)
    (hb : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      b (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n)
    (hpq : ∀ p : ℕ, p.Prime → a p = b p) (n : ℕ) (hn : 0 < n) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · exact h ▸ h1
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    let m := n / p
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hlt : m < n := Nat.div_lt_self hn hp.one_lt
    have he := ha p hp m hm
    rw [hpq p hp, ih m hlt hm] at he
    have hc : (if p ∣ m then (p : ℂ) * a (m/p) else 0) =
        (if p ∣ m then (p : ℂ) * b (m/p) else 0) := by
      by_cases hpm : p ∣ m
      · rw [ih (m / p) (lt_trans (Nat.div_lt_self hm hp.one_lt) hlt)
          (Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos)]
      · rw [if_neg hpm, if_neg hpm]
    rw [hc] at he
    have hx : a (p*m) = b (p*m) := add_right_cancel (he.trans (hb p hp m hm).symm)
    rwa [show p*m = n from Nat.mul_div_cancel' hd] at hx

/-- Every rational elliptic curve satisfies the Hecke relation for any level
whose prime support is precisely its bad set. -/
lemma localHecke (E : WeierstrassCurve ℚ) (N : ℕ)
    (support : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let R := v.adicCompletionIntegers ℚ
      ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasGoodReduction R ↔
        ¬ (primesEquiv v).val ∣ N) :
    let b := fun n : ℕ => (E.LFunction n : ℂ)
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      b (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n := by
  intro b
  apply hecke b N
  · intro m n h
    dsimp [b]
    rw [(isMultiplicative_LFunction E).map_mul_of_coprime h, Int.cast_mul]
  intro p hp k
  let v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p, hp⟩
  have hv : (primesEquiv v).val = p :=
    congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
  let R := v.adicCompletionIntegers ℚ
  let A := E.baseChange (v.adicCompletion ℚ)
  have hg : (A.minimal R).HasGoodReduction R ↔ ¬ p ∣ N := (support v).trans (by rw [hv])
  have hq : Nat.card (IsLocalRing.ResidueField R) = p := (residueSize v).trans hv
  obtain ⟨_, hr⟩ := localShape (R := R) A (if p ∣ N then 0 else (p : ℤ))
    ⟨fun h => by rw [if_neg (hg.mp h), hq],
     fun h => if_pos (not_not.mp (mt hg.mpr h))⟩
  have hc (j : ℕ) : E.LFunction (p ^ j) = PowerSeries.coeff j (A.localPowerSeries R) := by
    rw [← hv]
    exact localCoeff E v j
  have h1 := hc 1
  rw [pow_one] at h1
  have hi : E.LFunction (p ^ (k+2)) = E.LFunction p * E.LFunction (p ^ (k+1)) -
      (if p ∣ N then 0 else (p : ℤ)) * E.LFunction (p ^ k) := by
    rw [hc, h1, hc, hc]
    exact hr k
  dsimp [b]
  split_ifs at hi ⊢ <;> exact_mod_cast hi

/-- Minimality removes the possible drop of level. -/
lemma primeAgreement (realise : H2) (compareCurves : H3)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (S N : ℕ) (hS : 0 < S) (hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    a 1 = 1 →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) =
        a p * a n) →
    (∀ p : ℕ, p.Prime → ¬ p ∣ S → a p = (E.LFunction p : ℂ)) →
    (∀ D : ℕ, 0 < D → D < N →
      ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      c 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        c (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) =
          c p * c n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ S → c p = a p)) →
    ∀ p : ℕ, p.Prime → a p = (E.LFunction p : ℂ) ∧
      a (p^2) = (E.LFunction (p^2) : ℂ) := by
  intro a h1 hecke good least
  obtain ⟨D,hD,hDN,g,hg1,hg,off,same,A,hA,matchA⟩ :=
    realise S N hS hN f h1 hecke (fun p hp hd => ⟨_, good p hp hd⟩)
  let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
  have cmp := compareCurves E A hE hA (S*N) (Nat.mul_pos hS hN) (by
    intro p hp hn
    have h := good p hp (fun d => hn (dvd_mul_of_dvd_left d N))
    exact_mod_cast (h.symm.trans (off p hp hn).symm).trans (matchA p hp).1)
  have hc (p : ℕ) (hp : p.Prime) :
      c p = (E.LFunction p : ℂ) ∧ c (p^2) = (E.LFunction (p^2) : ℂ) := by
    rw [(cmp p hp).1, (cmp p hp).2]
    exact matchA p hp
  have hEq : D = N := hDN.eq_or_lt.resolve_right (fun h =>
    least D hD h g hg1 hg (fun p hp hn => (hc p hp).1.trans (good p hp hn).symm))
  have hc' : c = a := same hEq
  rwa [← hc']

lemma omittedCompat (realise : H2) (compareCurves : H3) :
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ S N : ℕ, 0 < S → 0 < N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    a 1 = 1 →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) =
        a p * a n) →
    (∀ p : ℕ, p.Prime → ¬ p ∣ S → a p = (E.LFunction p : ℂ)) →
    (∀ D : ℕ, 0 < D → D < N →
      ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      c 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        c (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) =
          c p * c n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ S → c p = a p)) →
    ∀ p : ℕ, p.Prime → p ∣ S → a p = (E.LFunction p : ℂ) := by
  intro E hE S N hS hN f a h1 hecke good least p hp _
  exact (primeAgreement realise compareCurves E hE S N hS hN f h1 hecke good least p hp).1

open IsDedekindDomain NumberField Rat.HeightOneSpectrum
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

lemma supportCompat (realise : H2) (compareCurves : H3) :
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ S N : ℕ, 0 < S → 0 < N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    a 1 = 1 →
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) =
        a p * a n) →
    (∀ p : ℕ, p.Prime → ¬ p ∣ S → a p = (E.LFunction p : ℂ)) →
    (∀ D : ℕ, 0 < D → D < N →
      ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      c 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        c (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) =
          c p * c n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ S → c p = a p)) →
    ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let R := v.adicCompletionIntegers ℚ
      ((E.baseChange (v.adicCompletion ℚ)).minimal R).HasGoodReduction R ↔
        ¬ (primesEquiv v).val ∣ N := by
  classical
  intro E hE S N hS hN f a h1 hecke good least v
  let p := (primesEquiv v).val
  have hp : p.Prime := (primesEquiv v).property
  let V := E.baseChange (v.adicCompletion ℚ)
  let R := v.adicCompletionIntegers ℚ
  let d : ℤ := if (V.minimal R).HasGoodReduction R then (p : ℤ) else 0
  obtain ⟨_, hr⟩ := localShape (R := R) V d
    ⟨fun h => by rw [show d = (p : ℤ) from if_pos h, residueSize],
     fun h => if_neg h⟩
  have hc (k : ℕ) : E.LFunction (p^k) = PowerSeries.coeff k (V.localPowerSeries R) :=
    localCoeff E v k
  have he : E.LFunction (p^2) = E.LFunction p * E.LFunction p - d := by
    have ho := hc 1
    rw [pow_one] at ho
    have hz := hc 0
    rw [pow_zero, (isMultiplicative_LFunction E).map_one] at hz
    rw [hc 2, hr 0, ← hz, mul_one, ho]
  have eq : (E.LFunction (p^2) : ℂ) = E.LFunction p * (E.LFunction p : ℂ) - d :=
    by exact_mod_cast he
  have hh : a (p*p) + (if p ∣ N then 0 else if p ∣ p then (p : ℂ) * a (p/p) else 0) =
      a p * a p := hecke p hp p hp.pos
  obtain ⟨h,h'⟩ := primeAgreement realise compareCurves E hE S N hS hN f h1 hecke good least p hp
  change a p = (E.LFunction p : ℂ) at h
  change a (p^2) = (E.LFunction (p^2) : ℂ) at h'
  rw [← pow_two, if_pos (dvd_refl p), Nat.div_self hp.pos, h1, mul_one, h', h, eq] at hh
  have hd : (if p ∣ N then 0 else (p : ℂ)) = d := by linear_combination hh
  change (V.minimal R).HasGoodReduction R ↔ ¬ p ∣ N
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hg : (V.minimal R).HasGoodReduction R <;> by_cases hn : p ∣ N <;>
    simp [hg, hn, d, hp0, Ne.symm hp0] at hd ⊢

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2.H3 := by
  intro residual realise compareCurves depletion A B hAB E hns
  have hE : E.IsElliptic := by
    have hd : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [hd]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hAB)
  obtain ⟨S, N, hS, hN, f, hf⟩ := weak residual depletion A B hAB hns
  let P := fun D : ℕ => 0 < D ∧
    ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      c 1 = 1 ∧
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        c (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) =
          c p * c n) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ S → c p = (E.LFunction p : ℂ))
  have hex : ∃ D, P D := ⟨N, hN, f, hf⟩
  let M := Nat.find hex
  obtain ⟨hM, g, hg⟩ := show P M from Nat.find_spec hex
  let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
  have h1 : a 1 = 1 := hg.1
  have hrec := hg.2.1
  have awayEq := hg.2.2
  have minimal : ∀ D : ℕ, 0 < D → D < M →
      ∀ u : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 u).coeff n
      c 1 = 1 →
      (∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        c (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) =
          c p * c n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ S → c p = a p) := by
    intro D hD hlt u c hu1 hur hu
    exact Nat.find_min hex hlt ⟨hD, u, hu1, hur,
      fun p hp h => (hu p hp h).trans (awayEq p hp h)⟩
  have hs := supportCompat realise compareCurves E hE S M hS hM g h1 hrec awayEq minimal
  have hl := omittedCompat realise compareCurves E hE S M hS hM g h1 hrec awayEq minimal
  have hmul := isMultiplicative_LFunction E
  have agree (n : ℕ) (hn : 0 < n) : a n = (E.LFunction n : ℂ) := by
    refine determine a (fun k => (E.LFunction k : ℂ)) M ?_ hrec (localHecke E M hs) ?_ n hn
    · simp [h1, hmul.map_one]
    · intro p hp
      by_cases h : p ∣ S
      · exact hl p hp h
      · exact awayEq p hp h
  refine ⟨M, hM, g, h1, ?_, fun p hp k _ => agree _ (pow_pos hp.pos k)⟩
  intro m n hc
  change a (m*n) = a m * a n
  rcases m.eq_zero_or_pos with rfl | hm
  · have hn : n = 1 := by simpa using hc
    simp [hn, h1]
  rcases n.eq_zero_or_pos with rfl | hn
  · have hm1 : m = 1 := by simpa using hc
    simp [hm1, h1]
  rw [agree _ (Nat.mul_pos hm hn), agree m hm, agree n hn,
    hmul.map_mul_of_coprime hc, Int.cast_mul]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1
