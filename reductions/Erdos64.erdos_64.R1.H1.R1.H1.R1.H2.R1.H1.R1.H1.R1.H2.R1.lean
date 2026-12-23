import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @scott-cmd11

/-!
Reduces the non-nilpotent odd-order branch of Erdős Problem #64 (`Erdos64...R1.H2`) by:
1. Unconditionally proving `21 ≤ Nat.card A` for every finite non-nilpotent odd-order group `A`
   (ruling out `1`, primes `3, 5, 7, 11, 13, 17, 19`, `9 = 3^2` via `IsPGroup.isNilpotent`, and
   `15 = 3 * 5` via Sylow's theorem).
2. Unconditionally proving `commutator A ≠ ⊥` and (under solvability) `commutator A ≠ ⊤`.
3. Separating out the Feit–Thompson theorem (`H1`: every finite odd-order group is solvable).
4. Splitting solvable non-nilpotent odd-order groups of order `≥ 21` into metabelian groups
   (`H2`: `IsMulCommutative (commutator A)`) and derived length `≥ 3` (`H3`: `¬ IsMulCommutative (commutator A)`).
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph
open scoped commutatorElement

private lemma isNilpotent_of_card_prime_pow {A : Type*} [Group A] [Fintype A]
    {p k : ℕ} (hp : p.Prime) (hcard : Nat.card A = p ^ k) : Group.IsNilpotent A := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact (IsPGroup.of_card hcard).isNilpotent

private lemma isNilpotent_of_card_15 {A : Type*} [Group A] [Fintype A]
    (hcard : Nat.card A = 15) : Group.IsNilpotent A := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP3_card : ∀ P : Sylow 3 A, Nat.card P = 3 := by
    intro P
    rw [P.card_eq_multiplicity, hcard]
    have : Nat.factorization 15 3 = 1 := by
      have h15 : (15 : ℕ) = 3 * 5 := by norm_num
      rw [h15, Nat.factorization_mul (by decide) (by decide)]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 3),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5)]
    rw [this, pow_one]
  have hP5_card : ∀ P : Sylow 5 A, Nat.card P = 5 := by
    intro P
    rw [P.card_eq_multiplicity, hcard]
    have : Nat.factorization 15 5 = 1 := by
      have h15 : (15 : ℕ) = 3 * 5 := by norm_num
      rw [h15, Nat.factorization_mul (by decide) (by decide)]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 5),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3)]
    rw [this, pow_one]
  have hP3_idx : ∀ P : Sylow 3 A, P.toSubgroup.index = 5 := by
    intro P
    have hmul := Subgroup.card_mul_index P.toSubgroup
    rw [hP3_card P, hcard] at hmul
    omega
  have hP5_idx : ∀ P : Sylow 5 A, P.toSubgroup.index = 3 := by
    intro P
    have hmul := Subgroup.card_mul_index P.toSubgroup
    rw [hP5_card P, hcard] at hmul
    omega
  have hsub3 : Subsingleton (Sylow 3 A) := by
    have hdvd : Nat.card (Sylow 3 A) ∣ 5 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 A))
      simpa [hP3_idx P] using Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow 3 A) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 A
    have hle : Nat.card (Sylow 3 A) ≤ 5 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 3 A) := Nat.card_pos
    have h1 : Nat.card (Sylow 3 A) = 1 := by
      interval_cases h : Nat.card (Sylow 3 A) <;> simp_all [Nat.ModEq]
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx =>
      ⟨fun a b => (hx a).trans (hx b).symm⟩
  have hsub5 : Subsingleton (Sylow 5 A) := by
    have hdvd : Nat.card (Sylow 5 A) ∣ 3 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 A))
      simpa [hP5_idx P] using Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow 5 A) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 A
    have hle : Nat.card (Sylow 5 A) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 5 A) := Nat.card_pos
    have h1 : Nat.card (Sylow 5 A) = 1 := by
      interval_cases h : Nat.card (Sylow 5 A) <;> simp_all [Nat.ModEq]
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx =>
      ⟨fun a b => (hx a).trans (hx b).symm⟩
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 A))
  obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 A))
  have : P3.toSubgroup.Normal := Sylow.normal_of_subsingleton P3
  have : P5.toSubgroup.Normal := Sylow.normal_of_subsingleton P5
  have hdisj : Disjoint P3.toSubgroup P5.toSubgroup := by
    rw [Subgroup.disjoint_def]
    intro x hx3 hx5
    have hord3 : orderOf (⟨x, hx3⟩ : P3.toSubgroup) ∣ 3 := by
      have h := orderOf_dvd_natCard (⟨x, hx3⟩ : P3.toSubgroup)
      rwa [hP3_card P3] at h
    have hord5 : orderOf (⟨x, hx5⟩ : P5.toSubgroup) ∣ 5 := by
      have h := orderOf_dvd_natCard (⟨x, hx5⟩ : P5.toSubgroup)
      rwa [hP5_card P5] at h
    have ho3 : orderOf x ∣ 3 := by simpa [Subgroup.orderOf_coe] using hord3
    have ho5 : orderOf x ∣ 5 := by simpa [Subgroup.orderOf_coe] using hord5
    have ho1 : orderOf x ∣ 1 := Nat.dvd_gcd ho3 ho5
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho1)
  have hcomm35 : ∀ x ∈ P3.toSubgroup, ∀ y ∈ P5.toSubgroup, Commute x y := by
    intro x hx3 y hx5
    have hc3 : x * y * x⁻¹ * y⁻¹ ∈ P3.toSubgroup := by
      have h1 : y * x⁻¹ * y⁻¹ ∈ P3.toSubgroup := Subgroup.Normal.conj_mem ‹_› x⁻¹ (P3.toSubgroup.inv_mem hx3) y
      simpa [mul_assoc] using P3.toSubgroup.mul_mem hx3 h1
    have hc5 : x * y * x⁻¹ * y⁻¹ ∈ P5.toSubgroup := by
      have h1 : x * y * x⁻¹ ∈ P5.toSubgroup := Subgroup.Normal.conj_mem ‹_› y hx5 x
      exact P5.toSubgroup.mul_mem h1 (P5.toSubgroup.inv_mem hx5)
    have hbot : x * y * x⁻¹ * y⁻¹ = 1 := Subgroup.disjoint_def.mp hdisj hc3 hc5
    rw [Commute, SemiconjBy]
    have h2 := congrArg (· * y * x) hbot
    group at h2
    exact h2
  have hcyc3 : IsCyclic P3.toSubgroup := isCyclic_of_prime_card (hP3_card P3)
  have hcyc5 : IsCyclic P5.toSubgroup := isCyclic_of_prime_card (hP5_card P5)
  have hcomm3 : ∀ x ∈ P3.toSubgroup, ∀ y ∈ P3.toSubgroup, Commute x y := by
    intro x hx y hy
    have := congrArg Subtype.val (IsCyclic.commGroup (α := P3.toSubgroup) |>.mul_comm ⟨x, hx⟩ ⟨y, hy⟩)
    simpa [Commute, SemiconjBy] using this
  have hcomm5 : ∀ x ∈ P5.toSubgroup, ∀ y ∈ P5.toSubgroup, Commute x y := by
    intro x hx y hy
    have := congrArg Subtype.val (IsCyclic.commGroup (α := P5.toSubgroup) |>.mul_comm ⟨x, hx⟩ ⟨y, hy⟩)
    simpa [Commute, SemiconjBy] using this
  have hsup : P3.toSubgroup ⊔ P5.toSubgroup = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    let f : P3.toSubgroup × P5.toSubgroup → (P3.toSubgroup ⊔ P5.toSubgroup : Subgroup A) :=
      fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
    have hf : Function.Injective f := by
      rintro ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ heq
      have hval : x1 * y1 = x2 * y2 := congrArg Subtype.val heq
      have h1 : x2⁻¹ * x1 = y2 * y1⁻¹ := by
        have := congrArg (fun z => x2⁻¹ * z * y1⁻¹) hval
        group at this; simpa using this
      have hmem3 : x2⁻¹ * x1 ∈ P3.toSubgroup := P3.toSubgroup.mul_mem (P3.toSubgroup.inv_mem hx2) hx1
      have hmem5 : x2⁻¹ * x1 ∈ P5.toSubgroup := h1 ▸ P5.toSubgroup.mul_mem hy2 (P5.toSubgroup.inv_mem hy1)
      have hbot1 : x2⁻¹ * x1 = 1 := Subgroup.disjoint_def.mp hdisj hmem3 hmem5
      have hx : x1 = x2 := by
        have := congrArg (x2 * ·) hbot1; group at this; exact this
      have hy : y1 = y2 := by
        rw [hx] at hval; exact mul_left_cancel hval
      ext <;> assumption
    have hle1 : 15 ≤ Nat.card (P3.toSubgroup ⊔ P5.toSubgroup : Subgroup A) := by
      have hprod : Nat.card (P3.toSubgroup × P5.toSubgroup) = 15 := by
        rw [Nat.card_prod, hP3_card P3, hP5_card P5]
      rw [← hprod]
      exact Nat.card_le_card_of_injective f hf
    have hle2 : Nat.card (P3.toSubgroup ⊔ P5.toSubgroup : Subgroup A) ≤ 15 := by
      rw [← hcard]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    omega
  letI : CommGroup A := {
    (inferInstance : Group A) with
    mul_comm := by
      intro x y
      have hx : x ∈ P3.toSubgroup ⊔ P5.toSubgroup := by rw [hsup]; trivial
      have hy : y ∈ P3.toSubgroup ⊔ P5.toSubgroup := by rw [hsup]; trivial
      obtain ⟨x3, hx3, x5, hx5, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
      obtain ⟨y3, hy3, y5, hy5, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
      calc x3 * x5 * (y3 * y5) = x3 * (x5 * y3) * y5 := by group
        _ = x3 * (y3 * x5) * y5 := by rw [(hcomm35 y3 hy3 x5 hx5).symm.eq]
        _ = (x3 * y3) * (x5 * y5) := by group
        _ = (y3 * x3) * (y5 * x5) := by rw [(hcomm3 x3 hx3 y3 hy3).eq, (hcomm5 x5 hx5 y5 hy5).eq]
        _ = y3 * (x3 * y5) * x5 := by group
        _ = y3 * (y5 * x3) * x5 := by rw [(hcomm35 x3 hx3 y5 hy5).eq]
        _ = y3 * y5 * (x3 * x5) := by group
  }
  infer_instance

private lemma card_ge_21_of_odd_not_nilpotent {A : Type*} [Group A] [Fintype A]
    (hodd : Odd (Nat.card A)) (hnil : ¬ Group.IsNilpotent A) : 21 ≤ Nat.card A := by
  by_contra hlt
  have hlt21 : Nat.card A < 21 := by omega
  obtain ⟨m, hm⟩ := hodd
  have hm10 : m < 10 := by omega
  interval_cases m
  · exact hnil (isNilpotent_of_card_prime_pow (p := 3) (k := 0) (by decide) (by omega))
  · exact hnil (isNilpotent_of_card_prime_pow (p := 3) (k := 1) (by decide) (by omega))
  · exact hnil (isNilpotent_of_card_prime_pow (p := 5) (k := 1) (by decide) (by omega))
  · exact hnil (isNilpotent_of_card_prime_pow (p := 7) (k := 1) (by decide) (by omega))
  · exact hnil (isNilpotent_of_card_prime_pow (p := 3) (k := 2) (by decide) (by omega))
  · exact hnil (isNilpotent_of_card_prime_pow (p := 11) (k := 1) (by decide) (by omega))
  · exact hnil (isNilpotent_of_card_prime_pow (p := 13) (k := 1) (by decide) (by omega))
  · exact hnil (isNilpotent_of_card_15 (by omega))
  · exact hnil (isNilpotent_of_card_prime_pow (p := 17) (k := 1) (by decide) (by omega))
  · exact hnil (isNilpotent_of_card_prime_pow (p := 19) (k := 1) (by decide) (by omega))

private lemma commutator_ne_bot_of_not_nilpotent {A : Type*} [Group A]
    (hnil : ¬ Group.IsNilpotent A) : commutator A ≠ ⊥ := by
  intro hbot
  apply hnil
  letI : CommGroup A := {
    (inferInstance : Group A) with
    mul_comm := fun x y => by
      have hc : ⁅x, y⁆ ∈ commutator A := Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [hbot, Subgroup.mem_bot] at hc
      have h2 := congrArg (· * y * x) hc
      simp only [commutatorElement_def, one_mul] at h2
      group at h2
      exact h2
  }
  infer_instance

private lemma commutator_ne_top_of_solvable {A : Type*} [Group A] [Fintype A]
    (hsolv : Group.IsSolvable A) (hcard : 2 ≤ Nat.card A) : commutator A ≠ ⊤ := by
  intro htop
  have hder : ∀ n : ℕ, derivedSeries A n = ⊤ := by
    intro n
    induction n with
    | zero => exact derivedSeries_zero A
    | succ n ih =>
      rw [derivedSeries_succ, ih]
      exact htop
  obtain ⟨⟨n, hn⟩⟩ := hsolv
  rw [hder n] at hn
  have h1 : Nat.card A = 1 := by
    have hsub : Subsingleton A := ⟨fun x y => by
      have hx : x ∈ (⊥ : Subgroup A) := hn ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup A) := hn ▸ Subgroup.mem_top y
      rw [Subgroup.mem_bot] at hx hy
      rw [hx, hy]⟩
    exact Nat.card_unique
  omega

/-- Feit–Thompson theorem: every finite group of odd order is solvable. -/
def H1 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A], Odd (Nat.card A) → Group.IsSolvable A

/-- Metabelian non-nilpotent odd-order groups of order `≥ 21` surviving index-3 descent. -/
def H2 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b : A),
    Subgroup.closure ({a, b} : Set A) = ⊤ →
    a ≠ 1 → b ≠ 1 → a ≠ b → ¬ (Commute a ⁅a, b⁆ ∧ Commute b ⁅a, b⁆) →
    ¬ IsPGroup 2 ((⊤ : Subgroup A).lowerCentralSeries 3) → Odd (Nat.card A) →
    21 ≤ Nat.card A → ¬ Group.IsNilpotent A → Group.IsSolvable A →
    commutator A ≠ ⊥ → commutator A ≠ ⊤ → IsMulCommutative (commutator A) →
    (∀ (N : Subgroup A), N.Normal → N.index = 3 → a * b ∉ N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))

/-- Solvable non-nilpotent odd-order groups of order `≥ 21` with non-abelian derived subgroup. -/
def H3 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b : A),
    Subgroup.closure ({a, b} : Set A) = ⊤ →
    a ≠ 1 → b ≠ 1 → a ≠ b → ¬ (Commute a ⁅a, b⁆ ∧ Commute b ⁅a, b⁆) →
    ¬ IsPGroup 2 ((⊤ : Subgroup A).lowerCentralSeries 3) → Odd (Nat.card A) →
    21 ≤ Nat.card A → ¬ Group.IsNilpotent A → Group.IsSolvable A →
    commutator A ≠ ⊥ → commutator A ≠ ⊤ → ¬ IsMulCommutative (commutator A) →
    (∀ (N : Subgroup A), N.Normal → N.index = 3 → a * b ∉ N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 A _ _ a b hgen ha hb hab hcomm hlcs hodd hnil hidx
  have h21 : 21 ≤ Nat.card A := card_ge_21_of_odd_not_nilpotent hodd hnil
  have hsolv : Group.IsSolvable A := h1 A hodd
  have hbot : commutator A ≠ ⊥ := commutator_ne_bot_of_not_nilpotent hnil
  have htop : commutator A ≠ ⊤ := commutator_ne_top_of_solvable hsolv (by omega)
  by_cases hmeta : IsMulCommutative (commutator A)
  · exact h2 A a b hgen ha hb hab hcomm hlcs hodd h21 hnil hsolv hbot htop hmeta hidx
  · exact h3 A a b hgen ha hb hab hcomm hlcs hodd h21 hnil hsolv hbot htop hmeta hidx

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
