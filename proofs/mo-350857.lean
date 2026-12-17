import OMAStatements.S_mo_350857
import Mathlib.RingTheory.Ideal.Maximal

open scoped BigOperators

namespace OMA.S_mo_350857

variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

variable (S : Submonoid B) (f : M →ₗ[B] N) [IsLocalizedModule S f]

private theorem clearFiniteDenominators (n : ℕ) :
    ∀ x : Fin n → N, ∃ (s : S) (y : Fin n → M), ∀ i, f (y i) = (s : B) • x i := by
  induction n with
  | zero =>
    intro x
    exact ⟨1, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro x
    obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj S f (x 0)
    obtain ⟨t, y, ht⟩ := ih (fun i => x i.succ)
    refine ⟨s * t, Fin.cons ((t : B) • m) (fun i => (s : B) • y i), ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, map_smul, Submonoid.coe_mul]
      rw [← hs, Submonoid.smul_def, smul_smul, mul_comm (t : B)]
    · simp only [Fin.cons_succ, map_smul, ht, Submonoid.coe_mul, smul_smul]

private theorem clearFiniteEqualities (n : ℕ) :
    ∀ x y : Fin n → M, (∀ i, f (x i) = f (y i)) →
      ∃ s : S, ∀ i, (s : B) • x i = (s : B) • y i := by
  induction n with
  | zero =>
    intro x y h
    exact ⟨1, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro x y h
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := S) (h 0)
    obtain ⟨t, ht⟩ := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ)
    refine ⟨s * t, fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · simpa only [Submonoid.smul_def, Submonoid.coe_mul, mul_comm (s : B) (t : B), mul_smul] using
        congrArg ((t : B) • ·) hs
    · simpa only [Submonoid.coe_mul, mul_smul] using congrArg ((s : B) • ·) (ht j)

/-- An equational test for flatness on an arbitrary localization, without prime ideals. -/
theorem localizedFlatnessTest_iff (f : M →ₗ[B] N) [IsLocalizedModule S f] : LocalizedFlatnessTest (A := A) M S ↔ Module.Flat A N := by
  let g : M →ₗ[A] N := f.restrictScalars A
  have map_base_smul (a : A) (x : M) : f (a • x) = a • f x := g.map_smul a x
  constructor
  · intro H
    apply Module.Flat.of_forall_isTrivialRelation
    intro n a x hx
    obtain ⟨s, m, hm⟩ := clearFiniteDenominators S f n x
    have hg : f (∑ i, a i • m i) = f 0 := by
      simp only [map_sum, map_base_smul, map_zero, hm, smul_comm (a _) (s : B)]
      rw [← Finset.smul_sum, hx, smul_zero]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) hg
    have hrel : (∑ i, a i • ((t : B) • m i)) = 0 := by
      simpa only [Submonoid.smul_def, smul_comm (a _) (t : B), Finset.smul_sum,
        smul_zero] using ht
    obtain ⟨u, k, c, y, hy, hc⟩ := H n a (fun i => (t : B) • m i) hrel
    let d : S := u * t * s
    refine ⟨k, c, fun j => IsLocalizedModule.mk' f (y j) d, ?_, hc⟩
    intro i
    have hleft : f ((u : B) • (t : B) • m i) = (d : B) • x i := by
      simp only [map_smul, hm, d, Submonoid.coe_mul, mul_smul]
    have hright : f (∑ j, c i j • y j) = ∑ j, c i j • f (y j) := by
      simp only [map_sum, map_base_smul]
    have hnum := congrArg f (hy i)
    rw [hleft, hright] at hnum
    apply IsLocalizedModule.smul_injective f d
    change (d : B) • x i = (d : B) • ∑ j, c i j • IsLocalizedModule.mk' f (y j) d
    rw [hnum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm (d : B) (c i j)]
    exact congrArg (c i j • ·) (IsLocalizedModule.mk'_cancel' f (y j) d).symm
  · intro H n a m hm
    let _ : Module.Flat A N := H
    have hrel : (∑ i, a i • f (m i)) = 0 := by
      simpa only [map_sum, map_base_smul, map_zero] using congrArg f hm
    obtain ⟨k, c, x, hx, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
    obtain ⟨s, y, hy⟩ := clearFiniteDenominators S f k x
    have localEq i : f ((s : B) • m i) = f (∑ j, c i j • y j) := by
      simp only [map_smul, map_sum, map_base_smul, hy, hx i, Finset.smul_sum,
        smul_comm (s : B) (c i _)]
    obtain ⟨t, ht⟩ := clearFiniteEqualities S f n _ _ localEq
    refine ⟨t * s, k, c, fun j => (t : B) • y j, ?_, hc⟩
    intro i
    simpa only [Submonoid.coe_mul, mul_smul, Finset.smul_sum, smul_comm (t : B) (c i _)]
      using ht i

theorem mem_flatLocusIdeal_iff (b : B) :
    b ∈ flatLocusIdeal (B := B) A M ↔ LocalizedFlatnessTest (A := A) M (Submonoid.powers b) := by
  constructor
  · intro hb n a m hm
    have hb' : ∀ (n : ℕ) (a : Fin n → A)
        (m : {m : Fin n → M // (∑ i, a i • m i) = 0}),
        b ∈ (relationAnnihilator (B := B) a m.1).radical := by
      simpa only [flatLocusIdeal, Ideal.mem_iInf] using hb
    obtain ⟨e, he⟩ := hb' n a ⟨m, hm⟩
    exact ⟨⟨b ^ e, ⟨e, rfl⟩⟩, he⟩
  · intro h
    simp only [flatLocusIdeal, Ideal.mem_iInf]
    intro n a m
    obtain ⟨⟨_, e, rfl⟩, he⟩ := h n a m.1 m.2
    exact ⟨e, he⟩

/-- Classically the point-free statement has precisely the content of the usual
openness assertion tested at all prime ideals. -/
theorem flatOpenness_iff_primeCriterion :
    FlatOpennessWithoutPoints (B := B) A M ↔
      ∀ (p : Ideal B) [p.IsPrime],
        LocalizedFlatnessTest (A := A) M p.primeCompl →
          ∃ b : B, b ∉ p ∧ b ∈ flatLocusIdeal A M := by
  constructor
  · intro h p hp hloc
    obtain ⟨b, hb⟩ := h p.primeCompl hloc
    exact ⟨b, b.2, hb⟩
  · intro h T hloc
    by_contra hnone
    have hd : Disjoint (↑(flatLocusIdeal (B := B) A M) : Set B) (↑T : Set B) :=
      Set.disjoint_left.mpr fun b hb hT => hnone ⟨⟨b, hT⟩, hb⟩
    obtain ⟨p, hp, hle, hdisj⟩ := Ideal.exists_le_prime_disjoint _ T hd
    let _ : p.IsPrime := hp
    have hploc : LocalizedFlatnessTest (A := A) M p.primeCompl := by
      intro n a m hm
      obtain ⟨b, hb⟩ := hloc n a m hm
      exact ⟨⟨b, fun bp => Set.disjoint_left.mp hdisj bp b.2⟩, hb⟩
    obtain ⟨b, hn, hb⟩ := h p hploc
    exact hn (hle hb)

theorem proof :
    (∀ (S : Submonoid B) (f : M →ₗ[B] N) [IsLocalizedModule S f],
      LocalizedFlatnessTest (A := A) M S ↔ Module.Flat A N) ∧
    (∀ b : B, b ∈ flatLocusIdeal A M ↔
      LocalizedFlatnessTest (A := A) M (Submonoid.powers b)) ∧
    (AffineOpennessWithoutPoints (B := B) A M ↔ AffineOpennessAtPrimes (B := B) A M) := by
  refine ⟨localizedFlatnessTest_iff, mem_flatLocusIdeal_iff, ?_⟩
  have comparison := flatOpenness_iff_primeCriterion (A := A) (B := B) (M := M)
  unfold AffineOpennessWithoutPoints AffineOpennessAtPrimes
  simp only [mem_flatLocusIdeal_iff] at comparison
  exact ⟨fun h hfp => comparison.mp (h hfp), fun h hfp => comparison.mpr (h hfp)⟩

end OMA.S_mo_350857

theorem OMA.solution : type_of% @OMA.S_mo_350857.main := by
  intros
  exact OMA.S_mo_350857.proof
