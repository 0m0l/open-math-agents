import OMAStatements.S_mo_362533

namespace OMA.S_mo_362533

open MulAction
open scoped BigOperators

section FiniteGroup

variable {G : Type*} [Group G]

private abbrev doubleCosetAction (H K : Subgroup G) : MulAction (H × K) G where
  smul p x := (p.1 : G) * x * (p.2 : G)⁻¹
  one_smul x := by
    change (1 : G) * x * (1 : G)⁻¹ = x
    simp
  mul_smul p q x := by
    change ((p.1 : G) * (q.1 : G)) * x * ((p.2 : G) * (q.2 : G))⁻¹ =
      (p.1 : G) * ((q.1 : G) * x * (q.2 : G)⁻¹) * (p.2 : G)⁻¹
    simp [mul_assoc]

private def orbitQuotientEquiv (H K : Subgroup G) :
    letI := doubleCosetAction H K
    orbitRel.Quotient (H × K) G ≃ DoubleCoset.Quotient (H : Set G) (K : Set G) := by
  letI := doubleCosetAction H K
  apply Quotient.congrRight
  intro x y
  have hswap : DoubleCoset.setoid (H : Set G) (K : Set G) x y ↔
      DoubleCoset.setoid (H : Set G) (K : Set G) y x :=
    ⟨(DoubleCoset.setoid (H : Set G) (K : Set G)).iseqv.symm,
      (DoubleCoset.setoid (H : Set G) (K : Set G)).iseqv.symm⟩
  rw [orbitRel_apply, mem_orbit_iff, hswap, DoubleCoset.rel_iff]
  constructor
  · rintro ⟨⟨h, k⟩, hxy⟩
    exact ⟨h, h.2, (k : G)⁻¹, K.inv_mem k.2, hxy.symm⟩
  · rintro ⟨h, hh, k, hk, he⟩
    refine ⟨(⟨h, hh⟩, ⟨k⁻¹, K.inv_mem hk⟩), ?_⟩
    change h * y * (k⁻¹)⁻¹ = x
    simpa only [inv_inv] using he.symm

private theorem fixedBy_iff_conj {h k x : G} :
    h * x * k⁻¹ = x ↔ ConjAct.toConjAct x • k = h := by
  rw [ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

variable {ι : Type*} (f : G → ι)

private abbrev classFiber (i : ι) : Set G := {x | f x = i}

private abbrev classIntersection (H : Subgroup G) (i : ι) : Set G :=
  (H : Set G) ∩ classFiber f i

/-- Group the fixed-point triples by the common conjugacy class of the two subgroup elements. -/
private def fixedByClassEquiv (H K : Subgroup G)
    (hf : ∀ x y, y ∈ orbit (ConjAct G) x ↔ f y = f x) :
    letI := doubleCosetAction H K
    (Σ p : H × K, fixedBy G p) ≃
      Σ i : ι, Σ p : classIntersection f H i × classIntersection f K i,
        {s : ConjAct G // s • (p.2 : G) = (p.1 : G)} := by
  letI := doubleCosetAction H K
  refine
    { toFun := ?_
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨h, k⟩, x, hx⟩
    have he : ConjAct.toConjAct x • (k : G) = (h : G) := fixedBy_iff_conj.mp hx
    have hc := (hf (k : G) (h : G)).mp (mem_orbit_iff.mpr ⟨_, he⟩)
    exact ⟨f k, (⟨h, h.2, hc⟩, ⟨k, k.2, rfl⟩), ⟨_, he⟩⟩
  · rintro ⟨i, ⟨h, k⟩, s, hs⟩
    have he : ConjAct.toConjAct (ConjAct.ofConjAct s) • (k : G) = (h : G) := by
      simpa only [ConjAct.toConjAct_ofConjAct] using hs
    exact ⟨(⟨h, h.2.1⟩, ⟨k, k.2.1⟩), ⟨ConjAct.ofConjAct s, fixedBy_iff_conj.mpr he⟩⟩
  · rintro ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, x, hx⟩
    rfl
  · rintro ⟨i, ⟨⟨h, hh, hhi⟩, ⟨k, hk, hki⟩⟩, s, hs⟩
    change f k = i at hki
    cases hki
    rfl

/-- A nonempty transporter is a translate of the source stabilizer. -/
private theorem card_transporter {x y r : G}
    (hy : y ∈ orbit (ConjAct G) x) (hr : r ∈ orbit (ConjAct G) x) :
    Nat.card {s : ConjAct G // s • x = y} = Nat.card (stabilizer (ConjAct G) r) := by
  obtain ⟨s, hs⟩ := mem_orbit_iff.mp hy
  have e : stabilizer (ConjAct G) x ≃ {t : ConjAct G // t • x = y} :=
    (Equiv.mulLeft s).subtypeEquiv (fun t => by
      change t • x = x ↔ (s * t) • x = y
      rw [mul_smul, ← hs]
      exact (smul_left_cancel_iff s).symm)
  rw [← Nat.card_congr e]
  exact Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel (orbitRel_apply.mpr hr)).symm.toEquiv

private theorem card_class_mul_stabilizer (r : G) :
    Nat.card ↥(orbit (ConjAct G) r) * Nat.card (stabilizer (ConjAct G) r) = Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup (ConjAct G) r)

private theorem doubleCoset_formula [Finite G] [Fintype ι] (H K : Subgroup G)
    (hf : ∀ x y, y ∈ orbit (ConjAct G) x ↔ f y = f x)
    (hsurj : Function.Surjective f) :
    (Nat.card (DoubleCoset.Quotient (H : Set G) (K : Set G)) : ℚ) =
      (Nat.card G : ℚ) / ((Nat.card H : ℚ) * (Nat.card K : ℚ)) *
      ∑ i : ι, (1 / (Nat.card ↥(classFiber f i) : ℚ)) *
        (Nat.card ↥(classIntersection f H i) : ℚ) * (Nat.card ↥(classIntersection f K i) : ℚ) := by
  classical
  let action := doubleCosetAction H K
  let conjFinite : Finite (ConjAct G) := Finite.of_equiv G ConjAct.toConjAct.toEquiv
  choose r hr using hsurj
  let stab := fun i => Nat.card (stabilizer (ConjAct G) (r i))
  have hclass (i : ι) : orbit (ConjAct G) (r i) = classFiber f i := by
    ext y
    change y ∈ orbit (ConjAct G) (r i) ↔ f y = i
    rw [hf, hr]
  have hclass_pos (i : ι) : 0 < Nat.card ↥(classFiber f i) := by
    let witness : Nonempty ↥(classFiber f i) := ⟨⟨r i, hr i⟩⟩
    exact Nat.card_pos
  have hstab (i : ι) :
      (stab i : ℚ) = (Nat.card G : ℚ) / (Nat.card ↥(classFiber f i) : ℚ) := by
    have he := card_class_mul_stabilizer (r i)
    rw [hclass i] at he
    apply (eq_div_iff (by exact_mod_cast (hclass_pos i).ne')).mpr
    rw [mul_comm]
    exact_mod_cast he
  have hfixed (i : ι)
      (p : classIntersection f H i × classIntersection f K i) :
      Nat.card {s : ConjAct G // s • (p.2 : G) = (p.1 : G)} = stab i :=
    card_transporter
      ((hf _ _).mpr (p.1.2.2.trans p.2.2.2.symm))
      ((hf _ _).mpr ((hr i).trans p.2.2.2.symm))
  have hcount :
      Nat.card (DoubleCoset.Quotient (H : Set G) (K : Set G)) * (Nat.card H * Nat.card K) =
        ∑ i : ι, (Nat.card ↥(classIntersection f H i) *
          Nat.card ↥(classIntersection f K i)) * stab i := by
    calc
      _ = Nat.card (orbitRel.Quotient (H × K) G × (H × K)) := by
        rw [Nat.card_prod, Nat.card_prod, Nat.card_congr (orbitQuotientEquiv H K)]
      _ = Nat.card (Σ p : H × K, fixedBy G p) :=
        (Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup (H × K) G)).symm
      _ = _ := by
        rw [Nat.card_congr (fixedByClassEquiv f H K hf), Nat.card_sigma]
        apply Finset.sum_congr rfl
        intro i _
        let finitePairs := Fintype.ofFinite (classIntersection f H i × classIntersection f K i)
        rw [Nat.card_sigma]
        simp only [hfixed, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.cast_id]
  have hden : ((Nat.card H : ℚ) * (Nat.card K : ℚ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Nat.card_pos (α := H)).ne')
      (by exact_mod_cast (Nat.card_pos (α := K)).ne')
  calc
    _ = (∑ i : ι, (Nat.card ↥(classIntersection f H i) : ℚ) *
          (Nat.card ↥(classIntersection f K i) : ℚ) * (stab i : ℚ)) /
          ((Nat.card H : ℚ) * (Nat.card K : ℚ)) := by
      apply (eq_div_iff hden).mpr
      exact_mod_cast hcount
    _ = _ := by
      simp only [hstab, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end FiniteGroup

private theorem cyclePartition_parts {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (cyclePartition g).parts = g.partition.parts := by
  have preserveParts {a b : ℕ} (e : a = b) (p : a.Partition) :
      (e ▸ p : b.Partition).parts = p.parts := by
    subst b
    rfl
  exact preserveParts (Fintype.card_fin n) g.partition

private theorem cyclePartition_surjective (n : ℕ) :
    Function.Surjective (cyclePartition (n := n)) := by
  intro μ
  let m := μ.parts.filter (2 ≤ ·)
  let ones := μ.parts.filter (fun a => ¬ 2 ≤ a)
  have hsplit : m + ones = μ.parts := Multiset.filter_add_not _ _
  have hm : m.sum ≤ n := by
    have he := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, μ.parts_sum] at he
    omega
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n) (m := m)).mpr
    ⟨by simpa using hm, fun _ ha => (Multiset.mem_filter.mp ha).2⟩
  have hones : ones = Multiset.replicate ones.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro a ha
    obtain ⟨haμ, ha₂⟩ := Multiset.mem_filter.mp ha
    have := μ.parts_pos haμ
    omega
  have hsize : m.sum + ones.card = n := by
    have hsum : ones.sum = ones.card := by
      have he := congrArg Multiset.sum hones
      simpa only [Multiset.sum_replicate, nsmul_eq_mul, mul_one, Nat.cast_id] using he
    have he := congrArg Multiset.sum hsplit
    simpa only [Multiset.sum_add, hsum, μ.parts_sum] using he
  have hsupport : g.support.card = m.sum := by
    have he : g.cycleType.sum = g.support.card := by rw [Equiv.Perm.sum_cycleType]
    exact he.symm.trans (congrArg Multiset.sum hg)
  have hfixedCount : n - m.sum = ones.card := by omega
  refine ⟨g, Nat.Partition.ext ?_⟩
  calc
    (cyclePartition g).parts = m + Multiset.replicate ones.card 1 := by
      rw [cyclePartition_parts, Equiv.Perm.parts_partition, hg, hsupport,
        Fintype.card_fin, hfixedCount]
    _ = m + ones := congrArg (m + ·) hones.symm
    _ = μ.parts := hsplit

end OMA.S_mo_362533

open OMA.S_mo_362533 in
theorem OMA.solution : type_of% @OMA.S_mo_362533.main := by
  intro n lam nu
  apply doubleCoset_formula cyclePartition _ _ _ (cyclePartition_surjective n)
  intro x y
  rw [ConjAct.mem_orbit_conjAct, Equiv.Perm.partition_eq_of_isConj, Nat.Partition.ext_iff,
    Nat.Partition.ext_iff, cyclePartition_parts, cyclePartition_parts]
