import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R2
import Mathlib

/-!
# Exponent normalization and derived length of deletion quotients

Deleting row i means imposing every relator other than i. After integral
row reduction the image of row i in any abelian quotient agrees with
generator i. Thus if the deletion group is abelian, an ordinary sequence
of moves can install that generator without touching any other final row.

The two remaining tasks concern reaching a solvable deletion and lowering
its derived length. Neither task must preserve a chosen deletion index.
The reduction works with any input lengths, including the local minima
in the parent. The elementary move arguments below use the normal closure
method of the sibling rank induction in R1.
-/

open AndrewsCurtis Function Relation

namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H2_R2

variable {n : ℕ}

private lemma single {r s : RelatorTuple n} (h : Move r s) : Equivalent r s :=
  .rel _ _ h

private lemma join {r s t : RelatorTuple n} (h : Equivalent r s)
    (k : Equivalent s t) : Equivalent r t := .trans _ _ _ h k

private lemma reversePath {r s : RelatorTuple n} (h : Equivalent r s) : Equivalent s r :=
  .symm _ _ h

private lemma contained {r s : RelatorTuple n} (h : Equivalent r s)
    (N : Subgroup (FreeGroup (Fin n))) [hn : N.Normal] :
    (∀ i, r i ∈ N) ↔ ∀ i, s i ∈ N := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel r s m =>
    have upd (i : Fin n) (v : FreeGroup (Fin n)) :
        (∀ j, update r i v j ∈ N) ↔ v ∈ N ∧ ∀ j, j ≠ i → r j ∈ N := by
      constructor
      · exact fun a => ⟨by simpa using a i, fun j hj => by simpa [hj] using a j⟩
      · rintro ⟨a,b⟩ j
        by_cases e : j = i
        · simp [e,a]
        · simpa [e] using b j e
    cases m with
    | swap i j => exact (Equiv.swap i j).surjective.forall
    | invert i => rw [upd, Subgroup.inv_mem_iff]; grind
    | multiply i j hij =>
      rw [upd]
      refine ⟨fun a => ⟨N.mul_mem (a i) (a j), fun k _ => a k⟩, ?_⟩
      rintro ⟨a,b⟩ k
      by_cases e : k = i
      · subst k
        simpa using N.mul_mem a (N.inv_mem (b j hij.symm))
      · exact b k e
    | conjugate i w =>
      rw [upd]
      have e : w * r i * w⁻¹ ∈ N ↔ r i ∈ N :=
        ⟨fun a => by simpa [mul_assoc] using hn.conj_mem _ a w⁻¹,
         fun a => hn.conj_mem _ a w⟩
      rw [e]
      grind

private lemma preserve {r s : RelatorTuple n} (hr : NormallyGenerates r)
    (h : Equivalent r s) : NormallyGenerates s := by
  apply top_unique
  rw [← hr]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  exact (contained h (Subgroup.normalClosure (Set.range s))).mpr (fun j => Subgroup.subset_normalClosure ⟨j,rfl⟩) i

/-- Multiplication by an arbitrary element of the normal closure of the
other rows, realized by conjugating a temporary factor and restoring it. -/
lemma shift (r : RelatorTuple n) (i : Fin n) (a : FreeGroup (Fin n))
    (ha : a ∈ Subgroup.normalClosure (r '' {j | j ≠ i})) :
    Equivalent r (update r i (r i * a)) := by
  suffices h : ∀ x, Equivalent (update r i x) (update r i (x * a)) by
    simpa using h (r i)
  induction ha using Subgroup.closure_induction with
  | one => intro x; rw [mul_one]; exact .refl _
  | mul a b _ _ ia ib => intro x; simpa [mul_assoc] using join (ia x) (ib (x * a))
  | inv a _ ia =>
    intro x
    exact reversePath (by simpa using ia (x * a⁻¹))
  | mem a h =>
    obtain ⟨_, ⟨j,hj,rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp h
    obtain ⟨w,rfl⟩ := isConj_iff.mp hc
    change j ≠ i at hj
    intro x
    let b := w * r j * w⁻¹
    let s := update r i x
    have hs : Equivalent s (update s j b) := by
      simpa [s, hj, b] using single (Move.conjugate s j w)
    have ht := single (Move.conjugate (update r i (x * b)) j w)
    apply join hs
    refine join ?_ (reversePath (by simpa [hj,b] using ht))
    simpa [s, b, hj, hj.symm, update_comm hj.symm] using
      single (Move.multiply (update s j b) i j hj.symm)

@[local simp] lemma gen_sum (i j : Fin n) :

        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (FreeGroup.of i)).toAdd) = if i = j then 1 else 0 := by
  simp

@[local simp] lemma mul_sum (u v : FreeGroup (Fin n)) (j : Fin n) :

        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (u * v)).toAdd) =
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) u).toAdd) +
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) v).toAdd) := by simp

@[local simp] lemma inv_sum (u : FreeGroup (Fin n)) (j : Fin n) :

        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (u⁻¹)).toAdd) = -((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) u).toAdd) := by simp

@[local simp] lemma pow_sum (u : FreeGroup (Fin n)) (k : ℤ) (j : Fin n) :

        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (u ^ k)).toAdd) =
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) u).toAdd) * k := by simp [mul_comm]

/-- Integer row span contains every standard vector. -/
lemma span_rows {r : RelatorTuple n} (hr : NormallyGenerates r) (c : Fin n) :
    ∃ b : Fin n → ℤ, ∀ j, (∑ i, b i *
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r i)).toAdd)) = if c = j then 1 else 0 := by
  have h : FreeGroup.of c ∈ Subgroup.normalClosure (Set.range r) := by
    rw [hr]; exact Subgroup.mem_top _
  suffices ∀ w ∈ Subgroup.normalClosure (Set.range r),
      ∃ b : Fin n → ℤ, ∀ j, (∑ i, b i *
          ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r i)).toAdd)) =
          ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) w).toAdd) by
    simpa only [gen_sum] using this _ h
  intro w hw
  induction hw using Subgroup.closure_induction with
  | one => exact ⟨fun _ => 0, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨fun i => x i + y i, by simp [add_mul, Finset.sum_add_distrib, hx, hy]⟩
  | inv a _ ha =>
    obtain ⟨x,hx⟩ := ha
    exact ⟨fun i => -x i, by simp [neg_mul, Finset.sum_neg_distrib, hx]⟩
  | mem a ha =>
    obtain ⟨_,⟨i,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨u,rfl⟩ := isConj_iff.mp hc
    refine ⟨fun k => if k = i then 1 else 0, fun j => ?_⟩
    simp [ite_mul]

lemma free_span {r : RelatorTuple n} {A : Finset (Fin n)}
    (hr : NormallyGenerates r) (hA :
        (∀ j ∈ A, ∀ l,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r l)).toAdd) = if l = j then 1 else 0)) {c : Fin n} (hc : c ∉ A) :
    ∃ b : Fin n → ℤ, (∀ i ∈ A, b i = 0) ∧ (∑ i, b i *
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (r i)).toAdd)) = 1 := by
  obtain ⟨b,hb⟩ := span_rows hr c
  refine ⟨b, ?_, by simpa using hb c⟩
  intro i hi
  have ne : c ≠ i := by rintro rfl; contradiction
  simpa [hA i hi, ne] using hb i

private lemma add_row (r : RelatorTuple n) (i j : Fin n) (hij : i ≠ j) (k : ℤ) :
    Equivalent r (update r i (r i * r j ^ k)) := by
  apply shift
  exact Subgroup.zpow_mem (Subgroup.normalClosure (r '' {j | j ≠ i})) (Subgroup.subset_normalClosure ⟨j,hij.symm,rfl⟩) k

private lemma keep_columns {r : RelatorTuple n} {A : Finset (Fin n)}
    (h :
        (∀ j ∈ A, ∀ l,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r l)).toAdd) = if l = j then 1 else 0)) (i j : Fin n) (hj : j ∉ A) (k : ℤ) :
    (∀ a ∈ A, ∀ l,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = a then (1 : ℤ) else 0)) ((update r i (r i * r j ^ k)) l)).toAdd) = if l = a then 1 else 0) := by
  intro a ha b
  have ne : j ≠ a := by rintro rfl; contradiction
  by_cases e : b = i <;> simp [e, h a ha, ne]

/-- A least nonzero free entry is a unit. Otherwise one division with
remainder decreases it, or all free entries have a common nonunit divisor. -/
lemma pivot {r : RelatorTuple n} {A : Finset (Fin n)} (hr : NormallyGenerates r)
    (hA :
        (∀ j ∈ A, ∀ l,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r l)).toAdd) = if l = j then 1 else 0)) {c : Fin n} (hc : c ∉ A) :
    ∃ s, Equivalent r s ∧
        (∀ j ∈ A, ∀ l,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (s l)).toAdd) = if l = j then 1 else 0) ∧
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s c)).toAdd) = 1 := by
  classical
  let P := fun m : ℕ => ∃ s, Equivalent r s ∧
      (∀ j ∈ A, ∀ l,
      ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (s l)).toAdd) = if l = j then 1 else 0) ∧
    ∃ i ∉ A,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s i)).toAdd) ≠ 0 ∧ (((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s i)).toAdd)).natAbs = m
  have ex : ∃ m, P m := by
    obtain ⟨b,hb,hs⟩ := free_span hr hA hc
    by_contra bad
    have hz : ∀ i, b i *
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (r i)).toAdd) = 0 := by
      intro i
      by_cases hi : i ∈ A
      · rw [hb i hi, zero_mul]
      · have he :
          ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (r i)).toAdd) = 0 := by
          by_contra e
          exact bad ⟨_, r, .refl _, hA, i, hi, e, rfl⟩
        rw [he, mul_zero]
    simp [hz] at hs
  obtain ⟨s,hrs,hs,i,hi,hne,hmin⟩ := Nat.find_spec ex
  let a := ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s i)).toAdd)
  have divides : ∀ j ∉ A, a ∣
      ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s j)).toAdd) := by
    intro j hj
    by_cases e : j = i
    · subst j; exact dvd_refl _
    let b := ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s j)).toAdd)
    let k := -(b / a)
    let t := update s j (s j * s i ^ k)
    have he :
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (t j)).toAdd) = b % a := by
      simp only [t, update_self, mul_sum, pow_sum]
      change b + a * -(b / a) = b % a
      rw [Int.emod_def]
      ring
    apply Int.dvd_of_emod_eq_zero
    change b % a = 0
    by_contra h
    have low := Nat.find_min' ex (m := (b % a).natAbs)
      ⟨t, join hrs (add_row s j i e k), keep_columns hs j i hi k, j, hj, he ▸ h, by rw [he]⟩
    have hlt := (Int.emod_lt_abs b (show a ≠ 0 from hne)).trans_eq (Int.abs_eq_natAbs a)
    have hpos := Int.emod_nonneg b (show a ≠ 0 from hne)
    change a.natAbs = Nat.find ex at hmin
    omega
  obtain ⟨b,hb,hspan⟩ := free_span (preserve hr hrs) hs hc
  have hone : a ∣ 1 := by
    rw [← hspan]
    apply Finset.dvd_sum
    intro j _
    by_cases hj : j ∈ A
    · rw [hb j hj, zero_mul]; exact dvd_zero _
    · exact dvd_mul_of_dvd_right (divides j hj) _
  let t := fun j => s (Equiv.swap c i j)
  have ht : Equivalent r t := join hrs (single (Move.swap s c i))
  have htA :
      (∀ j ∈ A, ∀ l,
      ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (t l)).toAdd) = if l = j then 1 else 0) := by
    intro j hj l
    have h1 : j ≠ c := fun e => hc (e ▸ hj)
    have h2 : j ≠ i := fun e => hi (e ▸ hj)
    simp only [t, hs j hj, ← Equiv.eq_symm_apply]
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have htc :
      ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (t c)).toAdd) = a := by simp [t,a]
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hone) with ha | ha
  · exact ⟨t,ht,htA,htc.trans ha⟩
  · refine ⟨_, join ht (single (Move.invert t c)), ?_, by simp [htc,ha]⟩
    intro j hj l
    have ne : c ≠ j := by rintro rfl; contradiction
    by_cases e : l = c <;> simp [e, htA j hj, ne]

private lemma clear_column {r : RelatorTuple n} {A : Finset (Fin n)} {c : Fin n}
    (hc : c ∉ A) (hA :
        (∀ j ∈ A, ∀ l,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r l)).toAdd) = if l = j then 1 else 0)) (hp :
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (r c)).toAdd) = 1)
    (B : Finset (Fin n)) :
    ∃ s, Equivalent r s ∧
        (∀ j ∈ A, ∀ l,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (s l)).toAdd) = if l = j then 1 else 0) ∧
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s c)).toAdd) = 1 ∧
      ∀ i ∈ B, i ≠ c →
          ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s i)).toAdd) = 0 := by
  induction B using Finset.induction_on with
  | empty => exact ⟨r, .refl _, hA, hp, by simp⟩
  | @insert i B hi ih =>
    obtain ⟨s,hrs,hs,he,hz⟩ := ih
    by_cases e : i = c
    · subst i
      exact ⟨s, hrs, hs, he, fun j hj hjc => hz j ((Finset.mem_insert.mp hj).resolve_left hjc) hjc⟩
    let k := -((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = c then (1 : ℤ) else 0)) (s i)).toAdd)
    refine ⟨_, join hrs (add_row s i c e k), keep_columns hs i c hc k,
      by simp [Ne.symm e,he], ?_⟩
    intro j hj hjc
    by_cases eq : j = i
    · simp [eq,he,k]
    · simpa [eq] using hz j ((Finset.mem_insert.mp hj).resolve_left eq) hjc

theorem normalize (r : RelatorTuple n) (hr : NormallyGenerates r) (A : Finset (Fin n)) :
    ∃ s, Equivalent r s ∧
        (∀ j ∈ A, ∀ l,
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (s l)).toAdd) = if l = j then 1 else 0) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨r, .refl _, by simp⟩
  | @insert c A hc ih =>
    obtain ⟨s,hrs,hs⟩ := ih
    obtain ⟨t,hst,ht,hp⟩ := pivot (preserve hr hrs) hs hc
    obtain ⟨u,htu,hu,he,hz⟩ := clear_column hc ht hp Finset.univ
    refine ⟨u,join hrs (join hst htu), ?_⟩
    intro j hj i
    rcases Finset.mem_insert.mp hj with rfl | hj
    · by_cases e : i = j
      · simpa [e] using he
      · simpa [e] using hz i (Finset.mem_univ _) e
    · exact hu j hj i

lemma abelian_eval {G : Type} [CommGroup G] (f : FreeGroup (Fin n) →* G) (w : FreeGroup (Fin n)) :
    f w = ∏ j, f (FreeGroup.of j) ^
        ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) w).toAdd) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => simp [apply_ite]
  | inv_of i ih =>
    rw [map_inv]
    simp only [inv_sum, zpow_neg, Finset.prod_inv_distrib, ih]
  | mul u v hu hv =>
    rw [map_mul]
    simp only [mul_sum, zpow_add, Finset.prod_mul_distrib, hu, hv]

/-- An abelian deletion allows one exact substitution. The other relators
need not themselves be generators. -/
theorem install {r : RelatorTuple n} (h :
    (∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ l,
    ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r l)).toAdd) = if l = j then 1 else 0)) (i : Fin n)
    (hc : IsMulCommutative (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i}))) :
    Equivalent r (update r i (FreeGroup.of i)) := by
  let : CommGroup (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i})) :=
    { (inferInstance : Group (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i})))
        with mul_comm := isMulCommutative_iff.mp hc }
  let q : FreeGroup (Fin n) →* (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i}))
      := QuotientGroup.mk' (Subgroup.normalClosure (r '' {j | j ≠ i}))
  have he : q (r i) = q (FreeGroup.of i) := by
    rw [abelian_eval q (r i), abelian_eval q (FreeGroup.of i)]
    simp only [h _ (Finset.mem_univ _), gen_sum]
  have hm : (r i)⁻¹ * FreeGroup.of i ∈ Subgroup.normalClosure (r '' {j | j ≠ i}) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((r i)⁻¹ * FreeGroup.of i) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  simpa using shift r i _ hm

/-- If every available deletion is nonsolvable, reach a solvable one
while retaining the installed rows and the exponent matrix at the endpoint. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (B : Finset (Fin n)), B.Nonempty →
    let ready := fun r : RelatorTuple n =>
      NormallyGenerates r ∧
      (∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ l,
        (FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0))
          (r l)).toAdd = if l = j then 1 else 0) ∧
      ∀ i ∉ B, r i = FreeGroup.of i
    ∀ r : RelatorTuple n, ready r →
      (∀ i ∈ B, ¬ Group.IsSolvable (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i}))) →
      ∃ s, Equivalent r s ∧ ready s ∧
          ∃ j ∈ B,
          Group.IsSolvable (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (s '' {k | k ≠ j}))

/-- Lower the best available derived length by at least one. Only the
endpoint is constrained, and the deletion index may change. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (B : Finset (Fin n)),
    let ready := fun r : RelatorTuple n =>
      NormallyGenerates r ∧
      (∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ l,
        (FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0))
          (r l)).toAdd = if l = j then 1 else 0) ∧
      ∀ i ∉ B, r i = FreeGroup.of i
    ∀ r : RelatorTuple n, ready r →
    ∀ d : ℕ, (∃ i ∈ B, derivedSeries (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i})) (d + 2) = ⊥) →
      (∀ i ∈ B, derivedSeries (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i})) (d + 1) ≠ ⊥) →
      ∃ s, Equivalent r s ∧ ready s ∧
          ∃ j ∈ B,
          derivedSeries (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (s '' {k | k ≠ j})) (d + 1) = ⊥

theorem descend (lower : H2) (hn : 3 ≤ n) (B : Finset (Fin n))
    (d : ℕ) (r : RelatorTuple n) (hr : (NormallyGenerates r ∧
    
            (∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ l,
            ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r l)).toAdd) = if l = j then 1 else 0) ∧
        ∀ i ∉ B, r i = FreeGroup.of i))
    (hd : ∃ i ∈ B, derivedSeries (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i})) (d + 1) = ⊥) :
    ∃ s, Equivalent r s ∧ (NormallyGenerates s ∧
    
            (∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ l,
            ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (s l)).toAdd) = if l = j then 1 else 0) ∧
        ∀ i ∉ B, s i = FreeGroup.of i) ∧
            ∃ j ∈ B, IsMulCommutative (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (s '' {k | k ≠ j})) := by
  induction d generalizing r with
  | zero =>
    obtain ⟨i,hi,he⟩ := hd
    rw [zero_add, derivedSeries_one, commutator_eq_bot_iff] at he
    exact ⟨r,.refl _,hr,i,hi,he⟩
  | succ d ih =>
    by_cases existsShort : ∃ i ∈ B,
        derivedSeries (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i})) (d + 1) = ⊥
    · exact ih r hr existsShort
    push Not at existsShort
    obtain ⟨s,hrs,hs,hle⟩ := lower n hn B r hr d hd existsShort
    obtain ⟨t,hst,ht,hab⟩ := ih s hs hle
    exact ⟨t,join hrs hst,ht,hab⟩

theorem finish (reach : H1) (lower : H2) (hn : 3 ≤ n) (B : Finset (Fin n))
    (r : RelatorTuple n) (hr : (NormallyGenerates r ∧
    
            (∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ l,
            ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (r l)).toAdd) = if l = j then 1 else 0) ∧
        ∀ i ∉ B, r i = FreeGroup.of i)) : Equivalent r (standardRelators n) := by
  induction B using Finset.strongInductionOn generalizing r
  rename_i B ih
  by_cases ne : B.Nonempty
  · have solv : ∃ s, Equivalent r s ∧ (NormallyGenerates s ∧
    
            (∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ l,
            ((FreeGroup.lift (fun z => Multiplicative.ofAdd (if z = j then (1 : ℤ) else 0)) (s l)).toAdd) = if l = j then 1 else 0) ∧
        ∀ i ∉ B, s i = FreeGroup.of i) ∧
        ∃ j ∈ B, Group.IsSolvable (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (s '' {k | k ≠ j})) := by
      by_cases h : ∃ i ∈ B, Group.IsSolvable (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (r '' {k | k ≠ i}))
      · exact ⟨r,.refl _,hr,h⟩
      push Not at h
      exact reach n hn B ne r hr h
    obtain ⟨s,hrs,hs,j,hj,sol⟩ := solv
    obtain ⟨d,hd⟩ := sol.solvable
    have hle : derivedSeries (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (s '' {k | k ≠ j})) (d + 1) = ⊥ :=
      bot_unique ((derivedSeries_antitone _ (Nat.le_succ d)).trans hd.le)
    obtain ⟨t,hst,ht,i,hi,hc⟩ := descend lower hn B d s hs ⟨j,hj,hle⟩
    have hu := install ht.2.1 i hc
    apply join hrs
    apply join hst
    apply join hu
    apply ih (B.erase i) (Finset.erase_ssubset hi)
    refine ⟨preserve ht.1 hu, ?_, ?_⟩
    · intro a ha b
      by_cases e : b = i <;> simp [e,ht.2.1 a ha]
    · intro a ha
      by_cases e : a = i
      · simp [e]
      · have hout : a ∉ B := fun h => ha (Finset.mem_erase.mpr ⟨e,h⟩)
        simp [e,ht.2.2 a hout]
  · have e : r = standardRelators n := funext fun i => hr.2.2 i (fun hi => ne ⟨i,hi⟩)
    rw [e]
    exact .refl _

theorem main : H1 → H2 → OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2.H2 := by
  intro reach lower n hn r hr _
  obtain ⟨s,hrs,hs⟩ := normalize r hr Finset.univ
  exact join hrs (finish reach lower hn Finset.univ s ⟨preserve hr hrs,hs,by simp⟩)

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R2_H2_R2
