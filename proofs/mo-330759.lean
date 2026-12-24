import OMAStatements.S_mo_330759

/-!
Source: https://mathoverflow.net/questions/330759
Credit: @Cameron-Lyons (Codex)

For the trace test use a closed point of the scheme fiber over the
generic point of each test cycle. For the jet test minimize the list
of generators preserving all rank bounds. Two different generators
with one label contradict submodularity on their deletion witnesses.
The resulting transversal picks actual sections. Follow the component
through the transverse point and account for all lost degree, then
recover primary ideals by localizing and applying Nakayama.
-/

namespace OMA.S_mo_330759
noncomputable section
open scoped Classical
open Module Submodule
open CategoryTheory AlgebraicGeometry
universe u

variable {I S V K : Type} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]

private theorem crossed {d : I × S → V} {t : Finset (I × S)}
    (ht : ranks K d t) {a b : I × S} (hab : a ≠ b) (hi : a.1 = b.1)
    {u v : Finset I} (hu : a.1 ∈ u) (hv : b.1 ∈ v) :
    (u ∪ v).card + ((u ∩ v).erase a.1).card ≤
      finrank K (pool K d (t.erase a) u) + finrank K (pool K d (t.erase b) v) := by
  let P := pool K d (t.erase a) u
  let Q := pool K d (t.erase b) v
  have hs : pool K d t (u ∪ v) ≤ P ⊔ Q := by
    unfold P Q pool
    rw [← span_union]
    apply span_mono
    rintro _ ⟨c, ⟨hc, hc'⟩, rfl⟩
    have hc' := Finset.mem_union.mp hc'
    by_cases ca : c = a
    · subst c
      exact Or.inr ⟨a, ⟨Finset.mem_erase.mpr ⟨hab, hc⟩, hi.symm ▸ hv⟩, rfl⟩
    by_cases cb : c = b
    · subst c
      exact Or.inl ⟨b, ⟨Finset.mem_erase.mpr ⟨ca, hc⟩, hi ▸ hu⟩, rfl⟩
    rcases hc' with h | h
    · exact Or.inl ⟨c, ⟨Finset.mem_erase.mpr ⟨ca,hc⟩,h⟩,rfl⟩
    · exact Or.inr ⟨c, ⟨Finset.mem_erase.mpr ⟨cb,hc⟩,h⟩,rfl⟩
  have hi' : pool K d t ((u ∩ v).erase a.1) ≤ P ⊓ Q := by
    have h :
        {c | c ∈ t ∧ c.1 ∈ (u ∩ v).erase a.1} ⊆
          {c | c ∈ t.erase a ∧ c.1 ∈ u} ∩ {c | c ∈ t.erase b ∧ c.1 ∈ v} := by
      rintro c ⟨hc,h⟩
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hm
      exact ⟨⟨Finset.mem_erase.mpr ⟨fun e => hn (congrArg Prod.fst e),hc⟩,h1⟩,
        ⟨Finset.mem_erase.mpr ⟨fun e => hn ((congrArg Prod.fst e).trans hi.symm),hc⟩,h2⟩⟩
    exact le_inf (span_mono (Set.image_mono (h.trans Set.inter_subset_left)))
      (span_mono (Set.image_mono (h.trans Set.inter_subset_right)))
  exact (Nat.add_le_add ((ht _).trans (finrank_mono hs))
    ((ht _).trans (finrank_mono hi'))).trans_eq (finrank_sup_add_finrank_inf_eq P Q)

private theorem failureAt {d : I × S → V} {t : Finset (I × S)}
    (ht : ranks K d t) {a : I × S} (h : ¬ranks K d (t.erase a)) :
    ∃ u : Finset I, a.1 ∈ u ∧ finrank K (pool K d (t.erase a) u) < u.card := by
  unfold ranks at h
  push Not at h
  obtain ⟨u,hu⟩ := h
  refine ⟨u, ?_, hu⟩
  by_contra hn
  refine (not_lt_of_ge ((ht u).trans (finrank_mono ?_))) hu
  apply span_mono
  apply Set.image_mono
  rintro c ⟨hc, hcu⟩
  exact ⟨Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hc⟩,hcu⟩

private theorem uniqueLabel {d : I × S → V} {t : Finset (I × S)}
    (ht : ranks K d t) (hm : ∀ c ∈ t, ¬ranks K d (t.erase c))
    {a b : I × S} (ha : a ∈ t) (hb : b ∈ t) (hi : a.1 = b.1) : a = b := by
  by_contra h
  obtain ⟨u,hu,hu'⟩ := failureAt ht (hm a ha)
  obtain ⟨v,hv,hv'⟩ := failureAt ht (hm b hb)
  have hbnd := crossed ht h hi hu hv
  have he := Finset.card_erase_add_one (Finset.mem_inter.mpr
    (show a.1 ∈ u ∧ a.1 ∈ v from ⟨hu, hi.symm ▸ hv⟩))
  have hc := Finset.card_union_add_card_inter u v
  omega

private theorem nonemptyLabel {d : I × S → V} {t : Finset (I × S)}
    (h : ranks K d t) (i : I) : ∃ z : S, (i,z) ∈ t := by
  by_contra hn
  have he : {a : I × S | a ∈ t ∧ a.1 ∈ ({i} : Finset I)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨j,z⟩ ⟨hz,hj⟩
    have hij : j = i := Finset.mem_singleton.mp hj
    subst j
    exact hn ⟨z,hz⟩
  have hh := h {i}
  unfold pool at hh
  rw [he] at hh
  simp at hh

private theorem representatives [Fintype I] {d : I × S → V} {t : Finset (I × S)}
    (h : ranks K d t) : ∃ s : I → S, (∀ i, (i,s i) ∈ t) ∧ independent K d s := by
  let good := t.powerset.filter (ranks K d)
  have hg : t ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl t), h⟩
  obtain ⟨r,hr,hm⟩ := good.exists_min_image Finset.card ⟨t,hg⟩
  obtain ⟨hrsub,hrank⟩ := Finset.mem_filter.mp hr
  have hrs := Finset.mem_powerset.mp hrsub
  have hmin : ∀ c ∈ r, ¬ranks K d (r.erase c) := by
    intro c hc he
    have hl := hm (r.erase c) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hrs), he⟩)
    exact (not_lt_of_ge hl) (Finset.card_erase_lt_of_mem hc)
  choose s hs using nonemptyLabel hrank
  refine ⟨s, fun i => hrs (hs i), ?_⟩
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [← Finset.card_univ]
  apply (hrank Finset.univ).trans
  apply finrank_mono
  apply span_mono
  rintro _ ⟨a,⟨ha,_⟩,rfl⟩
  exact ⟨a.1,congrArg d (uniqueLabel hrank hmin (hs a.1) ha rfl)⟩

private theorem rankNecessary {d : I × S → V} {t : Finset (I × S)}
    {s : I → S} (h : independent K d s)
    (g : ∀ i, d (i,s i) ∈ pool K d t {i}) : ranks K d t := by
  intro u
  have hi := LinearIndependent.comp h (fun i : ↥u => i.val) Subtype.val_injective
  rw [← Fintype.card_coe u, ← finrank_span_eq_card hi]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have sub : pool K d t {i.val} ≤ pool K d t u := by
    apply span_mono
    apply Set.image_mono
    rintro a ⟨ha,ha'⟩
    exact ⟨ha, (Finset.mem_singleton.mp ha').symm ▸ i.property⟩
  exact sub (g i.val)

section Carrier

variable {A : Type} {n total target : ℕ} {G : Set A} {D : Fin n → Set A}
  (F : Flag G D total target)

private def rest (i : Fin n) : ℕ :=
  ∑ U ∈ (F.parts i).erase (F.W (i.val+1)), F.mult i U * F.deg (i.val+1) U

private theorem balance (i : Fin n) :
    F.deg i.val (F.W i.val) = rest F i + F.deg (i.val+1) (F.W (i.val+1)) := by
  rw [F.bezout, ← Finset.sum_erase_add _ _ (F.next i), F.simple,one_mul]
  rfl

private theorem decreasing {k l : ℕ} (a : k ≤ l) (b : l ≤ n) :
    F.deg l (F.W l) ≤ F.deg k (F.W k) := by
  induction l, a using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    have he := balance F ⟨l,b⟩
    exact (he.symm ▸ Nat.le_add_left _ _ : F.deg (l+1) (F.W (l+1)) ≤
      F.deg l (F.W l)) |>.trans (ih (Nat.le_of_succ_le b))

private theorem noLoss (he : total = target) (i : Fin n) : rest F i = 0 := by
  have u := decreasing F (Nat.zero_le i.val) i.isLt.le
  have v := decreasing F (show i.val+1 ≤ n from i.isLt) le_rfl
  rw [F.firstDeg] at u
  rw [F.lastDeg] at v
  have a := balance F i
  omega

private theorem noBranch (he : total = target) (i : Fin n) {U : Set A}
    (hU : U ∈ F.parts i) : U = F.W (i.val+1) := by
  by_contra ht
  have hpos : 0 < rest F i := by
    apply (F.positive i U hU).trans_le
    exact Finset.single_le_sum (f := fun W => F.mult i W * F.deg (i.val+1) W)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ht,hU⟩)
  exact ne_of_gt hpos (noLoss F he i)

include F in
private theorem pointInGraph (he : total = target) (p : A) (hp : ∀ i, p ∈ D i) :
    p ∈ G := by
  have h : ∀ k, k ≤ n → p ∈ F.W k := by
    intro k hk
    induction k with
    | zero => rw [F.start]; trivial
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      obtain ⟨U,hu,hpu⟩ := (F.cover i p).mp ⟨ih (Nat.le_of_succ_le hk),hp i⟩
      rw [noBranch F he i hu] at hpu
      exact hpu
  rw [← F.finish]
  exact h n le_rfl

private theorem previous {k : ℕ} (hk : k ≤ n) {p : A} (hp : p ∈ F.W k) :
    ∀ i, i.val < k → p ∈ D i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    have h : p ∈ F.W k ∩ D j := (F.cover j p).mpr ⟨_,F.next j,hp⟩
    intro i hi
    by_cases he : i.val = k
    · have e : i = j := Fin.ext he
      rw [e]
      exact h.2
    exact ih (Nat.le_of_succ_le hk) h.1 i (by omega)

include F in
private theorem exactDegree (hc : ∀ p : A, (∀ i, p ∈ D i) → p ∈ G) :
    total = target := by
  have he : ∀ i, (F.parts i).erase (F.W (i.val+1)) = ∅ := by
    intro i
    apply Finset.eq_empty_of_forall_notMem
    intro U hu
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hu
    obtain ⟨p,hp,hng,hl⟩ := F.meet i U hm hne
    have hw := (F.cover i p).mpr ⟨U,hm,hp⟩
    apply hng
    apply hc
    intro j
    rcases lt_trichotomy j i with h | h | h
    · exact previous F i.isLt.le hw.1 j h
    · exact h.symm ▸ hw.2
    · exact hl j h
  have h : ∀ k, k ≤ n → F.deg k (F.W k) = total := by
    intro k hk
    induction k with
    | zero => exact F.firstDeg
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      have hbal := balance F i
      rw [rest,he,Finset.sum_empty,zero_add] at hbal
      exact hbal.symm.trans (ih (Nat.le_of_succ_le hk))
  exact (h n le_rfl).symm.trans F.lastDeg

end Carrier

private theorem onePoint {X Y : Type} {n : ℕ} {f : X → Y}
    (E : Equations K X Y V S n f) : cutsOut E ↔ jetTest E := by
  constructor
  · rintro ⟨s,h,c,x,hi⟩
    obtain ⟨F⟩ := E.flag s h x hi
    exact ⟨exactDegree F (fun p => (c p).mp),x,rankNecessary hi (fun i => E.gen x i _ (h i))⟩
  · rintro ⟨he,x,hr⟩
    obtain ⟨s,hs,hi⟩ := representatives hr
    have h : ∀ i, s i ∈ E.allowed i := fun i => E.available _ (hs i)
    obtain ⟨F⟩ := E.flag s h x hi
    refine ⟨s,h,fun p => ⟨pointInGraph F he p,?_⟩,x,hi⟩
    rintro hp i
    rw [← Prod.eta p, show p.2 = f p.1 from hp]
    exact E.through i (s i) (h i) _

section Lift

variable {Z W : Scheme.{u}} (p : Z ⟶ W) [IsProper p]

private theorem closedDegree (y : W) (z : p.fiber y) (hz : IsClosed {z}) :
    0 < residueDegree p y z := by
  let h := (p.fiber y).fromSpecResidueField z ≫ p.fiberToSpecResidueField y
  have hf : IsFinite h := by
    have : LocallyOfFiniteType (p.fiberToSpecResidueField y) :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
        (IsPullback.of_hasPullback p (W.fromSpecResidueField y)) inferInstance
    have := isClosed_singleton_iff_isClosedImmersion.mp hz
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    dsimp [h]
    infer_instance
  let a := Spec.preimage h
  have ha : a.hom.Finite := by
    rw [← IsFinite.SpecMap_iff]
    simpa [a] using hf
  let := a.hom.toAlgebra
  have : Module.Finite (W.residueField y) ((p.fiber y).residueField z) := ha
  exact Module.finrank_pos

private theorem liftPoint (y : W) (hy : y ∈ Set.range p) :
    ∃ z : p.fiber y, 0 < residueDegree p y z := by
  obtain ⟨x,rfl⟩ := hy
  have hne : (Set.univ : Set (p.fiber (p x))).Nonempty := ⟨p.asFiber x,trivial⟩
  obtain ⟨z,_,hz⟩ := isClosed_univ.exists_closed_singleton hne
  exact ⟨z,closedDegree p _ z hz⟩

end Lift

section Trace

variable {J : Type} [Fintype I] [Fintype J]

private theorem posScale {x : K} (h : positiveOrZero x) (m : ℕ) :
    positiveOrZero (m • x) := by
  obtain ⟨a,b,hb,he⟩ := h
  refine ⟨m*a,b,hb,?_⟩
  rw [nsmul_eq_mul,mul_left_comm,he,Nat.cast_mul]

private theorem posDescend {x : K} {m : ℕ} (hm : 0 < m)
    (h : positiveOrZero (m • x)) : positiveOrZero x := by
  obtain ⟨a,b,hb,he⟩ := h
  refine ⟨a,b*m,Nat.mul_pos hb hm,?_⟩
  rw [nsmul_eq_mul] at he
  rw [Nat.cast_mul,mul_assoc,he]

private theorem contraction (sign : I → K) (F : Matrix J I K) (T : Matrix I J K) :
    ∑ j, ∑ i, F j i * T i j * sign i =
      (Matrix.diagonal sign * (T * F)).trace := by
  rw [Finset.sum_comm,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.diagonal_mul,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem byImage {Z W : Scheme.{u}} (sign : I → K) (p : Z ⟶ W) [IsProper p]
    (F : Matrix J I K) (T : Z → Matrix I J K) (H : W → Matrix I I K)
    (h : pushLaw p F T H) : graphNef (Z := Z) sign F T ↔ imageTest sign p H := by
  have eq : ∀ y (z : p.fiber y), (∑ j, ∑ i, F j i * T (p.fiberι y z) i j * sign i) =
      residueDegree p y z • (Matrix.diagonal sign * H y).trace := by
    intro y z
    rw [contraction,h, Matrix.mul_smul, Matrix.trace_smul]
  constructor
  · intro hn y hy
    obtain ⟨z,hz⟩ := liftPoint p y hy
    apply posDescend hz
    rw [← eq]
    exact hn _
  · intro ht x
    have he := eq (p x) (p.asFiber x)
    rw [Scheme.Hom.fiberι_asFiber] at he
    rw [he]
    exact posScale (ht _ ⟨x,rfl⟩) _

end Trace

/-- Recover the ideal on an affine chart from the first-order test at
the generic point. Primaryness rules out embedded components. -/
private theorem primaryTest {R : Type} [CommRing R] [IsNoetherianRing R]
    {P Q : Ideal R} [P.IsPrime] (hq : Q.IsPrimary) (hrad : Q.radical = P) :
    Q = P ↔ ∀ x ∈ P, ∃ s ∉ P, s * x ∈ Q ⊔ P ^ 2 := by
  constructor
  · rintro rfl x hx
    exact ⟨1, Ideal.one_notMem _, by rw [one_mul]; exact Ideal.mem_sup_left hx⟩
  intro h
  let L := Localization.AtPrime P
  let j := algebraMap R L
  have hle : P.map j ≤ (Q ⊔ P ^ 2).map j := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L _ x).mpr (h x hx)
  rw [Ideal.map_sup, Ideal.map_pow, pow_two, ← Ideal.smul_eq_mul] at hle
  have hj : P.map j ≤ Ideal.jacobson ⊥ := by
    rw [show P.map j = IsLocalRing.maximalIdeal L from
      IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    exact IsLocalRing.maximalIdeal_le_jacobson _
  have hloc : P.map j ≤ Q.map j :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (Ideal.fg_of_isNoetherianRing _) hj hle
  refine le_antisymm (hrad ▸ Ideal.le_radical) ?_
  intro x hx
  obtain ⟨s,hs,hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl L Q x).mp (hloc (Ideal.mem_map_of_mem j hx))
  rw [mul_comm] at hsx
  exact ((Ideal.isPrimary_iff.mp hq).2 hsx).resolve_right (by rw [hrad]; exact hs)

theorem graphTests :
    (∀ {I J K : Type} [Field K] [Fintype I] [Fintype J]
      {Z W : Scheme.{u}} (sign : I → K) (p : Z ⟶ W) [IsProper p]
      (F : Matrix J I K) (T : Z → Matrix I J K) (H : W → Matrix I I K),
      pushLaw p F T H → (graphNef (Z := Z) sign F T ↔ imageTest sign p H)) ∧
    (∀ {K X Y V S : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {n : ℕ} {f : X → Y} (E : Equations K X Y V S n f), cutsOut E ↔ jetTest E) ∧
    (∀ {R : Type} [CommRing R] [IsNoetherianRing R] {P Q : Ideal R}
      [P.IsPrime], Q.IsPrimary → Q.radical = P →
      (Q = P ↔ ∀ x ∈ P, ∃ s ∉ P, s * x ∈ Q ⊔ P ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I J K _ _ _ Z W sign p _ F T H h
    exact byImage sign p F T H h
  · intro K X Y V S _ _ _ _ n f E
    exact onePoint E
  · intro R _ _ P Q _ hq hr
    exact primaryTest hq hr

end
end OMA.S_mo_330759

open OMA.S_mo_330759

theorem OMA.solution : type_of% @OMA.S_mo_330759.main := by
  exact graphTests
