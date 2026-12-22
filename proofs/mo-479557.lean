import OMAStatements.S_mo_479557
import Mathlib

-- Credit: @damred

/-!
# A direct finite-presentation argument for chain rings

MO 479557 (https://mathoverflow.net/questions/479557) asks for a direct proof,
rather than an application of the general Raynaud–Gruson result. The domain case
is due to Nagata (cf. Stacks, Tag 053E). Here we allow *any* nonzero commutative
ring R in which divisibility is total. No completeness or rank bound is needed.

Let I be the kernel of a presentation by finitely many variables. Purity lets
us divide a relation by its content while keeping the new relation in I.
Write P for the nilradical, a prime ideal by total divisibility.

1. Use Dickson's lemma for leading monomials modulo P. Choose a common nilpotent
   divisor d of all the higher coefficients of the finitely many reducers.
   Write J for the ideal they generate. Reduction at the largest exposed
   monomial with coefficient not divisible by d decreases that monomial at
   the cost of a scalar outside P. At termination, divide by the content:
   the resulting primitive relation has an exposed leading monomial modulo P.
   Its coefficient there is outside P, and multiplying the original relation
   by that coefficient makes *every* coefficient divisible by d.
   Thus, up to a scalar outside P, I is contained in J + d I. Iteration kills
   the error since d is nilpotent. Every element of P is divisible by every
   scalar outside P, so J contains every relation with coefficients in P.

2. Use Dickson again for leading *unit* monomials, now recording the gap from
   the leading index to a box containing the support modulo P. Consequently
   finitely many relations supply all unit pivots in every box by monomial
   shifts that stay inside the box modulo P. The pivot matrix is triangular
   modulo the maximal ideal, so ordinary elimination clears all pivot positions
   exactly. A non-nil coefficient in the remainder would give another pivot
   by content division. Hence this remainder belongs to J.
-/

open MvPolynomial
noncomputable section
namespace OMA.TruncDirect
variable {R : Type*} [CommRing R] {n : ℕ}

abbrev Expn (n : ℕ) := Fin n →₀ ℕ
abbrev Poly (n : ℕ) (R : Type*) [CommRing R] := MvPolynomial (Fin n) R

/-- The single scalar case of purity of a flat presentation. -/
def Pure (I : Ideal (Poly n R)) : Prop :=
  ∀ (f : Poly n R), f ∈ I → ∀ c : R, (∀ m, c ∣ coeff m f) →
    ∃ h ∈ I, c • h = f

theorem ker_pure {B : Type*} [CommRing B] [Algebra R B] [Module.Flat R B]
    (φ : Poly n R →ₐ[R] B) (sur : Function.Surjective φ) :
    Pure (RingHom.ker φ) := by
  intro f hf c hc
  obtain ⟨q, rfl⟩ := (C_dvd_iff_dvd_coeff c f).2 hc
  rw [RingHom.mem_ker, ← smul_eq_C_mul, map_smul] at hf
  have rel : ∑ _i : Unit, c • φ q = 0 := by simpa using hf
  obtain ⟨k, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => c) (x := fun _ => φ q) rel
  choose z hz using fun i => sur (y i)
  refine ⟨q - ∑ i, a () i • z i, ?_, ?_⟩
  · rw [RingHom.mem_ker, map_sub, map_sum, sub_eq_zero]
    simp_rw [map_smul, hz]
    exact hy ()
  · rw [smul_sub, Finset.smul_sum]
    have hh (i : Fin k) : c * a () i = 0 := by simpa using ha i
    simp only [smul_smul, hh, zero_smul, Finset.sum_const_zero, sub_zero]
    exact smul_eq_C_mul q c

def Chain (R : Type*) [CommRing R] : Prop := ∀ a b : R, a ∣ b ∨ b ∣ a

theorem choose_coeff (h : Chain R) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hs : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := ih hne
      rcases h (f a) (f i) with h₁|h₂
      · refine ⟨a, Finset.mem_insert_self .., ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact dvd_refl _
        · exact h₁.trans (hmin _ hj)
      · refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact h₂
        · exact hmin _ hj
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem bottom_coeff (h : Chain R) (f : Poly n R) (hf : f ≠ 0) :
    ∃ m : Expn n, coeff m f ≠ 0 ∧ ∀ j, coeff m f ∣ coeff j f := by
  have hn : f.support.Nonempty := by
    by_contra! he
    exact hf (MvPolynomial.ext _ _ fun m => by
      simpa using (notMem_support_iff.mp (show m ∉ f.support by simp [he])))
  obtain ⟨m, hm, hall⟩ := choose_coeff h f.support (fun i => coeff i f) hn
  refine ⟨m, mem_support_iff.mp hm, fun j => ?_⟩
  by_cases hj : j ∈ f.support
  · exact hall j hj
  · rw [notMem_support_iff.mp hj]
    exact dvd_zero _

theorem few {α β : Type*} [PartialOrder α] [WellQuasiOrderedLE α] (P : α → β → Prop) :
    ∃ S : Finset β, (∀ b ∈ S, ∃ a, P a b) ∧
      ∀ a, (∃ b, P a b) → ∃ c ≤ a, ∃ b ∈ S, P c b := by
  classical
  let W := fun a => ∃ b, P a b
  have hf := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain W)
  let T := {a | Minimal W a}
  have hev (a : T) : ∃ b, P a.val b := a.property.1
  choose g hg using hev
  have : Finite T := hf
  let S := Set.range g
  have hs : S.Finite := Set.finite_range g
  refine ⟨hs.toFinset, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, rfl⟩ := hs.mem_toFinset.mp hb
    exact ⟨_, hg i⟩
  · intro a ha
    obtain ⟨c, hc, hh⟩ := exists_minimal_le_of_wellFoundedLT W a ha
    let i : T := ⟨c, hh⟩
    exact ⟨c, hc, g i, hs.mem_toFinset.mpr ⟨i, rfl⟩, hg i⟩

theorem nil_div (ch : Chain R) {a b : R} (ha : a ∉ nilradical R)
    (hb : b ∈ nilradical R) : a ∣ b := by
  exact (ch a b).resolve_right fun ⟨t, e⟩ =>
    ha (e.symm ▸ (nilradical R).mul_mem_right t hb)

theorem reg_mul (ch : Chain R) {a b : R} (ha : a ∉ nilradical R)
    (hb : b ∉ nilradical R) : a * b ∉ nilradical R := by
  intro h
  rcases ch a b with ⟨t, rfl⟩|⟨t, rfl⟩
  · obtain ⟨k, hk⟩ := mem_nilradical.mp h
    apply hb
    apply mem_nilradical.mpr
    refine ⟨2 * k, ?_⟩
    rw [pow_mul, show (a * t) ^ 2 = (a * (a * t)) * t by ring, mul_pow, hk, zero_mul]
  · obtain ⟨k, hk⟩ := mem_nilradical.mp h
    apply ha
    apply mem_nilradical.mpr
    refine ⟨2 * k, ?_⟩
    rw [pow_mul, show (b * t) ^ 2 = (b * t * b) * t by ring, mul_pow, hk, zero_mul]

theorem pure_content [IsLocalRing R] {I : Ideal (Poly n R)}
    (ch : Chain R) (hp : Pure I) {f : Poly n R} (hf : f ∈ I) (hne : f ≠ 0) :
    ∃ (c : R) (h : Poly n R), h ∈ I ∧ c • h = f ∧ ∃ i, IsUnit (coeff i h) := by
  obtain ⟨m, hm, hall⟩ := bottom_coeff ch f hne
  obtain ⟨h, hh, he⟩ := hp f hf (coeff m f) hall
  refine ⟨_, h, hh, he, m, IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ ?_⟩
  intro hu
  have H := congrArg (coeff m) he
  rw [coeff_smul, smul_eq_mul] at H
  exact hm (hu.mul_left_inj.mp (by rw [zero_mul, mul_sub, mul_one, H, sub_self]))

abbrev ord (n : ℕ) : MonomialOrder (Fin n) := MonomialOrder.lex
abbrev key (i : Expn n) := (ord n).toSyn i

def Head (P : Ideal R) (m : Expn n) (f : Poly n R) : Prop :=
  coeff m f ∉ P ∧ ∀ i, key m < key i → coeff i f ∈ P

theorem some_head (P : Ideal R) {f : Poly n R} {i} (hi : coeff i f ∉ P) :
    ∃ m, Head P m f := by
  classical
  let S := f.support.filter (fun m => coeff m f ∉ P)
  have sub (j) (hj : coeff j f ∉ P) : j ∈ S :=
    Finset.mem_filter.mpr ⟨mem_support_iff.mpr (fun e => hj (e.symm ▸ P.zero_mem)), hj⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S key ⟨_, sub i hi⟩
  refine ⟨m, (Finset.mem_filter.mp hm).2, fun j hj => ?_⟩
  exact of_not_not (fun hn => not_le.mpr hj (hmax _ (sub j hn)))

theorem move_coeff (s : Expn n) (f : Poly n R) (i : Expn n) :
    coeff (s + i) (monomial s 1 * f) = coeff i f := by simp

theorem move_other {s m i : Expn n} {f : Poly n R} {P : R → Prop}
    (h0 : P 0) (hh : ∀ j, key m < key j → P (coeff j f)) (hi : key (s + m) < key i) :
    P (coeff i (monomial s 1 * f)) := by
  rw [coeff_monomial_mul']
  split
  next h =>
    rw [one_mul]
    apply hh
    apply (add_lt_add_iff_left (key s)).mp
    simpa only [key, ← map_add, add_tsub_cancel_of_le h] using hi
  exact h0

theorem move_head {m : Expn n} {f : Poly n R} {P : Ideal R}
    (s : Expn n) (h : Head P m f) : Head P (s + m) (monomial s 1 * f) :=
  ⟨by rw [move_coeff]; exact h.1, fun _ hi =>
    move_other (P := fun x => x ∈ P) P.zero_mem h.2 hi⟩

/-! ## Part I: reduction up to a scalar outside the nilradical -/

def Exposed (I : Ideal (Poly n R)) (m : Expn n) : Prop :=
  ∃ f ∈ I, Head (nilradical R) m f

theorem common_tail (ch : Chain R) (S : Finset (Poly n R)) :
    ∃ d : R, d ∈ nilradical R ∧ ∀ f ∈ S, ∀ i,
      coeff i f ∈ nilradical R → d ∣ coeff i f := by
  classical
  let T := insert 0 ((S.biUnion fun f => f.support.image fun i => coeff i f).filter
    fun r => r ∈ nilradical R)
  obtain ⟨d, hd, hall⟩ := choose_coeff ch T id ⟨0, Finset.mem_insert_self ..⟩
  have hd0 : d ∈ nilradical R := by
    rcases Finset.mem_insert.mp hd with rfl|h
    · exact (nilradical R).zero_mem
    · exact (Finset.mem_filter.mp h).2
  refine ⟨d, hd0, fun f hf i hi => ?_⟩
  apply hall (coeff i f)
  by_cases h0 : coeff i f = 0
  · simp [T, h0]
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image.mpr
      ⟨i, mem_support_iff.mpr h0, rfl⟩⟩, hi⟩)

def Reducers (I J : Ideal (Poly n R)) (d : R) : Prop :=
  ∀ m, Exposed I m → ∃ f ∈ J, coeff m f ∉ nilradical R ∧
    ∀ i, key m < key i → d ∣ coeff i f

theorem get_reducers (ch : Chain R) (I : Ideal (Poly n R)) :
    ∃ (J : Ideal (Poly n R)) (d : R),
      J ≤ I ∧ J.FG ∧ d ∈ nilradical R ∧ Reducers I J d := by
  classical
  obtain ⟨S, hs, hmin⟩ := few (fun m f => f ∈ I ∧ Head (nilradical R) m f)
  obtain ⟨d, hd, div⟩ := common_tail ch S
  refine ⟨Ideal.span (S : Set (Poly n R)), d,
    Ideal.span_le.mpr (fun f hf => (hs f hf).choose_spec.1),
    Submodule.fg_span S.finite_toSet, hd, ?_⟩
  intro m hm
  obtain ⟨i, hi, f, hf, _, hl⟩ := hmin m hm
  obtain ⟨s, rfl⟩ := exists_add_of_le hi
  rw [add_comm i s]
  refine ⟨monomial s 1 * f,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (show f ∈ (S : Set (Poly n R)) from hf)),
    by rw [move_coeff]; exact hl.1, fun j hj => ?_⟩
  exact move_other (P := fun x => d ∣ x) (dvd_zero _)
    (fun k hk => div _ hf _ (hl.2 k hk)) hj

def Descent (I J : Ideal (Poly n R)) (d : R) (f : Poly n R) : Prop :=
  ∃ s : R, s ∉ nilradical R ∧ ∃ h ∈ I, s • f - d • h ∈ J

def Bad (I : Ideal (Poly n R)) (d : R) (f : Poly n R) (m : Expn n) : Prop :=
  Exposed I m ∧ ¬ d ∣ coeff m f

theorem stuck [IsLocalRing R] (ch : Chain R) {I J : Ideal (Poly n R)}
    (hp : Pure I) {d : R} {f : Poly n R} (hf : f ∈ I) (hn : ¬Descent I J d f) :
    ∃ m, Bad I d f m ∧ ∀ i, Bad I d f i → key i ≤ key m := by
  classical
  let S := f.support.filter (Bad I d f)
  have hit (m) (hm : Bad I d f m) : m ∈ S :=
    Finset.mem_filter.mpr ⟨mem_support_iff.mpr
      (fun h => hm.2 (h.symm ▸ dvd_zero _)), hm⟩
  have h0 : f ≠ 0 := by
    rintro rfl
    exact hn ⟨1, fun he => (mem_nilradical.mp he).not_isUnit isUnit_one, 0, I.zero_mem, by simp⟩
  obtain ⟨c, h, hh, he, i, hi⟩ := pure_content ch hp hf h0
  have uh : coeff i h ∉ nilradical R := by
    intro he'
    exact (mem_nilradical.mp he').not_isUnit hi
  obtain ⟨m, hm⟩ := some_head _ uh
  have hb : Bad I d f m := by
    refine ⟨⟨h, hh, hm⟩, fun hd => hn ?_⟩
    refine ⟨coeff m h, hm.1, ?_⟩
    obtain ⟨y, hy, ey⟩ := hp _ (I.smul_of_tower_mem (coeff m h) hf) d (by
      intro j
      rw [← he, coeff_smul, smul_eq_mul] at hd
      rw [← he, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm _ c]
      exact dvd_mul_of_dvd_left hd _)
    exact ⟨y, hy, by rw [ey, sub_self]; exact J.zero_mem⟩
  obtain ⟨k, hk, hk'⟩ := Finset.exists_max_image S key ⟨m, hit m hb⟩
  exact ⟨k, (Finset.mem_filter.mp hk).2, fun j hj => hk' _ (hit j hj)⟩

theorem drop_pivot (ch : Chain R) {I J : Ideal (Poly n R)}
    {d : R} {f g : Poly n R} {a b : R} (ha : a ∉ nilradical R)
    (hg : g ∈ J) (hs : Descent I J d (a • f - b • g)) : Descent I J d f := by
  obtain ⟨s, hs, y, hy, he⟩ := hs
  refine ⟨s * a, reg_mul ch hs ha, y, hy, ?_⟩
  rw [smul_sub, smul_smul, sub_right_comm] at he
  exact (J.sub_mem_iff_left (J.smul_of_tower_mem s (J.smul_of_tower_mem b hg))).mp he

theorem descend [IsLocalRing R] (ch : Chain R) {I J : Ideal (Poly n R)}
    (hp : Pure I) {d : R} (hj : J ≤ I) (red : Reducers I J d)
    {u : Poly n R} (hu : u ∈ I) : Descent I J d u := by
  classical
  by_contra hn
  let W := fun b : (ord n).syn => ∃ f ∈ I, ¬Descent I J d f ∧
    ∀ i, Bad I d f i → key i ≤ b
  obtain ⟨m₀, _, hm₀⟩ := stuck ch hp hu hn
  obtain ⟨b, ⟨f, hf, hno, hb⟩, hmin⟩ :=
    exists_minimal_of_wellFoundedLT W ⟨key m₀, u, hu, hn, hm₀⟩
  obtain ⟨m, hm, htop⟩ := stuck ch hp hf hno
  obtain ⟨g, hg, ha, hhigh⟩ := red _ hm.1
  let t := coeff m g • f - coeff m f • g
  have ht : t ∈ I := I.sub_mem (I.smul_of_tower_mem _ hf) (I.smul_of_tower_mem _ (hj hg))
  have hnt : ¬Descent I J d t := fun he => hno (drop_pivot ch ha hg he)
  obtain ⟨i, hi, hit⟩ := stuck ch hp ht hnt
  have low : key i < key m := by
    rcases lt_trichotomy (key i) (key m) with h|h|h
    · exact h
    · have h' : i = m := (ord n).toSyn.injective h
      subst i
      apply False.elim
      apply hi.2
      simp [t, mul_comm]
    · have div : d ∣ coeff i f := of_not_not fun nd =>
        (not_le.mpr h) (htop _ ⟨hi.1, nd⟩)
      apply False.elim
      apply hi.2
      simp only [t, coeff_sub, coeff_smul, smul_eq_mul]
      exact dvd_sub (dvd_mul_of_dvd_right div _) (dvd_mul_of_dvd_right (hhigh _ h) _)
  have lower := low.trans_le (hb m hm)
  exact (not_le.mpr lower) (hmin ⟨t, ht, hnt, hit⟩ lower.le)

theorem iterate [IsLocalRing R] (ch : Chain R) {I J : Ideal (Poly n R)}
    (hp : Pure I) {d : R} (hj : J ≤ I) (red : Reducers I J d)
    {u : Poly n R} (hu : u ∈ I) (k : ℕ) : Descent I J (d ^ k) u := by
  induction k with
  | zero => exact ⟨1, fun he => (mem_nilradical.mp he).not_isUnit isUnit_one, u, hu, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, y, hy, es⟩ := ih
    obtain ⟨t, ht, z, hz, et⟩ := descend ch hp hj red hy
    refine ⟨t * s, reg_mul ch ht hs, z, hz, ?_⟩
    have hm := J.add_mem (J.smul_of_tower_mem t es)
      (J.smul_of_tower_mem (d ^ k) et)
    simp only [smul_sub, smul_smul] at hm
    rwa [mul_comm t (d ^ k), sub_add_sub_cancel, ← pow_succ] at hm

theorem nil_part [IsLocalRing R] (ch : Chain R) {I : Ideal (Poly n R)}
    (hp : Pure I) : ∃ J : Ideal (Poly n R), J ≤ I ∧ J.FG ∧
      ∀ f ∈ I, (∀ i, coeff i f ∈ nilradical R) → f ∈ J := by
  obtain ⟨J, d, hj, hfg, hd, red⟩ := get_reducers ch I
  obtain ⟨k, hk⟩ := mem_nilradical.mp hd
  refine ⟨J, hj, hfg, fun f hf hh => ?_⟩
  by_cases h0 : f = 0
  · rw [h0]; exact J.zero_mem
  obtain ⟨m, _, hall⟩ := bottom_coeff ch f h0
  obtain ⟨u, hu, heq⟩ := hp f hf (coeff m f) hall
  obtain ⟨s, hs, v, _, he⟩ := iterate ch hp hj red hu k
  rw [hk, zero_smul, sub_zero] at he
  obtain ⟨t, ht⟩ := nil_div ch hs (hh m)
  rw [← heq, ht]
  rw [mul_comm s t, ← smul_smul]
  exact J.smul_of_tower_mem _ he

/-! ## Part II: unit pivots in bounded boxes -/

def Box (b : Expn n) (f : Poly n R) : Prop :=
  ∀ i, ¬ i ≤ b → coeff i f ∈ nilradical R

theorem Box.sub {b : Expn n} {f g : Poly n R} (hf : Box b f) (hg : Box b g) :
    Box b (f - g) := by
  intro i hi
  rw [coeff_sub]
  exact (nilradical R).sub_mem (hf _ hi) (hg _ hi)

theorem Box.smul {b : Expn n} {f : Poly n R} (hf : Box b f) (a : R) :
    Box b (a • f) := by
  intro i hi
  rw [coeff_smul, smul_eq_mul]
  exact (nilradical R).mul_mem_left _ (hf _ hi)

theorem Box.move {b c : Expn n} {f : Poly n R} (hf : Box b f) (s : Expn n)
    (h : s + b ≤ c) : Box c (monomial s 1 * f) := by
  intro i hi
  rw [coeff_monomial_mul']
  split
  next he =>
    rw [one_mul]
    apply hf
    intro hle
    apply hi
    calc
      i = s + (i - s) := (add_tsub_cancel_of_le he).symm
      _ ≤ s + b := by gcongr
      _ ≤ c := h
  exact (nilradical R).zero_mem

variable [IsLocalRing R]

def Pivot (I : Ideal (Poly n R)) (b m : Expn n) : Prop :=
  ∃ f ∈ I, Box b f ∧ Head (IsLocalRing.maximalIdeal R) m f

theorem Pivot.le {I : Ideal (Poly n R)} {b m : Expn n} (h : Pivot I b m) : m ≤ b := by
  obtain ⟨f, _, hb, hm⟩ := h
  exact of_not_not fun hn => (mem_nilradical.mp (hb _ hn)).not_isUnit
    (IsLocalRing.notMem_maximalIdeal.mp hm.1)

theorem get_pivots (I : Ideal (Poly n R)) :
    ∃ J : Ideal (Poly n R), J ≤ I ∧ J.FG ∧ ∀ b m, Pivot I b m → Pivot J b m := by
  classical
  let W := fun (a : Expn n × Expn n) (f : Poly n R) =>
    f ∈ I ∧ Box (a.1 + a.2) f ∧ Head (IsLocalRing.maximalIdeal R) a.1 f
  obtain ⟨S, hs, hmin⟩ := few W
  refine ⟨Ideal.span (S : Set (Poly n R)), Ideal.span_le.mpr (fun f hf =>
    (hs f hf).choose_spec.1), Submodule.fg_span S.finite_toSet, ?_⟩
  intro b m hm
  have hmb := hm.le
  have hx : ∃ f, W (m, b - m) f := by
    simpa only [W, Pivot, add_tsub_cancel_of_le hmb] using hm
  obtain ⟨⟨j, v⟩, hv, g, hg, _, hbox, hhead⟩ := hmin _ hx
  have h₁ : j ≤ m := hv.1
  have h₂ : v ≤ b - m := hv.2
  let s := m - j
  have hsj : s + j = m := tsub_add_cancel_of_le h₁
  have hle : s + (j + v) ≤ b := by
    rw [← add_assoc, hsj]
    exact (add_le_add_right h₂ m).trans_eq (add_tsub_cancel_of_le hmb)
  refine ⟨monomial s 1 * g,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (show g ∈ (S : Set (Poly n R)) from hg)),
    hbox.move _ hle, ?_⟩
  exact hsj ▸ move_head s hhead

omit [IsLocalRing R] in
theorem Box.add {b : Expn n} {f g : Poly n R} (hf : Box b f) (hg : Box b g) :
    Box b (f + g) := by
  intro i hi
  rw [coeff_add]
  exact (nilradical R).add_mem (hf _ hi) (hg _ hi)

/-- Eliminate unit pivots in increasing order. The congruences on larger
indices guarantee that the next pivot remains invertible. -/
theorem project {b : Expn n} {J : Ideal (Poly n R)} (S : Finset (Expn n))
    (hs : ∀ m ∈ S, Pivot J b m) (f : Poly n R) :
    ∃ g ∈ J, Box b g ∧ (∀ i ∈ S, coeff i g = coeff i f) ∧
      ∀ j, (∀ i ∈ S, key i < key j) → coeff j g ∈ IsLocalRing.maximalIdeal R := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    let M := IsLocalRing.maximalIdeal R
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      refine ⟨0, J.zero_mem, ?_, by simp, by simp⟩
      intro i _
      simp
    obtain ⟨m, hm, htop⟩ := Finset.exists_max_image S key h
    let T := S.erase m
    have sst : T ⊂ S := Finset.erase_ssubset hm
    have hhigh (i) (hi : i ∈ T) : key i < key m :=
      (htop i (sst.1 hi)).lt_of_ne (fun e =>
        (Finset.mem_erase.mp hi).1 ((ord n).toSyn.injective e))
    have aux := ih T sst (fun i hi => hs i (sst.1 hi))
    obtain ⟨g, hg, bg, cg, tg⟩ := aux f
    obtain ⟨u, hu, bu, cu, tu⟩ := hs m hm
    obtain ⟨v, hv, bv, cv, tv⟩ := aux u
    have vsmall : coeff m v ∈ M := tv m hhigh
    have unit : IsUnit (coeff m (u - v)) := by
      rw [coeff_sub]
      apply IsLocalRing.notMem_maximalIdeal.mp
      intro hbad
      have hmain := M.add_mem hbad vsmall
      rw [sub_add_cancel] at hmain
      exact cu hmain
    obtain ⟨a, ha⟩ := (show coeff m (u - v) ∣ coeff m f - coeff m g from unit.dvd)
    refine ⟨g + a • (u - v), J.add_mem hg (J.smul_of_tower_mem a (J.sub_mem hu hv)),
      bg.add ((bu.sub bv).smul a), ?_, ?_⟩
    · intro i hi
      rw [coeff_add, coeff_smul, smul_eq_mul]
      by_cases e : i = m
      · subst i
        rw [mul_comm a, ← ha, add_sub_cancel]
      · have hit : i ∈ T := Finset.mem_erase.mpr ⟨e, hi⟩
        rw [cg _ hit, coeff_sub, cv _ hit, sub_self, mul_zero, add_zero]
    · intro j hj
      rw [coeff_add, coeff_smul, smul_eq_mul, coeff_sub]
      have high : ∀ i ∈ T, key i < key j := fun i hi => hj i (sst.1 hi)
      exact M.add_mem (tg _ high) (M.mul_mem_left _ (M.sub_mem (tu _ (hj _ hm)) (tv _ high)))


theorem remaining (ch : Chain R) {I : Ideal (Poly n R)}
    (hp : Pure I) {b : Expn n} {f : Poly n R} (hf : f ∈ I) (bb : Box b f)
    (hzero : ∀ m, Pivot I b m → coeff m f = 0) : ∀ i, coeff i f ∈ nilradical R := by
  intro i
  by_contra hni
  have hne : f ≠ 0 := by
    rintro rfl
    exact hni (by simp)
  obtain ⟨c, h, hh, he, j, hj⟩ := pure_content ch hp hf hne
  rw [← he, coeff_smul, smul_eq_mul] at hni
  have hc : c ∉ nilradical R :=
    fun hc => hni ((nilradical R).mul_mem_right _ hc)
  have hb : Box b h := by
    intro k hk
    have h₁ := bb k hk
    rw [← he, coeff_smul, smul_eq_mul] at h₁
    exact of_not_not fun hn => reg_mul ch hc hn h₁
  obtain ⟨m, hm⟩ := some_head _ (IsLocalRing.notMem_maximalIdeal.mpr hj)
  have hu := IsLocalRing.notMem_maximalIdeal.mp hm.1
  have e := hzero m ⟨h, hh, hb, hm⟩
  rw [← he, coeff_smul, smul_eq_mul] at e
  exact hc ((hu.mul_left_inj.mp (show c * coeff m h = 0 * coeff m h by rw [e, zero_mul])).symm ▸
    (nilradical R).zero_mem)

theorem finitely_generated (ch : Chain R) {I : Ideal (Poly n R)} (hp : Pure I) : I.FG := by
  classical
  obtain ⟨J, hj, fj, cover⟩ := get_pivots I
  obtain ⟨K, hk, fk, leave⟩ := nil_part ch hp
  suffices I = J ⊔ K by rw [this]; exact Submodule.FG.sup (N₁ := J) (N₂ := K) fj fk
  refine le_antisymm (fun f hf => ?_) (sup_le hj hk)
  let b : Expn n := f.support.sup id
  have bb : Box b f := by
    intro i hi
    have hn : i ∉ f.support := fun h => hi (Finset.le_sup (f := id) h)
    rw [notMem_support_iff.mp hn]
    exact (nilradical R).zero_mem
  let S := (Finset.Iic b).filter (Pivot I b)
  obtain ⟨g, hg, bg, eqg, _⟩ := project S
    (fun i hi => cover _ _ (Finset.mem_filter.mp hi).2) f
  have hfg : f - g ∈ I := I.sub_mem hf (hj hg)
  have inK := leave _ hfg (remaining ch hp hfg (bb.sub bg) (by
    intro m hm
    rw [coeff_sub, eqg _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hm.le, hm⟩), sub_self]))
  exact Submodule.mem_sup.mpr ⟨g, hg, f - g, inK, by abel⟩

/-- No restriction on rank, residue characteristic or completeness. -/
theorem presentation (R : Type*) [CommRing R] [Nontrivial R] [PreValuationRing R]
    (A : Type*) [CommRing A] [Algebra R A] (ht : Algebra.FiniteType R A)
    [Module.Flat R A] : Algebra.FinitePresentation R A := by
  obtain ⟨k, φ, sur⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ht
  exact ⟨k, φ, sur, finitely_generated ValuationRing.dvd_total (ker_pure φ sur)⟩

end OMA.TruncDirect
end

theorem OMA.solution : type_of% @OMA.S_mo_479557.main := by
  intro R _ _ _ π _ hπ _ A _ _ ht hf
  let I := Ideal.span ({π} : Set R)
  have hI : I ≠ ⊤ := fun e => hπ (Ideal.span_singleton_eq_top.mp e)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : PreValuationRing (R ⧸ I) :=
    Function.Surjective.preValuationRing (R := R) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact OMA.TruncDirect.presentation (R ⧸ I) A ht
