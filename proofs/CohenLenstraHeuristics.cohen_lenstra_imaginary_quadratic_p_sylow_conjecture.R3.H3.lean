import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3
import Mathlib

/-!
For a finite abelian (p)-group, the successive differences of the logarithms
of the torsion sizes count the cyclic factors of length greater than each index.
The endomorphism count and the diagonal blocks modulo (p) give the automorphism
count in terms of these same ranks.
-/

namespace OMA.CohenLenstraH3

open Finset
open scoped BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private lemma primeP : p.Prime := Fact.out

private abbrev Factors {ι : Type} (p : ℕ) (e : ι → ℕ) :=
  (i : ι) → ZMod (p ^ e i)

private instance powNeZero (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero _ (primeP (p := p)).ne_zero⟩

private lemma decompose (G : Type) [CommGroup G] [Finite G] (hg : IsPGroup p G) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, 0 < e i) ∧
      Nonempty (G ≃* Multiplicative (Factors p e)) := by
  classical
  -- Cyclic coordinates as in Erdos1160.erdos_1160.variants.sum.R2.H3.R2.H2.R1.H2.R1.H3.R1.H1.
  obtain ⟨ι, _, n, hn, ⟨f⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hg
  have hc : ∏ i, n i = p ^ m := by
    rw [← hm, Nat.card_congr f.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => (Nat.card_zmod _).symm
  have hex (i : ι) : ∃ a ≤ m, n i = p ^ a := by
    apply (Nat.dvd_prime_pow primeP).mp
    rw [← hc]
    exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  choose e _ he using hex
  refine ⟨ι, inferInstance, e, ?_, ⟨f.trans ?_⟩⟩
  · intro i
    have := hn i
    rw [he i] at this
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at this
  · refine (MulEquiv.piCongrRight fun i => ?_).trans (MulEquiv.piMultiplicative _).symm
    rw [he i]

omit [Fact p.Prime] in
private lemma card_sylow_ker {A : Type} [CommGroup A] (P : Sylow p A) (n : ℕ) :
    Nat.card (powMonoidHom (p ^ n) : A →* A).ker =
      Nat.card (powMonoidHom (p ^ n) : P →* P).ker := by
  let K := (powMonoidHom (p ^ n) : A →* A).ker
  have hK : IsPGroup p K := by
    intro x
    exact ⟨n, Subtype.ext x.property⟩
  have hKP : K ≤ (P : Subgroup A) := hK.le_sylow_of_normal P
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨⟨x, hKP x.property⟩, Subtype.ext x.property⟩
      invFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_ker_congr {A B : Type} [CommGroup A] [CommGroup B] (f : A ≃* B) (d : ℕ) :
    Nat.card (powMonoidHom d : A →* A).ker =
      Nat.card (powMonoidHom d : B →* B).ker :=
  Nat.card_congr (Equiv.subtypeEquiv f.toEquiv fun x => by
    change x ^ d = 1 ↔ f x ^ d = 1
    rw [← map_pow, ← map_one f, f.injective.eq_iff])

private lemma card_cyclic_ker (a b : ℕ) :
    Nat.card (nsmulAddMonoidHom (p ^ a) : ZMod (p ^ b) →+ ZMod (p ^ b)).ker = p ^ min a b := by
  rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.gcd_eq_right (Nat.pow_dvd_pow _ h)]
  · rw [min_eq_right h, Nat.gcd_eq_left (Nat.pow_dvd_pow _ h)]

private def rank {ι : Type} [Fintype ι] (e : ι → ℕ) (j : ℕ) : ℕ := by
  classical
  exact (univ.filter fun i => j < e i).card

private lemma rank_antitone {ι : Type} [Fintype ι] (e : ι → ℕ) : Antitone (rank e) := by
  classical
  intro j l hjl
  exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hjl.trans_lt (mem_filter.mp hi).2⟩

private lemma rank_zero_iff {ι : Type} [Fintype ι] (e : ι → ℕ) (k : ℕ) :
    rank e k = 0 ↔ ∀ i, e i ≤ k := by
  classical
  simp [rank, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, not_lt]

private lemma rank_sub_rank {ι : Type} [Fintype ι] (e : ι → ℕ) (j : ℕ) :
    rank e j - rank e (j + 1) = Nat.card {i // e i = j + 1} := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := univ.filter (fun i => j < e i))
    (p := fun i => j + 1 < e i)
  have heq : (univ.filter (fun i => j < e i)).filter (fun i => j + 1 < e i) =
      univ.filter (fun i => j + 1 < e i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    omega
  have heq' : (univ.filter (fun i => j < e i)).filter (fun i => ¬ j + 1 < e i) =
      univ.filter (fun i => e i = j + 1) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [heq, heq'] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold rank
  omega

private lemma sum_less (n a : ℕ) :
    (∑ j ∈ range n, if j < a then 1 else 0) = min n a := by
  rw [← Finset.card_filter]
  have h : (range n).filter (fun j => j < a) = range (min n a) := by
    ext j
    simp
  rw [h, card_range]

private lemma sum_rank {ι : Type} [Fintype ι] (e : ι → ℕ) (n : ℕ) :
    (∑ j ∈ range n, rank e j) = ∑ i, min n (e i) := by
  classical
  simp only [rank, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_less n (e i)

private lemma card_factors_ker {ι : Type} [Fintype ι] (e : ι → ℕ) (n : ℕ) :
    Nat.card (powMonoidHom (p ^ n) :
      Multiplicative (Factors p e) →* Multiplicative (Factors p e)).ker =
        p ^ (∑ j ∈ range n, rank e j) := by
  classical
  let f : (powMonoidHom (p ^ n) :
      Multiplicative (Factors p e) →* Multiplicative (Factors p e)).ker ≃
        ((i : ι) → (nsmulAddMonoidHom (p ^ n) : ZMod (p ^ e i) →+ ZMod (p ^ e i)).ker) :=
    { toFun := fun x i => ⟨x.val.toAdd i, congrFun (congrArg Multiplicative.toAdd x.property) i⟩
      invFun := fun x => ⟨Multiplicative.ofAdd (fun i => (x i).val), funext fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_pi, sum_rank, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => card_cyclic_ker _ _

omit [Fact p.Prime] in
private lemma factors_iso {ι κ : Type} [Fintype ι] [Fintype κ] {e : ι → ℕ} {d : κ → ℕ}
    (he : ∀ i, 0 < e i) (hd : ∀ i, 0 < d i) (k : ℕ) (hz : rank e k = 0)
    (h : ∀ j ≤ k, rank d j = rank e j) :
    Nonempty (Multiplicative (Factors p d) ≃* Multiplicative (Factors p e)) := by
  classical
  have hboundE := (rank_zero_iff e k).mp hz
  have hboundD := (rank_zero_iff d k).mp ((h k le_rfl).trans hz)
  have hcard (a : ℕ) : Nat.card {i // d i = a} = Nat.card {i // e i = a} := by
    by_cases ha : 0 < a ∧ a ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.1.ne'
      rw [← rank_sub_rank, ← rank_sub_rank, h j (by omega), h (j + 1) (by omega)]
    · have : IsEmpty {i // d i = a} := ⟨fun i => ha (i.2 ▸ ⟨hd i, hboundD i⟩)⟩
      have : IsEmpty {i // e i = a} := ⟨fun i => ha (i.2 ▸ ⟨he i, hboundE i⟩)⟩
      simp
  let u (a : ℕ) : {i // d i = a} ≃ {i // e i = a} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard a)
  let f : κ ≃ ι :=
    (Equiv.sigmaFiberEquiv d).symm.trans ((Equiv.sigmaCongrRight u).trans (Equiv.sigmaFiberEquiv e))
  have hf (i : κ) : e (f i) = d i := (u (d i) ⟨i, rfl⟩).2
  let g : Factors p d ≃+ ((i : ι) → ZMod (p ^ d (f.symm i))) :=
    { Equiv.piCongrLeft' (fun i => ZMod (p ^ d i)) f with map_add' := by intros; rfl }
  let g' : ((i : ι) → ZMod (p ^ d (f.symm i))) ≃+ Factors p e :=
    AddEquiv.piCongrRight fun i => by rw [← hf, f.apply_symm_apply]
  exact ⟨AddEquiv.toMultiplicative (g.trans g')⟩

private lemma recognize {G : Type} [CommGroup G]
    {ι : Type} [Fintype ι] {e : ι → ℕ} (he : ∀ i, 0 < e i)
    (f : G ≃* Multiplicative (Factors p e)) (k : ℕ) (hz : rank e k = 0)
    (A : Type) [CommGroup A] [Finite A] :
    (∀ j < k + 1, Nat.card (powMonoidHom (p ^ (j + 1)) : A →* A).ker =
      p ^ (∑ i ∈ range (j + 1), rank e i)) ↔ ∃ P : Sylow p A, Nonempty (P ≃* G) := by
  constructor
  · intro hist
    let P : Sylow p A := Classical.choice inferInstance
    obtain ⟨κ, _, d, hd, ⟨g⟩⟩ := decompose P P.isPGroup'
    have hsum (n : ℕ) (hn : n ≤ k + 1) :
        (∑ i ∈ range n, rank d i) = ∑ i ∈ range n, rank e i := by
      cases n with
      | zero => simp
      | succ j =>
        apply Nat.pow_right_injective (primeP (p := p)).two_le
        change p ^ _ = p ^ _
        rw [← card_factors_ker (p := p) d, ← card_ker_congr g, ← card_sylow_ker P]
        exact hist j (by omega)
    have h (j : ℕ) (hj : j ≤ k) : rank d j = rank e j := by
      have h₁ := hsum j (by omega)
      have h₂ := hsum (j + 1) (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h₁] at h₂
      omega
    obtain ⟨v⟩ := factors_iso (p := p) he hd k hz h
    exact ⟨P, ⟨g.trans (v.trans f.symm)⟩⟩
  · rintro ⟨P, ⟨g⟩⟩ j _
    rw [card_sylow_ker P, card_ker_congr (g.trans f), card_factors_ker]

section Endomorphisms

variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)

private abbrev End (p : ℕ) (e : ι → ℕ) := Factors p e →+ Factors p e

private def gen (j : ι) : Factors p e := Pi.single j 1

omit [Fact p.Prime] in
private lemma nsmul_cyclic (b : ℕ) (x : ZMod (p ^ b)) : p ^ b • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

omit [Fintype ι] [Fact p.Prime] in
private lemma gen_torsion (j : ι) : p ^ e j • gen (p := p) e j = 0 := by
  rw [gen, ← Pi.single_smul, nsmul_cyclic, Pi.single_zero]

private lemma sum_generators (x : Factors p e) :
    (∑ j, (x j).val • gen (p := p) e j) = x := by
  simp only [gen, ← Pi.single_smul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
  exact Finset.univ_sum_single x

private abbrev Entries (p : ℕ) (e : ι → ℕ) :=
  (i j : ι) → (nsmulAddMonoidHom (p ^ e j) : ZMod (p ^ e i) →+ ZMod (p ^ e i)).ker

private def entries (f : End p e) : Entries p e :=
  fun i j => ⟨f (gen e j) i, by
    change (p ^ e j • f (gen e j)) i = 0
    rw [← map_nsmul, gen_torsion, map_zero]
    rfl⟩

private def cyclicHom (n : ℕ) {A : Type} [AddCommGroup A] (a : A) (ha : n • a = 0) :
    ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A a, by simpa using ha⟩

private lemma cyclicHom_one (n : ℕ) {A : Type} [AddCommGroup A] (a : A) (ha : n • a = 0) :
    cyclicHom n a ha 1 = a := by
  rw [← Int.cast_one, cyclicHom, ZMod.lift_coe]
  simp

private def fromEntries (a : Entries p e) : End p e :=
  AddMonoidHom.pi fun i => ∑ j,
    (cyclicHom (p ^ e j) (a i j).val (a i j).property).comp (Pi.evalAddMonoidHom _ j)

omit [Fact p.Prime] in
private lemma fromEntries_gen (a : Entries p e) (i j : ι) :
    fromEntries e a (gen e j) i = (a i j).val := by
  change (∑ l, (cyclicHom (p ^ e l) (a i l).val (a i l).property).comp
    (Pi.evalAddMonoidHom _ l)) (gen e j) = _
  rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_single j]
  · change cyclicHom _ (a i j).val (a i j).property (gen e j j) = _
    rw [gen, Pi.single_eq_same]
    exact cyclicHom_one (p ^ e j) (a i j).val (a i j).property
  · intro l _ hl
    change cyclicHom _ (a i l).val (a i l).property (gen e j l) = 0
    rw [gen, Pi.single_eq_of_ne hl, map_zero]
  · simp

private lemma apply_sum_gen (f : End p e) (x : Factors p e) :
    f x = ∑ j, (x j).val • f (gen e j) := by
  simp_rw [← map_nsmul, ← map_sum, sum_generators]

private def endEquiv : End p e ≃ Entries p e where
  toFun := entries e
  invFun := fromEntries e
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    funext i
    rw [apply_sum_gen e (fromEntries e (entries e f)) x, apply_sum_gen e f x]
    simp only [Finset.sum_apply]
    congr 1
    funext j
    change (x j).val • fromEntries e (entries e f) (gen e j) i = _
    rw [fromEntries_gen]
    rfl
  right_inv a := by
    funext i j
    exact Subtype.ext (fromEntries_gen e a i j)

private lemma card_end :
    Nat.card (End p e) = p ^ (∑ i, ∑ j, min (e j) (e i)) := by
  rw [Nat.card_congr (endEquiv (p := p) e), Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ => card_cyclic_ker _ _

private def reduce (b : ℕ) (hb : 0 < b) : ZMod (p ^ b) →+* ZMod p :=
  ZMod.castHom (by simpa using Nat.pow_dvd_pow p (show 1 ≤ b by omega)) _

private lemma reduce_zero_iff (b : ℕ) (hb : 0 < b) (x : ZMod (p ^ b)) :
    reduce (p := p) b hb x = 0 ↔ ∃ y : ZMod (p ^ b), x = p • y := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    have hn : p ∣ n := (ZMod.natCast_eq_zero_iff _ _).mp (by rwa [map_natCast] at h)
    obtain ⟨m, rfl⟩ := hn
    exact ⟨m, by rw [Nat.cast_mul, nsmul_eq_mul]⟩
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma reduce_torsion {a b : ℕ} (h : a < b) (x : ZMod (p ^ b)) (hx : p ^ a • x = 0) :
    reduce (p := p) b (by omega) x = 0 := by
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
  have hd : p ^ (a+1) ∣ p ^ a * m := (Nat.pow_dvd_pow p (by omega : a+1 ≤ b)).trans hx
  rw [pow_succ] at hd
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (primeP (p := p)).pos _) hd

private def reduceFactors (he : ∀ i, 0 < e i) : Factors p e →+ (ι → ZMod p) :=
  AddMonoidHom.pi fun i => (reduce (e i) (he i)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)

omit [Fintype ι] [DecidableEq ι] in
private lemma reduceFactors_apply (he : ∀ i, 0 < e i) (x : Factors p e) (i : ι) :
    reduceFactors e he x i = reduce (e i) (he i) (x i) := rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma reduceFactors_surjective (he : ∀ i, 0 < e i) :
    Function.Surjective (reduceFactors (p := p) e he) := by
  intro x
  choose y hy using fun i => ZMod.castHom_surjective (show p ∣ p ^ e i from
    by simpa using Nat.pow_dvd_pow p (show 1 ≤ e i from he i)) (x i)
  exact ⟨y, funext hy⟩

private def modMatrix (he : ∀ i, 0 < e i) (f : End p e) : Matrix ι ι (ZMod p) :=
  Matrix.of fun i j => reduce (e i) (he i) (f (gen e j) i)

private lemma reduce_commutes (he : ∀ i, 0 < e i) (f : End p e) (x : Factors p e) :
    reduceFactors e he (f x) = (modMatrix e he f).mulVec (reduceFactors e he x) := by
  ext i
  rw [apply_sum_gen e f x, map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  change reduce (e i) (he i) ((x j).val • f (gen e j) i) =
    reduce (e i) (he i) (f (gen e j) i) * reduce (e j) (he j) (x j)
  have hj : reduce (e j) (he j) (x j) = ((x j).val : ZMod p) := by
    rw [← map_natCast (reduce (e j) (he j)), ZMod.natCast_zmod_val]
  rw [map_nsmul, nsmul_eq_mul, hj, mul_comm]

/-- Every solution modulo $p$ lifts to a solution because a power of $p$ annihilates the group. -/
private lemma surjective_iff_mod (he : ∀ i, 0 < e i) (f : End p e) :
    Function.Surjective f ↔ Function.Surjective (modMatrix e he f).mulVec := by
  constructor
  · intro hf v
    obtain ⟨x, rfl⟩ := reduceFactors_surjective e he v
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨reduceFactors e he y, (reduce_commutes e he f y).symm⟩
  · intro hf
    have step (x : Factors p e) : ∃ y z, x = f y + p • z := by
      obtain ⟨v, hv⟩ := hf (reduceFactors e he x)
      obtain ⟨y, rfl⟩ := reduceFactors_surjective e he v
      rw [← reduce_commutes] at hv
      have hh (i : ι) : reduce (e i) (he i) ((x - f y) i) = 0 := by
        rw [← reduceFactors_apply, map_sub, ← hv, sub_self]
        rfl
      choose z hz using fun i => (reduce_zero_iff (e i) (he i) _).mp (hh i)
      have hh' : x - f y = p • z := funext hz
      exact ⟨y, z, by rw [← hh', add_sub_cancel]⟩
    have lift (n : ℕ) (x : Factors p e) : ∃ y z, x = f y + p ^ n • z := by
      induction n with
      | zero => exact ⟨0, x, by simp⟩
      | succ n ih =>
        obtain ⟨y, z, hz⟩ := ih
        obtain ⟨v, w, hw⟩ := step z
        refine ⟨y + p ^ n • v, w, ?_⟩
        rw [hz, hw, pow_succ', mul_nsmul, nsmul_add, map_add, map_nsmul, add_assoc]
    intro x
    let k := univ.sup e
    obtain ⟨y, z, hz⟩ := lift k x
    have hz' : p ^ k • z = 0 := by
      ext i
      have hi : e i ≤ k := Finset.le_sup (mem_univ i)
      change p ^ k • z i = 0
      rw [show k = e i + (k - e i) by omega, pow_add, mul_nsmul, nsmul_cyclic, nsmul_zero]
    exact ⟨y, by simpa [hz'] using hz.symm⟩

private lemma matrix_surj_iff {M : Matrix ι ι (ZMod p)} :
    Function.Surjective M.mulVec ↔ M.det ≠ 0 := by
  rw [← Finite.injective_iff_surjective]
  refine ⟨fun h hd => ?_, Matrix.mulVec_injective_of_det_ne_zero⟩
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hv (h (hzero.trans (Matrix.mulVec_zero M).symm))

end Endomorphisms

private def eta (p m : ℕ) : ℝ := ∏ i ∈ range m, (1 - 1 / (p : ℝ) ^ (i + 1))

private lemma eta_pos (m : ℕ) : 0 < eta p m := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (primeP (p := p)).one_lt
  refine Finset.prod_pos fun i _ => sub_pos.mpr ?_
  have hi : (1 : ℝ) < (p : ℝ) ^ (i + 1) := one_lt_pow₀ hp (Nat.succ_ne_zero i)
  rw [div_lt_iff₀ (zero_lt_one.trans hi), one_mul]
  exact hi

private lemma card_GL_real (m : ℕ) :
    (Nat.card (GL (Fin m) (ZMod p)) : ℝ) = (p : ℝ) ^ (m * m) * eta p m := by
  classical
  rw [Matrix.card_GL_field, ZMod.card, Nat.cast_prod,
    Fin.prod_univ_eq_prod_range (fun i => ((p ^ m - p ^ i : ℕ) : ℝ))]
  have hp : (0 : ℝ) < p := by exact_mod_cast (primeP (p := p)).pos
  have hterm (i : ℕ) (hi : i ∈ range m) :
      ((p ^ m - p ^ i : ℕ) : ℝ) =
        (p : ℝ) ^ m * (1 - 1 / (p : ℝ) ^ ((m - 1 - i) + 1)) := by
    have him := mem_range.mp hi
    have hpow : (p : ℝ) ^ m = (p : ℝ) ^ i * (p : ℝ) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le him.le]
    rw [Nat.cast_sub (Nat.pow_le_pow_right (primeP (p := p)).pos him.le), Nat.cast_pow,
      Nat.cast_pow, show m - 1 - i + 1 = m - i by omega, hpow]
    field_simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← pow_mul, Finset.prod_range_reflect (fun i => 1 - 1 / (p : ℝ) ^ (i + 1)) m]
  rfl

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)

private def level {k : ℕ} (he : ∀ i, 0 < e i) (hk : ∀ i, e i ≤ k) (i : ι) : Fin k :=
  ⟨e i - 1, by have := he i; have := hk i; omega⟩

private abbrev BlockIndex {k : ℕ} (b : ι → Fin k) (l : Fin k) := {i // b i = l}

omit [DecidableEq ι] in
private lemma block_size {k : ℕ} (he : ∀ i, 0 < e i) (hk : ∀ i, e i ≤ k) (l : Fin k) :
    Nat.card (BlockIndex (level e he hk) l) = rank e l - rank e ((l : ℕ) + 1) := by
  rw [rank_sub_rank]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i => by
    rw [← Fin.val_inj]
    change e i - 1 = (l : ℕ) ↔ e i = (l : ℕ) + 1
    have := he i
    omega)

private abbrev Blocks (p : ℕ) {k : ℕ} (b : ι → Fin k) :=
  (l : Fin k) → Matrix (BlockIndex b l) (BlockIndex b l) (ZMod p)

private def Good {k : ℕ} {b : ι → Fin k} (B : Blocks p b) : Prop :=
  ∀ l, (B l).det ≠ 0

private def diagonal {k : ℕ} (he : ∀ i, 0 < e i) (b : ι → Fin k) : End p e →+ Blocks p b where
  toFun f l := (modMatrix e he f).toSquareBlock b l
  map_zero' := by
    funext l i j
    change reduce (e i) (he i) 0 = 0
    exact map_zero _
  map_add' f g := by
    funext l i j
    change reduce (e i) (he i) (f (gen e j) i + g (gen e j) i) = _
    exact map_add _ _ _

private lemma diagonal_surjective {k : ℕ} (he : ∀ i, 0 < e i) (b : ι → Fin k)
    (hb : ∀ i j, b i = b j → e i = e j) :
    Function.Surjective (diagonal (p := p) e he b) := by
  intro B
  let a : Entries p e := fun i j => if hij : b i = b j then
    ⟨(B (b i) ⟨i, rfl⟩ ⟨j, hij.symm⟩).val, by
      change p ^ e j • ((B (b i) ⟨i, rfl⟩ ⟨j, hij.symm⟩).val : ZMod (p ^ e i)) = 0
      rw [← hb i j hij]
      exact nsmul_cyclic _ _⟩
    else 0
  refine ⟨fromEntries e a, ?_⟩
  funext l i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  subst l
  change reduce (e i) (he i) (fromEntries e a (gen e j) i) = B (b i) ⟨i, rfl⟩ ⟨j, hj⟩
  rw [fromEntries_gen]
  simp only [a, dif_pos hj.symm]
  rw [map_natCast, ZMod.natCast_zmod_val]

omit [Fintype ι] in
private lemma modMatrix_triangular {k : ℕ} (he : ∀ i, 0 < e i) (hk : ∀ i, e i ≤ k)
    (f : End p e) : (modMatrix e he f).BlockTriangular (level e he hk) := by
  intro i j hij
  change e j - 1 < e i - 1 at hij
  change reduce (e i) (he i) (f (gen e j) i) = 0
  exact reduce_torsion (by omega : e j < e i) _ (entries e f i j).property

private lemma bijective_iff_good {k : ℕ} (he : ∀ i, 0 < e i) (hk : ∀ i, e i ≤ k)
    (f : End p e) : Function.Bijective f ↔ Good (diagonal e he (level e he hk) f) := by
  rw [← Finite.surjective_iff_bijective, surjective_iff_mod e he f, matrix_surj_iff,
    (modMatrix_triangular e he hk f).det_fintype, Finset.prod_ne_zero_iff]
  simp [Good, diagonal]

end Blocks

private def fibers {E D : Type} [AddGroup E] [AddGroup D] (d : E →+ D)
    (hs : Function.Surjective d) (S : D → Prop) : {x // S (d x)} ≃ d.ker × {y // S y} := by
  choose g hg using hs
  exact
    { toFun := fun x => (⟨x.val - g (d x.val), by simp [AddMonoidHom.mem_ker, hg]⟩, ⟨d x, x.2⟩)
      invFun := fun y => ⟨y.1.val + g y.2, by
        simpa [hg, AddMonoidHom.mem_ker.mp y.1.property] using y.2.2⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => by
        have h : d (y.1.val + g y.2) = y.2 := by
          simp [hg, AddMonoidHom.mem_ker.mp y.1.property]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext h)
        change y.1.val + g y.2 - g (d (y.1.val + g y.2)) = y.1.val
        rw [h, add_sub_cancel_right] }

private def addAutEquiv (A : Type) [AddCommGroup A] :
    (A ≃+ A) ≃ {f : A →+ A // Function.Bijective f} where
  toFun f := ⟨f.toAddMonoidHom, f.bijective⟩
  invFun f := AddEquiv.ofBijective f.val f.2
  left_inv _ := AddEquiv.ext fun _ => rfl
  right_inv _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)

private lemma card_det {β : Type} [Fintype β] [DecidableEq β] :
    (Nat.card {M : Matrix β β (ZMod p) // M.det ≠ 0} : ℝ) =
      (p : ℝ) ^ (Fintype.card β * Fintype.card β) * eta p (Fintype.card β) := by
  let u := Fintype.equivFin β
  let v : {M : Matrix β β (ZMod p) // M.det ≠ 0} ≃
      {M : Matrix (Fin (Fintype.card β)) (Fin (Fintype.card β)) (ZMod p) // M.det ≠ 0} :=
    Equiv.subtypeEquiv (Matrix.reindex u u) fun M => by rw [Matrix.det_reindex_self]
  rw [Nat.card_congr v]
  let w : {M : Matrix (Fin (Fintype.card β)) (Fin (Fintype.card β)) (ZMod p) // M.det ≠ 0} ≃
      GL (Fin (Fintype.card β)) (ZMod p) :=
    (Equiv.subtypeEquivRight fun M => ((Matrix.isUnit_iff_isUnit_det M).trans
      isUnit_iff_ne_zero).symm).trans Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.symm
  rw [Nat.card_congr w, card_GL_real]

private lemma sum_min_eq_rank_sq {ι : Type} [Fintype ι] (e : ι → ℕ) {k : ℕ}
    (hk : ∀ i, e i ≤ k) :
    (∑ i, ∑ j, min (e j) (e i)) = ∑ n ∈ range k, rank e n * rank e n := by
  classical
  let a (n : ℕ) (i : ι) : ℕ := if n < e i then 1 else 0
  calc
    _ = ∑ i, ∑ j, ∑ n ∈ range k, a n i * a n j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h : min k (min (e j) (e i)) = min (e j) (e i) :=
        min_eq_right ((min_le_left _ _).trans (hk j))
      rw [← h, ← sum_less]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hi : n < e i <;> by_cases hj : n < e j <;> simp [a, hi, hj]
    _ = _ := by
      simp only [rank, Finset.card_filter]
      change _ = ∑ n ∈ range k, (∑ i, a n i) * (∑ j, a n j)
      simp_rw [Finset.sum_mul, Finset.mul_sum,
        Finset.sum_comm (s := range k) (t := (univ : Finset ι))]

omit [Fact p.Prime] in
private lemma card_blocks {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℕ) {k : ℕ}
    (he : ∀ i, 0 < e i) (hk : ∀ i, e i ≤ k) :
    (Nat.card (Blocks p (level e he hk)) : ℝ) =
      ∏ j ∈ range k, (p : ℝ) ^ ((rank e j - rank e (j + 1)) * (rank e j - rank e (j + 1))) := by
  rw [Nat.card_pi, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  change (Nat.card (BlockIndex (level e he hk) j → BlockIndex (level e he hk) j → ZMod p) : ℝ) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, ← pow_mul, block_size, Nat.cast_pow]

private lemma card_good {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℕ) {k : ℕ}
    (he : ∀ i, 0 < e i) (hk : ∀ i, e i ≤ k) :
    (Nat.card {B : Blocks p (level e he hk) // Good B} : ℝ) =
      (∏ j ∈ range k, (p : ℝ) ^ ((rank e j - rank e (j + 1)) * (rank e j - rank e (j + 1)))) *
        ∏ j ∈ range k, eta p (rank e j - rank e (j + 1)) := by
  change (Nat.card {B : Blocks p (level e he hk) // ∀ l, (B l).det ≠ 0} : ℝ) = _
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (β := fun l =>
      Matrix (BlockIndex (level e he hk) l) (BlockIndex (level e he hk) l) (ZMod p))
      (p := fun _ M => M.det ≠ 0)), Nat.card_pi, Nat.cast_prod, ← Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [card_det, ← Nat.card_eq_fintype_card, block_size]

/-- Every diagonal block has equally many lifts. Selecting its invertible matrices
therefore multiplies the endomorphism count by the product of the block proportions. -/
private lemma card_aut {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → ℕ) {k : ℕ}
    (he : ∀ i, 0 < e i) (hk : ∀ i, e i ≤ k) :
    (Nat.card (Factors p e ≃+ Factors p e) : ℝ) =
      (p : ℝ) ^ (∑ j ∈ range k, rank e j * rank e j) *
        ∏ j ∈ range k, eta p (rank e j - rank e (j + 1)) := by
  let b := level e he hk
  let d := diagonal (p := p) e he b
  have hd : Function.Surjective d := by
    apply diagonal_surjective
    intro i j h
    have hh := congrArg Fin.val h
    change e i - 1 = e j - 1 at hh
    have hi := he i
    have hj := he j
    omega
  have hEnd : Nat.card (End p e) = Nat.card d.ker * Nat.card (Blocks p b) := by
    rw [← d.ker.card_mul_index, AddSubgroup.index_ker, d.range_eq_top_of_surjective hd,
      AddSubgroup.card_top]
  have hAut : Nat.card (Factors p e ≃+ Factors p e) =
      Nat.card d.ker * Nat.card {B : Blocks p b // Good B} := by
    rw [Nat.card_congr (addAutEquiv _),
      Nat.card_congr (Equiv.subtypeEquivRight (bijective_iff_good e he hk)),
      Nat.card_congr (fibers d hd Good), Nat.card_prod]
  have hNat : Nat.card (Factors p e ≃+ Factors p e) * Nat.card (Blocks p b) =
      Nat.card (End p e) * Nat.card {B : Blocks p b // Good B} := by
    rw [hAut, hEnd]
    ac_rfl
  have hReal : (Nat.card (Factors p e ≃+ Factors p e) : ℝ) * (Nat.card (Blocks p b) : ℝ) =
      (Nat.card (End p e) : ℝ) * (Nat.card {B : Blocks p b // Good B} : ℝ) := by
    exact_mod_cast hNat
  dsimp only [b] at hReal
  rw [card_blocks e he hk, card_good e he hk, card_end, Nat.cast_pow, sum_min_eq_rank_sq e hk]
    at hReal
  let D := ∏ j ∈ range k, (p : ℝ) ^ ((rank e j - rank e (j + 1)) * (rank e j - rank e (j + 1)))
  have hp : (0 : ℝ) < p := by exact_mod_cast (primeP (p := p)).pos
  have hD : 0 < D := Finset.prod_pos fun _ _ => pow_pos hp _
  apply mul_right_cancel₀ hD.ne'
  change (Nat.card _ : ℝ) * D = _ * (D * _) at hReal
  rw [mul_comm D _, ← mul_assoc] at hReal
  exact hReal

private lemma path (h : ℕ → ℕ) (k : ℕ) (hz : h k = 0) :
    (1 / ((p : ℝ) ^ (h 0 * h 0) * (eta p (h 0)) ^ 2)) *
      (∏ j ∈ range k, (eta p (h j)) ^ 2 /
        ((p : ℝ) ^ (h (j + 1) * h (j + 1)) * (eta p (h (j + 1))) ^ 2 * eta p (h j - h (j + 1)))) =
      1 / ((p : ℝ) ^ (∑ j ∈ range k, h j * h j) * ∏ j ∈ range k, eta p (h j - h (j + 1))) := by
  let U (n : ℕ) : ℝ := (p : ℝ) ^ (h n * h n)
  let V (n : ℕ) : ℝ := (eta p (h n)) ^ 2
  let W (n : ℕ) : ℝ := eta p (h n - h (n + 1))
  have step (n : ℕ) :
      1 / (U 0 * V 0) * (∏ j ∈ range n, V j / (U (j + 1) * V (j + 1) * W j)) =
        1 / (((∏ j ∈ range n, U j) * U n * V n) * ∏ j ∈ range n, W j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, Finset.prod_range_succ (f := U),
        Finset.prod_range_succ (f := W)]
      have hv : V n ≠ 0 := (pow_pos (eta_pos (h n)) _).ne'
      field_simp [hv]
  have hu : U k = 1 := by simp [U, hz]
  have hv : V k = 1 := by simp [V, hz, eta]
  simpa only [hu, hv, mul_one, U, V, W, Finset.prod_pow_eq_pow_sum] using step k

end

end OMA.CohenLenstraH3

open OMA.CohenLenstraH3 in
theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H3 := by
  classical
  intro p _ _ G _ _ hg
  obtain ⟨ι, _, e, he, ⟨f⟩⟩ := decompose G hg
  let k := Finset.univ.sup e
  have hk (i : ι) : e i ≤ k := Finset.le_sup (Finset.mem_univ _)
  have hz : rank e k = 0 := (rank_zero_iff e k).mpr hk
  refine ⟨rank e, k, rank_antitone e, hz, recognize he f k hz, ?_⟩
  have hcard := card_aut (p := p) e he hk
  have ha : Nat.card (G ≃* G) = Nat.card (Factors p e ≃+ Factors p e) :=
    Nat.card_congr ((MulAut.congr f).toEquiv.trans AddEquiv.toMultiplicative.symm)
  rw [← ha] at hcard
  dsimp only
  rw [hcard]
  exact path (rank e) k hz

