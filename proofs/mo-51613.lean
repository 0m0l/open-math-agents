import OMAStatements.S_mo_51613

-- Problem: mo-51613
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_51613
open LinearMap
namespace SliceProof

section Representation

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {h e f : Module.End K V}

lemma commutePow (he : h * e - e * h = (2 : K) • e) (n : ℕ) :
    h * e ^ n = e ^ n * h + (2 * (n : K)) • e ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc,
      (sub_eq_iff_eq_add.mp he), mul_add, mul_smul_comm, mul_assoc]
    push_cast
    module

lemma raisePow (ef : e * f - f * e = h) (he : h * e - e * h = (2 : K) • e) (n : ℕ) :
    e ^ (n+1) * f = f * e ^ (n+1) + ((n : K)+1) • (h * e ^ n)
      - (((n : K)+1)*n) • e ^ n := by
  induction n with
  | zero => simp [sub_eq_iff_eq_add.mp ef, add_comm]
  | succ n ih =>
    rw [pow_succ e (n+1), mul_assoc, sub_eq_iff_eq_add.mp ef, mul_add,
      ← mul_assoc, ih,
      sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, ← pow_succ e n,
      commutePow he (n+1)]
    push_cast
    module

lemma nilE [FiniteDimensional K V] (he : h * e - e * h = (2 : K) • e) : IsNilpotent e := by
  let a : Module.End K (Module.End K V) := LinearMap.mulLeft K h - LinearMap.mulRight K h
  by_contra hn
  have hi : Set.Infinite (Set.range (fun n : ℕ => (2 : K) * n)) :=
    Set.infinite_range_of_injective (by intro i j; simp)
  apply hi
  apply a.finite_hasEigenvalue.subset
  rintro _ ⟨n, rfl⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := e ^ n)
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨by change h * e ^ n - e ^ n * h = _; rw [commutePow he, add_sub_cancel_left],
    fun hz => hn ⟨n,hz⟩⟩

variable [FiniteDimensional K V]

lemma lowest (ef : e * f - f * e = h) (he : h * e - e * h = (2 : K) • e)
    {x : V} (hx : x ≠ 0) (fx : f x = 0) {μ : K} (hxμ : h x = μ • x) :
    ∃ m : ℕ, μ = -(m : K) := by
  obtain ⟨N, hN⟩ := nilE he
  obtain ⟨m, hm, hm'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (e ^ n) x = 0) (by simpa using hx) ⟨N, by rw [hN]; rfl⟩
  have t := LinearMap.congr_fun (raisePow ef he m) x
  rw [commutePow he] at t
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, fx, map_zero,
    hm', hxμ, map_smul, zero_add] at t
  have hzero : (((m : K) + 1) * (μ + m)) • ((e ^ m) x) = 0 := by
    rw [t]
    module
  refine ⟨m, ?_⟩
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
    ((smul_eq_zero_iff_left hm).mp hzero)).resolve_left (Nat.cast_add_one_ne_zero m))

lemma liftThrough (ef : e * f - f * e = h) (he : h * e - e * h = (2 : K) • e)
    {x : V} (hx : x ∈ range e) (fx : f x = 0) {m : ℕ} (hxμ : h x = -(m : K) • x)
    (n : ℕ) : x ∈ range (e ^ (n+1)) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    have t := LinearMap.congr_fun (raisePow ef he n) y
    have te := congrArg e t
    have hy' : e ((e ^ n) y) = x := by rw [← Module.End.mul_apply, ← pow_succ', hy]
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, hy, fx,
      map_zero, zero_add, map_sub, map_smul] at te
    have eh : e (h ((e ^ n) y)) = h x - (2 : K) • x := by
      have ht := LinearMap.congr_fun he ((e ^ n) y)
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hy'] at ht
      rw [← ht, sub_sub_cancel]
    let c : K := -(((n : K)+1) * ((m : K)+n+2))
    have hc : c ≠ 0 := by
      unfold c
      exact neg_ne_zero.mpr (mul_ne_zero (Nat.cast_add_one_ne_zero n)
        (by exact_mod_cast (by omega : m+n+2 ≠ 0)))
    have eq : (e ^ (n+1+1)) (f y) = c • x := by
      rw [pow_succ' e (n+1), Module.End.mul_apply, te, eh, hxμ, hy']
      unfold c
      module
    exact ⟨c⁻¹ • f y, by rw [map_smul, eq, inv_smul_smul₀ hc]⟩

lemma transverse [IsAlgClosed K]
    (ef : e * f - f * e = h) (he : h * e - e * h = (2 : K) • e)
    (hf : h * f - f * h = -((2 : K) • f)) :
    Disjoint (range e) (ker f) := by
  rw [disjoint_iff]
  let S := range e ⊓ ker f
  by_contra hs
  haveI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hs
  have stable : ∀ x ∈ S, h x ∈ S := by
    rintro x ⟨⟨y, rfl⟩, hx⟩
    constructor
    · refine ⟨(2 : K) • y + h y, ?_⟩
      have t := LinearMap.congr_fun (sub_eq_iff_eq_add.mp he) y
      simpa [map_add, map_smul] using t.symm
    · change f (e y) = 0 at hx
      change f (h (e y)) = 0
      have t := LinearMap.congr_fun hf (e y)
      simpa [hx] using t
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (h.restrict stable)
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hx0 : x.val ≠ 0 := fun hh => hx.2 (Subtype.ext hh)
  have hμx : h x.val = μ • x.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx.1)
  obtain ⟨m, rfl⟩ := lowest ef he hx0 x.property.2 hμx
  obtain ⟨N, hN⟩ := nilE he
  obtain ⟨y, hy⟩ := liftThrough ef he x.property.1 x.property.2 hμx N
  exact hx0 (by rw [← hy, pow_succ, hN, zero_mul]; rfl)

lemma complementary [IsAlgClosed K]
    (ef : e * f - f * e = h) (he : h * e - e * h = (2 : K) • e)
    (hf : h * f - f * h = -((2 : K) • f)) :
    IsCompl (range e) (ker f) := by
  have hd := transverse ef he hf
  have hd' := transverse (h := -h) (e := f) (f := e)
    (by rw [← ef, neg_sub]) (by rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub, hf, neg_neg])
    (by rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub, he])
  refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ ?_ hd)⟩
  have := Submodule.finrank_add_finrank_le_of_disjoint hd'
  have de := e.finrank_range_add_finrank_ker
  have df := f.finrank_range_add_finrank_ker
  omega

end Representation

section Matrices
variable {K : Type} [Field K] {n m : ℕ}

lemma adBracket (A B : Matrix (Fin n) (Fin n) K) :
    adSLn A * adSLn B - adSLn B * adSLn A = adSLn (A * B - B * A) := by
  ext X : 1
  apply Subtype.ext
  change A * (B * X.val - X.val * B) - (B * X.val - X.val * B) * A -
    (B * (A * X.val - X.val * A) - (A * X.val - X.val * A) * B) =
    (A * B - B * A) * X.val - X.val * (A * B - B * A)
  noncomm_ring

lemma adScalar (c : K) (A : Matrix (Fin n) (Fin n) K) : adSLn (c • A) = c • adSLn A := by
  ext X : 1
  apply Subtype.ext
  change (c • A) * X.val - X.val * (c • A) = c • (A * X.val - X.val * A)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

variable (b : Fin n → Fin m) {X Y : Matrix (Fin n) (Fin n) K}

lemma pp (hx : isParabolic b X) (hy : isParabolic b Y) : isParabolic b (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge (b k) (b i) with hk | hk
  · rw [hx i k hk, zero_mul]
  · rw [hy k j (hij.trans_le hk), mul_zero]

lemma pn (hx : isParabolic b X) (hy : isNilradical b Y) : isNilradical b (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge (b k) (b i) with hk | hk
  · rw [hx i k hk, zero_mul]
  · rw [hy k j (hij.trans hk), mul_zero]

lemma np (hx : isNilradical b X) (hy : isParabolic b Y) : isNilradical b (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases le_or_gt (b k) (b i) with hk | hk
  · rw [hx i k hk, zero_mul]
  · rw [hy k j (hij.trans_lt hk), mul_zero]

lemma orthogonal (hn : (n : K) ≠ 0) (hx : isSLn X) :
    (∀ Y, isSLn Y → isParabolic b Y → Matrix.trace (X * Y) = 0) ↔ isNilradical b X := by
  constructor
  · intro ho i j hij
    let A := Matrix.single j i (1 : K)
    let c := A.trace / (n : K)
    have hs : isSLn (A - c • (1 : Matrix (Fin n) (Fin n) K)) := by
      simp [isSLn, Matrix.trace_smul, c, div_mul_cancel₀ _ hn]
    have hp : isParabolic b (A - c • (1 : Matrix (Fin n) (Fin n) K)) := by
      intro u v huv
      have huv' : u ≠ v := fun h => by subst v; exact lt_irrefl _ huv
      have hji : ¬ (j = u ∧ i = v) := by
        rintro ⟨rfl, rfl⟩
        exact (not_lt.mpr hij) huv
      simp [A, Matrix.single_apply, hji, Matrix.one_apply, huv']
    have hh := ho _ hs hp
    unfold isSLn at hx
    rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul, hx,
      smul_zero, sub_zero, Matrix.trace_mul_comm] at hh
    simpa [A, Matrix.trace_single_mul] using hh
  · intro h Y _ hy
    apply Finset.sum_eq_zero
    exact fun i _ => np b h hy i i le_rfl

lemma adMul (g h : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    adGL (g * h) X = adGL g (adGL h X) := by
  change g.val * h.val * X * (h.inv * g.inv) = g.val * (h.val * X * h.inv) * g.inv
  simp only [mul_assoc]

lemma adInv (g : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    adGL g (adGL g⁻¹ X) = X := by
  rw [← adMul, mul_inv_cancel]
  change 1 * X * 1 = X
  simp

lemma adTrace (g : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    (adGL g X).trace = X.trace := Matrix.trace_units_conj g X

lemma adPair (g : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    (X * adGL g Y).trace = (adGL g⁻¹ X * Y).trace := by
  change (X * (g.val * Y * g.inv)).trace = (g.inv * X * g.val * Y).trace
  rw [← mul_assoc, Matrix.trace_mul_comm _ g.inv]
  simp only [mul_assoc]

lemma adOrthogonal (hn : (n : K) ≠ 0) (g : Matrix.GeneralLinearGroup (Fin n) K)
    (hx : isSLn X) :
    (∀ Y, isSLn Y → isParabolic b Y → Matrix.trace (X * adGL g Y) = 0) ↔
      ∃ y, isSLn y ∧ isNilradical b y ∧ X = adGL g y := by
  have ht : isSLn (adGL g⁻¹ X) := (adTrace _ _).trans hx
  simp_rw [adPair]
  rw [orthogonal b hn ht]
  constructor
  · exact fun h => ⟨_, ht, h, (adInv g X).symm⟩
  · rintro ⟨y, _, hy, rfl⟩
    have h := adInv g⁻¹ y
    rw [inv_inv] at h
    rwa [h]

lemma cosets (g h : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K)
    (hh : ∀ Y, isParabolic b (adGL h Y) ↔ isParabolic b Y) :
    (∀ Y, isSLn Y → isParabolic b Y → Matrix.trace (X * adGL (g * h) Y) = 0) ↔
      (∀ Y, isSLn Y → isParabolic b Y → Matrix.trace (X * adGL g Y) = 0) := by
  simp_rw [adMul]
  constructor
  · intro ho Y hs hp
    have t := ho (adGL h⁻¹ Y) ((adTrace _ _).trans hs)
      ((hh _).mp (by rwa [adInv]))
    rwa [adInv] at t
  · exact fun ho Y hs hp => ho _ ((adTrace _ _).trans hs) ((hh _).mpr hp)

end Matrices

section Two
variable {K : Type} [Field K]

def diagH (K : Type) [Field K] : slSub 2 K :=
  ⟨!![1, 0; 0, -1], by
    change Matrix.trace !![(1 : K), 0; 0, -1] = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

def upE (K : Type) [Field K] : slSub 2 K :=
  ⟨regE2 K, by
    change (regE2 K).trace = 0
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [regE2]⟩

def downF (K : Type) [Field K] : slSub 2 K :=
  ⟨regF2 K, by
    change (regF2 K).trace = 0
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [regF2]⟩

def entry (i j : Fin 2) : slSub 2 K →ₗ[K] K where
  toFun X := X.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma diagRel (X : slSub 2 K) : X.val 1 1 = -X.val 0 0 := by
  have t : X.val.trace = 0 := X.property
  simp [Matrix.trace, Fin.sum_univ_two] at t
  exact eq_neg_of_add_eq_zero_right t

lemma traceTwo (T : Module.End K (slSub 2 K)) :
    LinearMap.trace K _ T = (T (diagH K)).val 0 0 + (T (upE K)).val 0 1 +
      (T (downF K)).val 1 0 := by
  have dec (X : slSub 2 K) :
      X = X.val 0 0 • diagH K + X.val 0 1 • upE K + X.val 1 0 • downF K := by
    apply Subtype.ext
    ext i j
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.add_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [diagH, upE, downF, regE2, regF2, diagRel X]
  have ht : T = (entry 0 0).smulRight (T (diagH K)) +
      (entry 0 1).smulRight (T (upE K)) + (entry 1 0).smulRight (T (downF K)) := by
    apply LinearMap.ext
    intro X
    conv => lhs; rw [dec X, map_add, map_add, map_smul, map_smul, map_smul]
    rfl
  conv => lhs; rw [ht, map_add, map_add, trace_smulRight, trace_smulRight, trace_smulRight]
  rfl

lemma killing (X Y : slSub 2 K) : killingSL2 K X Y = 4 * Matrix.trace (X.val * Y.val) := by
  unfold killingSL2
  rw [traceTwo]
  simp [adSLn, diagH, upE, downF, regE2, regF2, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, diagRel X, diagRel Y]
  ring

lemma regAct (v : Fin 2 → K) : (regE2 K).mulVec v = ![v 1, 0] := by
  funext i
  fin_cases i <;> simp [regE2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma fiber (h2 : (2 : K) ≠ 0) (L : Submodule K (Fin 2 → K))
    (X : Matrix (Fin 2) (Fin 2) K) :
    (Module.finrank K L = 1 ∧ isSLn X ∧ (∀ v, X.mulVec v ∈ L) ∧
      (∀ v ∈ L, X.mulVec v = 0) ∧
      regF2 K * (X - regE2 K) - (X - regE2 K) * regF2 K = 0) ↔
    (L = Submodule.span K ({![(1 : K), 0]} : Set (Fin 2 → K)) ∧ X = regE2 K) := by
  have hn : ![(1 : K), 0] ≠ (0 : Fin 2 → K) := by
    intro h
    simpa using congrFun h 0
  have hr := finrank_span_singleton (K := K) hn
  constructor
  · rintro ⟨hd, ht, hi, hz, hc⟩
    have a := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 0) hc
    have b := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 1 1) hc
    simp [regE2, regF2, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_zero] at a b
    simp [isSLn, Matrix.trace, Fin.sum_univ_two, a, ← two_mul] at ht
    have d := ht.resolve_left h2
    have mem : ![(1 : K), 0] ∈ L := by
      have eq : X.mulVec ![0, 1] = ![1, 0] := by
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, d]
      rw [← eq]
      exact hi _
    have c := congrFun (hz _ mem) 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at c
    refine ⟨(Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem))
      (hr.trans hd.symm)).symm, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regE2, a, b, c, d]
  · rintro ⟨rfl, rfl⟩
    refine ⟨hr, (upE K).property, ?_, ?_, by simp⟩
    · intro v
      rw [regAct, Submodule.mem_span_singleton]
      refine ⟨v 1, ?_⟩
      funext i
      fin_cases i <;> simp
    · intro v hv
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [regAct]
      funext i
      fin_cases i <;> simp

end Two

end SliceProof

open SliceProof

theorem OMA.solution : type_of% @OMA.S_mo_51613.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m K _ b hn
    refine ⟨?_, ?_, fun _ hx => orthogonal b hn hx, fun g _ hx => adOrthogonal b hn g hx,
      cosets b⟩
    · intro X Y hx hy i j hij
      rw [Matrix.sub_apply, pp b hx hy i j hij, pp b hy hx i j hij, sub_self]
    · intro X Y hx hy i j hij
      rw [Matrix.sub_apply, pn b hx hy i j hij, np b hy hx i j hij, sub_self]
  · intro R L _ _ _
    simp [show ¬ IsSl2Triple (0 : L) 0 0 from fun h => h.h_ne_zero rfl]
  · intro K _
    refine ⟨killing, ?_, ?_⟩
    · intro h X Y
      rw [killing, show (4 : K) = 2 * 2 by ring, mul_eq_zero, or_iff_right (mul_ne_zero h h)]
    · intro h X Y
      rw [killing, show (4 : K) = 2 * 2 by ring, h, zero_mul, zero_mul]
  · intro K V _ _ _ _ _ _ h e f ef he hf
    exact complementary ef he hf
  · intro n K _ _ _ h e f ef he hf
    apply complementary (h := adSLn h)
    · rw [adBracket, ef]
    · rw [adBracket, he, adScalar]
    · rw [adBracket, hf, ← neg_smul, adScalar]
      exact neg_smul (2 : K) (adSLn f)
  · intro K _ h
    exact fiber h
