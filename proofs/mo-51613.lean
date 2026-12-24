import OMAStatements.S_mo_51613

-- Problem: mo-51613
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace SliceProof
open OMA.S_mo_51613 LinearMap

variable {K : Type} [Field K] {n m : ℕ}

lemma adBracket (A B : Matrix (Fin n) (Fin n) K) :
    adSLn A * adSLn B - adSLn B * adSLn A = adSLn (A * B - B * A) := by
  ext X : 2
  simp [adSLn]
  noncomm_ring

lemma adScalar (c : K) (A : Matrix (Fin n) (Fin n) K) : adSLn (c • A) = c • adSLn A := by
  ext X : 2
  simp [adSLn, smul_sub]

variable (b : Fin n → Fin m) {X Y : Matrix (Fin n) (Fin n) K}

lemma pn (hx : isParabolic b X) (hy : isNilradical b Y) : isNilradical b (X * Y) := fun i j hij =>
  Matrix.mul_apply.trans <| Finset.sum_eq_zero fun k _ => mul_eq_zero.2 <|
    (lt_or_ge (b k) (b i)).imp (hx i k) fun h => hy k j (hij.trans h)

lemma np (hx : isNilradical b X) (hy : isParabolic b Y) : isNilradical b (X * Y) := fun i j hij =>
  Matrix.mul_apply.trans <| Finset.sum_eq_zero fun k _ => mul_eq_zero.2 <|
    (le_or_gt (b k) (b i)).imp (hx i k) fun h => hy k j (hij.trans_lt h)

lemma orthogonal (hn : (n : K) ≠ 0) (hx : isSLn X) :
    (∀ Y, isSLn Y → isParabolic b Y → Matrix.trace (X * Y) = 0) ↔ isNilradical b X := by
  refine ⟨fun ho i j hij => ?_, fun h Y _ hy => Finset.sum_eq_zero fun i _ => np b h hy i i le_rfl⟩
  have := ho (Matrix.single j i 1 - ((Matrix.single j i (1 : K)).trace / n) • 1)
    (by simp [isSLn, div_mul_cancel₀ _ hn])
    ((Matrix.blockTriangular_single hij (1 : K)).sub fun u v h => by
      simp [Matrix.one_apply_ne (ne_of_apply_ne b h.ne')])
  simpa [mul_sub, Matrix.trace_mul_single, show X.trace = 0 from hx] using this

lemma adMul (g h : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    adGL (g * h) X = adGL g (adGL h X) := by
  simp only [adGL, Units.val_mul, mul_assoc]
  rfl

lemma adInv (g : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    adGL g (adGL g⁻¹ X) = X := by
  rw [← adMul, mul_inv_cancel]
  simp [adGL]

lemma adPair (g : Matrix.GeneralLinearGroup (Fin n) K) (X Y : Matrix (Fin n) (Fin n) K) :
    (X * adGL g Y).trace = (adGL g⁻¹ X * Y).trace := by
  show (X * (g.1 * Y * g.2)).trace = (g.2 * X * g.1 * Y).trace
  rw [← mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

lemma adOrthogonal (hn : (n : K) ≠ 0) (g : Matrix.GeneralLinearGroup (Fin n) K)
    (hx : isSLn X) :
    (∀ Y, isSLn Y → isParabolic b Y → Matrix.trace (X * adGL g Y) = 0) ↔
      ∃ y, isSLn y ∧ isNilradical b y ∧ X = adGL g y := by
  have ht : isSLn (adGL g⁻¹ X) := (Matrix.trace_units_conj _ _).trans hx
  simp_rw [adPair]
  rw [orthogonal b hn ht]
  exact ⟨fun h => ⟨_, ht, h, (adInv g X).symm⟩, fun ⟨y, _, hy, e⟩ => by
    rw [e]; convert hy; simpa using adInv g⁻¹ y⟩

lemma cosets (g h : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K)
    (hh : ∀ Y, isParabolic b (adGL h Y) ↔ isParabolic b Y) :
    (∀ Y, isSLn Y → isParabolic b Y → Matrix.trace (X * adGL (g * h) Y) = 0) ↔
      (∀ Y, isSLn Y → isParabolic b Y → Matrix.trace (X * adGL g Y) = 0) := by
  simp_rw [adMul]
  refine ⟨fun ho Y hs hp => ?_, fun ho Y hs hp =>
    ho _ ((Matrix.trace_units_conj _ _).trans hs) ((hh _).2 hp)⟩
  rw [← adInv h Y]
  exact ho (adGL h⁻¹ Y) ((Matrix.trace_units_conj _ _).trans hs) ((hh _).1 (by rwa [adInv]))

def diagH : slSub 2 K := ⟨!![1, 0; 0, -1], by simp [slSub]⟩

def upE : slSub 2 K := ⟨regE2 K, by simp [slSub, regE2, Matrix.trace_fin_two]⟩

def downF : slSub 2 K := ⟨regF2 K, by simp [slSub, regF2, Matrix.trace_fin_two]⟩

def entry (i j : Fin 2) : slSub 2 K →ₗ[K] K where
  toFun X := X.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma diagRel (X : slSub 2 K) : X.val 1 1 = -X.val 0 0 :=
  eq_neg_of_add_eq_zero_right (by simpa [slSub, Matrix.trace_fin_two] using X.2)

lemma traceTwo (T : Module.End K (slSub 2 K)) :
    trace K _ T = (T diagH).val 0 0 + (T upE).val 0 1 + (T downF).val 1 0 := by
  have ht : T = (entry 0 0).smulRight (T diagH) + (entry 0 1).smulRight (T upE) +
      (entry 1 0).smulRight (T downF) := by
    ext X : 1
    have : X = X.val 0 0 • diagH + X.val 0 1 • upE + X.val 1 0 • downF := by
      ext i j
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.add_apply, Matrix.smul_apply]
      fin_cases i <;> fin_cases j <;> simp [diagH, upE, downF, regE2, regF2, diagRel X]
    rw [congrArg T this]
    simp only [map_add, map_smul]
    rfl
  nth_rw 1 [ht]
  simp
  rfl

lemma killing (X Y : slSub 2 K) : killingSL2 K X Y = 4 * Matrix.trace (X.val * Y.val) := by
  rw [killingSL2, traceTwo]
  simp [adSLn, diagH, upE, downF, regE2, regF2, Matrix.trace, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two, diagRel X, diagRel Y]
  ring

lemma fiber (h2 : (2 : K) ≠ 0) (L : Submodule K (Fin 2 → K))
    (X : Matrix (Fin 2) (Fin 2) K) :
    (Module.finrank K L = 1 ∧ isSLn X ∧ (∀ v, X.mulVec v ∈ L) ∧
      (∀ v ∈ L, X.mulVec v = 0) ∧
      regF2 K * (X - regE2 K) - (X - regE2 K) * regF2 K = 0) ↔
    (L = Submodule.span K ({![(1 : K), 0]} : Set (Fin 2 → K)) ∧ X = regE2 K) := by
  have hr := finrank_span_singleton (K := K) (v := ![(1 : K), 0]) (by simp)
  constructor
  · rintro ⟨hd, ht, hi, hz, hc⟩
    have a := congrFun₂ hc 1 0
    have b := congrFun₂ hc 1 1
    simp [regE2, regF2, Matrix.mul_apply, sub_eq_zero] at a b
    simp [isSLn, Matrix.trace_fin_two, a, ← two_mul, h2] at ht
    have mem : ![(1 : K), 0] ∈ L := by
      convert hi ![0, 1] using 1
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, ht]
    have c := congrFun (hz _ mem) 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at c
    refine ⟨(Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 mem)
      (hr.trans hd.symm)).symm, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regE2, a, b, c, ht]
  · rintro ⟨rfl, rfl⟩
    refine ⟨hr, (upE (K := K)).2, fun v => Submodule.mem_span_singleton.2 ⟨v 1, ?_⟩,
      fun v hv => ?_, by simp⟩
    on_goal 2 => obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
    all_goals (funext i; fin_cases i <;> simp [regE2, Matrix.mulVec, dotProduct])

variable {V : Type} [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {h e f : Module.End K V}

lemma commutePow (he : h * e - e * h = (2 : K) • e) (n : ℕ) :
    h * e ^ n = e ^ n * h + (2 * (n : K)) • e ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc,
      sub_eq_iff_eq_add.mp he, mul_add, mul_smul_comm, mul_assoc]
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

lemma nilE (he : h * e - e * h = (2 : K) • e) : IsNilpotent e := by
  by_contra hn
  apply Set.infinite_range_of_injective (f := fun n : ℕ => (2 : K) * n) (by intro i j; simp)
  apply (Module.End.finite_hasEigenvalue (mulLeft K h - mulRight K h)).subset
  rintro _ ⟨n, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := e ^ n)
    ⟨Module.End.mem_eigenspace_iff.2 (by simp [commutePow he]), fun hz => hn ⟨n, hz⟩⟩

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
      zero_add, map_sub, map_smul] at te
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
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hs
  have stable : ∀ x ∈ S, h x ∈ S := by
    rintro _ ⟨⟨y, rfl⟩, hx⟩
    exact ⟨⟨(2 : K) • y + h y, by simpa using (LinearMap.congr_fun (sub_eq_iff_eq_add.mp he) y).symm⟩,
      by simpa [mem_ker.1 hx] using LinearMap.congr_fun hf (e y)⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (h.restrict stable)
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hx0 : x.val ≠ 0 := fun hh => hx.2 (Subtype.ext hh)
  have hμx : h x.val = μ • x.val := congrArg Subtype.val hx.apply_eq_smul
  obtain ⟨m, rfl⟩ := lowest ef he hx0 x.property.2 hμx
  obtain ⟨N, hN⟩ := nilE he
  obtain ⟨y, hy⟩ := liftThrough ef he x.property.1 x.property.2 hμx N
  exact hx0 (by rw [← hy, pow_succ, hN, zero_mul]; rfl)

lemma complementary [IsAlgClosed K]
    (ef : e * f - f * e = h) (he : h * e - e * h = (2 : K) • e)
    (hf : h * f - f * h = -((2 : K) • f)) :
    IsCompl (range e) (ker f) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 (transverse ef he hf)
  have := Submodule.finrank_add_finrank_le_of_disjoint (transverse (h := -h) (e := f) (f := e)
    (by rw [← ef, neg_sub]) (by rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub, hf, neg_neg])
    (by rw [neg_mul, mul_neg, neg_sub_neg, ← neg_sub, he]))
  have := e.finrank_range_add_finrank_ker
  have := f.finrank_range_add_finrank_ker
  omega

end SliceProof

open SliceProof OMA.S_mo_51613 in
theorem OMA.solution : type_of% @OMA.S_mo_51613.main := by
  refine ⟨fun n m K _ b hn => ⟨fun X Y hx hy =>
      (Matrix.BlockTriangular.mul hx hy).sub (Matrix.BlockTriangular.mul hy hx),
    fun X Y hx hy i j hij => by rw [Matrix.sub_apply, pn b hx hy i j hij, np b hy hx i j hij, sub_self],
    fun _ => orthogonal b hn, fun g _ => adOrthogonal b hn g, cosets b⟩,
    fun R L _ _ _ => by simp [show ¬IsSl2Triple (0 : L) 0 0 from fun h => h.1 rfl],
    fun K _ => ⟨killing, ?_, ?_⟩, fun K V _ _ _ _ _ _ _ _ _ => complementary,
    fun n K _ _ _ h e f ef he hf => complementary (h := adSLn h) (by rw [adBracket, ef])
      (by rw [adBracket, he, adScalar]) (by rw [adBracket, hf, ← neg_smul, adScalar]; exact neg_smul (2 : K) (adSLn f)),
    fun K _ => fiber⟩ <;> intro h X Y <;> simp [killing, show (4 : K) = 2 * 2 by ring, h]
