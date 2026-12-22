import OMAStatements.S_mo_294406
import Mathlib

-- Problem: mo-294406
-- Upstream: https://mathoverflow.net/questions/294406
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P294406
open OMA.S_mo_294406

instance cr (R : CommRingData) : CommRing R.carrier where
  add := R.add
  zero := R.zero
  one := R.one
  neg := R.neg
  mul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_zero := fun a => (R.add_comm a R.zero).trans (R.zero_add a)
  neg_add_cancel := fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a)
  mul_assoc := R.mul_assoc
  mul_comm := R.mul_comm
  one_mul := R.one_mul
  mul_one := fun a => (R.mul_comm a R.one).trans (R.one_mul a)
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    change R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul := fun a => by
    change R.mul R.zero a = R.zero
    have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
      rw [← R.left_distrib, R.zero_add]
    have h2 := congrArg (fun x => R.add x (R.neg (R.mul a R.zero))) h
    simp only [R.add_assoc, R.add_neg] at h2
    rw [R.add_comm, R.zero_add] at h2
    rw [R.mul_comm, h2]
  mul_zero := fun a => by
    change R.mul a R.zero = R.zero
    have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
      rw [← R.left_distrib, R.zero_add]
    have h2 := congrArg (fun x => R.add x (R.neg (R.mul a R.zero))) h
    simp only [R.add_assoc, R.add_neg] at h2
    rw [R.add_comm, R.zero_add] at h2
    exact h2
  sub := R.sub
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)

def rh{R S : CommRingData} (φ : RingHomData R S) : R.carrier →+* S.carrier where
  toFun := φ.toFun
  map_zero' := φ.map_zero
  map_one' := φ.map_one
  map_add' := φ.map_add
  map_mul' := φ.map_mul

theorem finSum_eq (R : CommRingData) (n : ℕ) (f : Fin n → R.carrier) :
    finSum R n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

def tm {R : CommRingData} {c : ℕ} (A : Mat R c) : Matrix (Fin c) (Fin c) R.carrier := A

theorem mv (R : CommRingData) (c : ℕ) (A : Mat R c) (v : Vec R c) :
    matVec R c A v = Matrix.mulVec (tm A) v := by
  funext i
  exact finSum_eq R c _

theorem vd (R : CommRingData) (c : ℕ) (u v : Vec R c) :
    vecDot R c u v = ∑ i, u i * v i := finSum_eq R c _

abbrev J {S : Type} [CommRing S] {c : ℕ} (f : Fin c → S) : Ideal S := Ideal.span (Set.range f)

theorem inI (R : CommRingData) (c : ℕ) (f : Vec R c) (x : R.carrier) :
    InIdeal R c f x ↔ x ∈ J f := by
  unfold InIdeal
  simp only [vd]
  exact (Ideal.mem_span_range_iff_exists_fun).symm

def Flat {S : Type} [CommRing S] {c : ℕ} (f g : Fin c → S) : Prop :=
  ∀ D : Matrix (Fin c) (Fin c) S, D.mulVec f = 0 → ∀ α, D.mulVec g α ∈ J f

theorem flat_of {R : CommRingData} {c : ℕ} {f g : Vec R c} (h : IsFlatFirstOrder R c f g) :
    Flat f g := by
  intro D hD α
  have := h (D α) ((vd R c _ _).trans (congrFun hD α))
  rw [inI, vd] at this
  exact this

theorem mapmv {R S : CommRingData} (φ : RingHomData R S) (c : ℕ) (A : Mat R c) (v : Vec R c) :
    mapVec φ c (Matrix.mulVec (tm A) v) = Matrix.mulVec (tm (mapMat φ c A)) (mapVec φ c v) := by
  funext i
  exact RingHom.map_mulVec (rh φ) (tm A) v i

theorem mapadd {R S : CommRingData} (φ : RingHomData R S) (c : ℕ) (u v : Vec R c) :
    mapVec φ c (u + v) = mapVec φ c u + mapVec φ c v := by
  funext i
  exact map_add (rh φ) (u i) (v i)

theorem mapneg {R S : CommRingData} (φ : RingHomData R S) (c : ℕ) (u : Vec R c) :
    mapVec φ c (-u) = - mapVec φ c u := by
  funext i
  exact map_neg (rh φ) (u i)

theorem mapsmul {R S : CommRingData} (φ : RingHomData R S) (c : ℕ) (a : R.carrier) (u : Vec R c) :
    mapVec φ c (a • u) = (φ.toFun a) • mapVec φ c u := by
  funext i
  exact map_mul (rh φ) a (u i)

theorem va (R : CommRingData) (c : ℕ) (u v : Vec R c) : vecAdd R c u v = u + v := rfl
theorem vn (R : CommRingData) (c : ℕ) (u : Vec R c) : vecNeg R c u = -u := rfl
theorem vs (R : CommRingData) (c : ℕ) (a : R.carrier) (u : Vec R c) : vecSmul R c a u = a • u := rfl
theorem ma (R : CommRingData) (c : ℕ) (u v : Mat R c) :
    tm (matAdd R c u v) = tm u + tm v := rfl
theorem ms (R : CommRingData) (c : ℕ) (a : R.carrier) (u : Mat R c) :
    tm (matSmul R c a u) = a • tm u := rfl
theorem mm (R : CommRingData) (c : ℕ) (A B : Mat R c) :
    tm (matMul R c A B) = tm A * tm B := by
  funext i k
  exact finSum_eq R c _

section core
variable {S : Type} [CommRing S] {c : ℕ}

theorem memA (M : Matrix (Fin c) (Fin c) S) (f : Fin c → S) (α : Fin c) : M.mulVec f α ∈ J f :=
  Ideal.mem_span_range_iff_exists_fun.2 ⟨M α, rfl⟩

theorem core1 (f g fj gj gi : Fin c → S) (Aij Ajl Bij Bjl Bil : Matrix (Fin c) (Fin c) S)
    (hfl : Flat f g) (hfj : fj = Ajl.mulVec f) (hgj : gj = Ajl.mulVec g + Bjl.mulVec f)
    (h1 : gi = (Aij * Ajl).mulVec g + Bil.mulVec f) (h2 : gi = Aij.mulVec gj + Bij.mulVec fj)
    (α : Fin c) :
    (-(Bij.mulVec gj) + Aij.mulVec (-(Bjl.mulVec g)) - -(Bil.mulVec g)) α ∈ J f := by
  subst hfj hgj
  have hD : (Bil - Bij * Ajl - Aij * Bjl).mulVec f = 0 := by
    rw [h1] at h2
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec] at h2 ⊢
    linear_combination h2
  have e : (-(Bij.mulVec (Ajl.mulVec g + Bjl.mulVec f)) + Aij.mulVec (-(Bjl.mulVec g))
      - -(Bil.mulVec g)) = (Bil - Bij * Ajl - Aij * Bjl).mulVec g - (Bij * Bjl).mulVec f := by
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
    ring
  rw [e]
  exact Ideal.sub_mem _ (hfl _ hD α) (memA _ _ α)

theorem core2 (f g gi : Fin c → S) (A B B' : Matrix (Fin c) (Fin c) S)
    (hfl : Flat f g) (h1 : gi = A.mulVec g + B.mulVec f) (h2 : gi = A.mulVec g + B'.mulVec f)
    (α : Fin c) : (-(B.mulVec g) - -(B'.mulVec g)) α ∈ J f := by
  have hD : (B' - B).mulVec f = 0 := by
    rw [h1] at h2
    simp only [Matrix.sub_mulVec]
    linear_combination -h2
  have e : (-(B.mulVec g) - -(B'.mulVec g)) = (B' - B).mulVec g := by
    simp only [Matrix.sub_mulVec]
    ring
  rw [e]
  exact hfl _ hD α

theorem core3 (f g g' fi gi gi' : Fin c → S) (A B B' M Mi : Matrix (Fin c) (Fin c) S)
    (hfl : Flat f g) (hf : fi = A.mulVec f) (h1 : gi = A.mulVec g + B.mulVec f)
    (h2 : gi' = A.mulVec g' + B'.mulVec f) (h3 : g' = g + M.mulVec f)
    (h4 : gi' = gi + Mi.mulVec fi) (α : Fin c) :
    ((-(B'.mulVec g') - -(B.mulVec g)) - (-(Mi.mulVec gi) - A.mulVec (-(M.mulVec g)))) α ∈ J f := by
  have hD : (B' - B - Mi * A + A * M).mulVec f = 0 := by
    rw [h4, h1, h3, hf] at h2
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec] at h2 ⊢
    linear_combination -h2
  have e : ((-(B'.mulVec g') - -(B.mulVec g)) - (-(Mi.mulVec gi) - A.mulVec (-(M.mulVec g)))) =
      (Mi * B - B' * M).mulVec f - (B' - B - Mi * A + A * M).mulVec g := by
    rw [h1, h3]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg,
      ← Matrix.mulVec_mulVec]
    ring
  rw [e]
  exact Ideal.sub_mem _ (memA _ _ α) (hfl _ hD α)

end core

theorem ftr (X : EmbeddedSubvarietyAtlas) (i j : X.ι) :
    mapVec (X.resL i j) X.c (X.f i) = Matrix.mulVec (tm (X.A i j)) (mapVec (X.resR i j) X.c (X.f j)) := by
  rw [X.f_transition, mv]

theorem gtr (X : EmbeddedSubvarietyAtlas) (φ : FirstOrderEmbeddedDef X) (i j : X.ι) :
    mapVec (X.resL i j) X.c (φ.g i) = Matrix.mulVec (tm (X.A i j)) (mapVec (X.resR i j) X.c (φ.g j))
      + Matrix.mulVec (tm (φ.B i j)) (mapVec (X.resR i j) X.c (X.f j)) := by
  rw [φ.transition, mv, mv, va]

theorem obs (X : EmbeddedSubvarietyAtlas) (φ : FirstOrderEmbeddedDef X) (i j : X.ι) :
    obstructionCocycle X φ i j = -Matrix.mulVec (tm (φ.B i j)) (mapVec (X.resR i j) X.c (φ.g j)) := by
  unfold obstructionCocycle
  rw [mv, vn]

theorem part1 : Part1ObstructionWellDefined := by
  refine ⟨?_, ?_, ?_⟩
  · intro X φ i j l α
    rw [inI]
    have cL : ∀ v, mapVec (X.res12 i j l) X.c (mapVec (X.resL i j) X.c v) =
      mapVec (X.res13 i j l) X.c (mapVec (X.resL i l) X.c v) :=
      fun v => funext fun a => X.res_compat_L i j l (v a)
    have cM : ∀ v, mapVec (X.res12 i j l) X.c (mapVec (X.resR i j) X.c v) =
      mapVec (X.res23 i j l) X.c (mapVec (X.resL j l) X.c v) :=
      fun v => funext fun a => X.res_compat_M i j l (v a)
    have cR : ∀ v, mapVec (X.res23 i j l) X.c (mapVec (X.resR j l) X.c v) =
      mapVec (X.res13 i j l) X.c (mapVec (X.resR i l) X.c v) :=
      fun v => funext fun a => X.res_compat_R i j l (v a)
    have a1 := congrArg (mapVec (X.res23 i j l) X.c) (ftr X j l)
    have a2 := congrArg (mapVec (X.res23 i j l) X.c) (gtr X φ j l)
    have a3 := congrArg (mapVec (X.res13 i j l) X.c) (gtr X φ i l)
    have a4 := congrArg (mapVec (X.res12 i j l) X.c) (gtr X φ i j)
    rw [mapmv, cR] at a1
    rw [mapadd, mapmv, mapmv, cR, cR] at a2
    rw [mapadd, mapmv, mapmv, X.A_cocycle, mm] at a3
    rw [mapadd, mapmv, mapmv, cL, cM, cM] at a4
    have := core1 _ _ _ _ _ _ _ _ _ _ (flat_of (φ.flat3 i j l)) a1 a2 a3 a4 α
    rw [obs, obs, obs, mapneg, mapneg, mapneg, mapmv, mapmv, mapmv, mv, cM, cR]
    exact this
  · intro X φ₁ φ₂ h i j α
    rw [inI, obs, obs, ← h j]
    have h2 := gtr X φ₂ i j
    rw [← h i, ← h j] at h2
    exact core2 _ _ _ _ _ _ (flat_of (φ₁.flat2 i j)) (gtr X φ₁ i j) h2 α
  · intro X φ₁ φ₂ ⟨M, hM⟩
    have hM' : ∀ i, φ₂.g i = φ₁.g i + Matrix.mulVec (tm (M i)) (X.f i) := by
      intro i
      funext α
      have := hM i α
      rw [mv] at this
      change φ₂.g i α - φ₁.g i α = _ at this
      change _ = φ₁.g i α + _
      rw [← this]
      ring
    refine ⟨fun i => -Matrix.mulVec (tm (M i)) (φ₁.g i), ?_⟩
    intro i j α
    have h3 := congrArg (mapVec (X.resR i j) X.c) (hM' j)
    have h4 := congrArg (mapVec (X.resL i j) X.c) (hM' i)
    rw [mapadd, mapmv] at h3 h4
    have := core3 _ _ _ _ _ _ _ _ _ _ _ (flat_of (φ₁.flat2 i j)) (ftr X i j) (gtr X φ₁ i j)
      (gtr X φ₂ i j) h3 h4 α
    rw [inI, mv, mapneg, mapneg, mapmv, mapmv]
    unfold cech1Sub
    rw [obs, obs]
    exact this

theorem o2sum (R : CommRingData) (n : ℕ) (F : Fin n → Order2Elem R) :
    order2FinSum R n F = ⟨∑ i, (F i).c0, ∑ i, (F i).c1, ∑ i, (F i).c2⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    change order2Add R (order2FinSum R n _) _ = _
    rw [ih]
    rfl

theorem o2mv (R : CommRingData) (c : ℕ) (A B C : Mat R c) (f g h : Vec R c) (α : Fin c) :
    order2MatVec R c A B C f g h α = ⟨Matrix.mulVec (tm A) f α,
      (Matrix.mulVec (tm A) g + Matrix.mulVec (tm B) f) α,
      (Matrix.mulVec (tm A) h + Matrix.mulVec (tm B) g + Matrix.mulVec (tm C) f) α⟩ := by
  unfold order2MatVec
  rw [o2sum]
  congr 1
  · exact Finset.sum_add_distrib
  · exact Finset.sum_add_distrib.trans (congrArg (· + _) Finset.sum_add_distrib)

theorem part2 : Part2ExtensionCriterion := by
  intro X φ
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun i => -h i, ?_⟩
    intro i j α
    obtain ⟨C, hC⟩ := hh i j
    have hc : mapVec (X.resL i j) X.c (h i) =
        Matrix.mulVec (tm (X.A i j)) (mapVec (X.resR i j) X.c (h j))
        + Matrix.mulVec (tm (φ.B i j)) (mapVec (X.resR i j) X.c (φ.g j))
        + Matrix.mulVec (tm C) (mapVec (X.resR i j) X.c (X.f j)) := funext fun α =>
      congrArg Order2Elem.c2 ((hC α).trans (o2mv _ _ _ _ _ _ _ _ α))
    rw [inI, obs, mv, mapneg, mapneg, hc]
    have := memA (tm C) (mapVec (X.resR i j) X.c (X.f j)) α
    convert this using 1
    rw [Matrix.mulVec_neg]
    change -(_ : (X.R2 i j).carrier) - (-(_ + _ + _) - -_) = _
    ring
  · rintro ⟨δ, hδ⟩
    refine ⟨fun i => -δ i, ?_⟩
    intro i j
    have h1 := hδ i j
    simp only [inI] at h1
    have h2 := fun α => Ideal.mem_span_range_iff_exists_fun.1 (h1 α)
    choose C hC using h2
    refine ⟨C, fun α => ?_⟩
    rw [o2mv]
    have e0 := congrFun (ftr X i j) α
    have e1 := congrFun (gtr X φ i j) α
    have e2 : mapVec (X.resL i j) X.c (-δ i) α = (Matrix.mulVec (tm (X.A i j)) (mapVec (X.resR i j) X.c (-δ j))
        + Matrix.mulVec (tm (φ.B i j)) (mapVec (X.resR i j) X.c (φ.g j))
        + Matrix.mulVec (tm C) (mapVec (X.resR i j) X.c (X.f j))) α := by
      have e3 : Matrix.mulVec (tm C) (mapVec (X.resR i j) X.c (X.f j)) α = _ := hC α
      rw [mapneg, mapneg, Matrix.mulVec_neg]
      change -(_ : (X.R2 i j).carrier) = -_ + _ + _
      rw [e3, obs, mv]
      change -(_ : (X.R2 i j).carrier) = -_ + _ + (-_ - (_ - _))
      ring
    exact (congr (congr (congrArg Order2Elem.mk e0) e1) e2)

theorem flatadd {R : CommRingData} {c : ℕ} {f g g' : Vec R c} (h : IsFlatFirstOrder R c f g)
    (h' : IsFlatFirstOrder R c f g') : IsFlatFirstOrder R c f (g + g') := by
  intro r hr
  have a := h r hr
  have b := h' r hr
  rw [inI, vd] at *
  have := Ideal.add_mem _ a b
  rw [← Finset.sum_add_distrib] at this
  convert this using 2
  exact mul_add _ _ _

theorem flatsmul {R : CommRingData} {c : ℕ} {f g : Vec R c} (a : R.carrier)
    (h : IsFlatFirstOrder R c f g) : IsFlatFirstOrder R c f (a • g) := by
  intro r hr
  have b := h r hr
  rw [inI, vd] at *
  have := Ideal.mul_mem_left _ a b
  rw [Finset.mul_sum] at this
  convert this using 2
  exact mul_left_comm _ _ _

theorem part3 : Part3QuadraticPolarization := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X a φ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      rw [vs, mapsmul]
      exact flatsmul _ (φ.flat2 i j)
    · intro i j l
      rw [vs, mapsmul, mapsmul]
      exact flatsmul _ (φ.flat3 i j l)
    · intro i j
      rw [vs, vs, mapsmul, mapsmul, mv, mv, va, ms, gtr, ← X.alg_compat, Matrix.mulVec_smul,
        Matrix.smul_mulVec, smul_add]
    · funext i j
      rw [obs]
      unfold cech1Smul
      rw [obs, vs]
      change -Matrix.mulVec (tm (matSmul _ _ _ _)) (mapVec _ _ (vecSmul _ _ _ _)) = _
      rw [vs, mapsmul, ms, ← X.alg_compat, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul,
        smul_neg, (X.alg i).map_mul, (X.resL i j).map_mul]
      rfl
  · intro X φ₁ φ₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      rw [va, mapadd]
      exact flatadd (φ₁.flat2 i j) (φ₂.flat2 i j)
    · intro i j l
      rw [va, mapadd, mapadd]
      exact flatadd (φ₁.flat3 i j l) (φ₂.flat3 i j l)
    · intro i j
      rw [va, va, va, mapadd, mapadd, mv, mv, ma, gtr, gtr, Matrix.mulVec_add, Matrix.add_mulVec]
      ring
    · funext i j
      unfold cech1Sub polarizationCocycle
      rw [obs, obs, obs, mv, mv, va, vn]
      change -Matrix.mulVec (tm (matAdd _ _ _ _)) (mapVec _ _ (vecAdd _ _ _ _)) - _ - _ = _
      rw [va, mapadd, ma, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec]
      ring
  · intro X φ₁ φ₂
    funext i j
    unfold polarizationCocycle
    rw [va, va, add_comm]
  · intro X φ
    funext i j
    unfold polarizationCocycle cech1Add
    rw [obs, va, va, vn, mv]
    ring

theorem part4 : Part4Codim1CupProduct := by
  intro X hc φ η hη
  have hs : Subsingleton (Fin X.c) := by rw [hc]; infer_instance
  have hB : ∀ i j, tm (φ.B i j) = η i j • tm (X.A i j) := by
    intro i j
    ext a b
    change φ.B i j a b = (X.R2 i j).mul (η i j) (X.A i j a b)
    have := hη i j
    rw [Subsingleton.elim a (hc ▸ (⟨0, Nat.zero_lt_one⟩ : Fin 1)),
      Subsingleton.elim b (hc ▸ (⟨0, Nat.zero_lt_one⟩ : Fin 1))]
    exact this
  constructor
  · intro i j z
    rw [inI, obs]
    have g1 := congrFun (gtr X φ i j) z
    have := Ideal.mul_mem_left _ (η i j) (memA (tm (φ.B i j)) (mapVec (X.resR i j) X.c (X.f j)) z)
    convert this using 1
    change -(Matrix.mulVec (tm (φ.B i j)) _ z) - -(η i j * (mapVec (X.resL i j) X.c (φ.g i) z)) = _
    rw [g1]
    change _ - -(η i j * (_ + _)) = _
    have e : Matrix.mulVec (tm (φ.B i j)) (mapVec (X.resR i j) X.c (φ.g j)) z =
        η i j * Matrix.mulVec (tm (X.A i j)) (mapVec (X.resR i j) X.c (φ.g j)) z := by
      rw [hB, Matrix.smul_mulVec]; rfl
    rw [e]
    ring
  · rintro ⟨s, hs'⟩
    rw [part2]
    refine ⟨fun i => -(s i • φ.g i), ?_⟩
    intro i j α
    rw [inI, obs, mv, mapneg, mapneg, mapsmul, mapsmul, gtr, Matrix.mulVec_neg, Matrix.mulVec_smul]
    have := Ideal.mul_mem_left _ ((X.resL i j).toFun (s i))
      (memA (tm (φ.B i j)) (mapVec (X.resR i j) X.c (X.f j)) α)
    convert this using 1
    have e : Matrix.mulVec (tm (φ.B i j)) (mapVec (X.resR i j) X.c (φ.g j)) α =
        ((X.resL i j).toFun (s i) - (X.resR i j).toFun (s j)) *
          Matrix.mulVec (tm (X.A i j)) (mapVec (X.resR i j) X.c (φ.g j)) α := by
      rw [hB, Matrix.smul_mulVec, hs' i j]; rfl
    change -(Matrix.mulVec (tm (φ.B i j)) _ α) - (-(_ * (_ + _)) - -(_ * _)) = _
    rw [e]
    ring

def Z4 : CommRingData where
  carrier := ZMod 4
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add

def U : CommRingData where
  carrier := Unit
  zero := ()
  one := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  mul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl
  mul_assoc := fun _ _ _ => rfl
  mul_comm := fun _ _ => rfl
  one_mul := fun _ => rfl
  left_distrib := fun _ _ _ => rfl

def idh : RingHomData Z4 Z4 := ⟨fun x => x, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
def toU : RingHomData Z4 U := ⟨fun _ => (), rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def vv (a b : ZMod 4) : Vec Z4 2 := fun i => if i = 0 then a else b

def X0 : EmbeddedSubvarietyAtlas where
  base := Z4
  ι := Unit
  c := 2
  R := fun _ => Z4
  alg := fun _ => idh
  f := fun _ => vv 2 0
  R2 := fun _ _ => Z4
  resL := fun _ _ => idh
  resR := fun _ _ => idh
  alg_compat := fun _ _ _ => rfl
  A := fun _ _ i => if i = 0 then vv 1 0 else vv 2 1
  f_transition := by
    intro _ _
    funext i
    fin_cases i <;> rfl
  R3 := fun _ _ _ => U
  res12 := fun _ _ _ => toU
  res23 := fun _ _ _ => toU
  res13 := fun _ _ _ => toU
  res_compat_L := fun _ _ _ _ => rfl
  res_compat_M := fun _ _ _ _ => rfl
  res_compat_R := fun _ _ _ _ => rfl
  A_cocycle := fun _ _ _ => rfl

def B0 : Mat Z4 2 := fun i => if i = 0 then vv 0 0 else vv (-1) 0

def φ0 : FirstOrderEmbeddedDef X0 where
  g := fun _ => vv 1 0
  B := fun _ _ => B0
  flat2 := by
    intro _ _ r hr
    have key : ∀ a b : ZMod 4, (0 + a * 2) + b * 0 = 0 →
      ∃ c : ZMod 4, (0 + c * 2) + 0 * 0 = (0 + a * 1) + b * 0 := by decide +kernel
    obtain ⟨c, hc⟩ := key (r (0 : Fin 2)) (r (1 : Fin 2)) hr
    exact ⟨vv c 0, hc⟩
  flat3 := fun _ _ _ _ _ => ⟨fun _ => (), rfl⟩
  transition := by
    intro _ _
    funext i
    fin_cases i <;> rfl

theorem part5 : Part5ExplicitObstructedExample := by
  have h : ¬ IsCech1Coboundary X0 (obstructionCocycle X0 φ0) := by
    rintro ⟨δ, hδ⟩
    obtain ⟨r, hr⟩ := hδ () () (1 : Fin 2)
    have key : ∀ a b d e : ZMod 4, (0 + a * 2) + b * 0 ≠
      -((0 + (-1) * 1) + 0 * 0) + -(e + -((0 + 2 * d) + 1 * e)) := by decide +kernel
    exact key (r (0 : Fin 2)) (r (1 : Fin 2)) (δ () (0 : Fin 2)) (δ () (1 : Fin 2)) hr
  exact ⟨X0, φ0, rfl, h, fun h' => h ((part2 X0 φ0).1 h')⟩

end P294406

theorem OMA.solution : type_of% @OMA.S_mo_294406.main := by
  exact ⟨P294406.part1, P294406.part2, P294406.part3, P294406.part4, P294406.part5⟩
