import OMAStatements.S_mo_462309
import Mathlib

/-!
# Counterexample to injectivity of degree-two Čech refinement

Disproves `OMA.S_mo_462309.main` (MathOverflow 462309). While Anton Fonarev's
answer on MathOverflow constructs an algebraic-geometric counterexample on
`P^1 x P^1`, we give an elementary topological counterexample on `R x R`
equipped with the constant sheaf of locally constant `Z`-valued functions.

Take the two-set open cover `B = {V_0, V_1}` of `R x R` by the half-planes
`V_0 = {(x, y) | x < 1}` and `V_1 = {(x, y) | -1 < x}`, and adjoin
`U_0 = (R x R) \ ([-1, 1] x [-1, 1])` to form `A = {U_0, V_0, V_1}` with
refinement map `t : Fin 2 -> Fin 3 := Fin.succ`. The alternating 2-cocycle
`c` taking value `1` on `{(x, y) in U_0 ∩ V_0 ∩ V_1 | y > 0}` and `0` on
`{y < 0}` (and `0` on triples with repeated indices) restricts to `0` on `B`,
yet cannot be a coboundary on `A` because each pairwise intersection
`V_0 ∩ V_1`, `U_0 ∩ V_0`, and `U_0 ∩ V_1` joins `(0, 2)` to `(0, -2)` by
polygonal segments, forcing any 1-cochain `b` to give equal values at
`(0, 2)` and `(0, -2)`.
-/

namespace OMA.P_mo_462309

open CategoryTheory Opposite TopologicalSpace
open OMA.S_mo_462309

private abbrev Plane : TopCat.{0} := TopCat.of (ℝ × ℝ)

private def localZPred : TopCat.LocalPredicate (fun _ : Plane => ℤ) where
  pred {U} f := ∀ x : U, ∃ W : Opens Plane, x.1 ∈ W ∧ ∀ y : U, y.1 ∈ W → f y = f x
  res {_ _} i f hf x := by
    rcases hf ⟨x.1, i.le x.2⟩ with ⟨W, hxW, hW⟩
    exact ⟨W, hxW, fun y hy => hW ⟨y.1, i.le y.2⟩ hy⟩
  locality {U} f hf x := by
    rcases hf x with ⟨V, hxV, i, hV⟩
    rcases hV ⟨x.1, hxV⟩ with ⟨W, hxW, hW⟩
    exact ⟨V ⊓ W, ⟨hxV, hxW⟩, fun y hy => hW ⟨y.1, hy.1⟩ hy.2⟩

private abbrev LocalZ (U : Opens Plane) : Type :=
  { val : U → ℤ // localZPred.pred val }

private lemma LocalZ.ext {U : Opens Plane} {f g : LocalZ U} (h : ∀ x : U, f.1 x = g.1 x) :
    f = g :=
  Subtype.ext (funext h)

private instance (U : Opens Plane) : Zero (LocalZ U) where
  zero := ⟨fun _ => 0, fun _ => ⟨⊤, trivial, fun _ _ => rfl⟩⟩

private instance (U : Opens Plane) : Add (LocalZ U) where
  add f g := ⟨fun x => f.1 x + g.1 x, fun x => by
    rcases f.2 x with ⟨W1, hx1, h1⟩
    rcases g.2 x with ⟨W2, hx2, h2⟩
    refine ⟨W1 ⊓ W2, ⟨hx1, hx2⟩, fun y hy => ?_⟩
    dsimp only
    rw [h1 y hy.1, h2 y hy.2]⟩

private instance (U : Opens Plane) : Neg (LocalZ U) where
  neg f := ⟨fun x => -f.1 x, fun x => by
    rcases f.2 x with ⟨W, hx, h⟩
    refine ⟨W, hx, fun y hy => ?_⟩
    dsimp only
    rw [h y hy]⟩

private instance (U : Opens Plane) : Sub (LocalZ U) where
  sub f g := ⟨fun x => f.1 x - g.1 x, fun x => by
    rcases f.2 x with ⟨W1, hx1, h1⟩
    rcases g.2 x with ⟨W2, hx2, h2⟩
    refine ⟨W1 ⊓ W2, ⟨hx1, hx2⟩, fun y hy => ?_⟩
    dsimp only
    rw [h1 y hy.1, h2 y hy.2]⟩

private instance (U : Opens Plane) : AddCommGroup (LocalZ U) where
  add_assoc _ _ _ := LocalZ.ext fun _ => add_assoc _ _ _
  zero_add _ := LocalZ.ext fun _ => zero_add _
  add_zero _ := LocalZ.ext fun _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := LocalZ.ext fun _ => neg_add_cancel _
  add_comm _ _ := LocalZ.ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := LocalZ.ext fun _ => sub_eq_add_neg _ _

private def constZPresheaf : Plane.Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (LocalZ U.unop)
  map {_ _} i := AddCommGrpCat.ofHom
    { toFun := fun f => ⟨fun x => f.1 ⟨x.1, i.unop.le x.2⟩, localZPred.res i.unop f.1 f.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma sec_ext {U : Opens Plane} {f g : Sections constZPresheaf U}
    (h : ∀ x : U, (f : LocalZ U).1 x = (g : LocalZ U).1 x) : f = g :=
  LocalZ.ext h

private def forgetIso :
    constZPresheaf ⋙ forget AddCommGrpCat.{0} ≅
      TopCat.subpresheafToTypes localZPred.toPrelocalPredicate :=
  NatIso.ofComponents
    (fun U =>
      { hom := ↾fun (f : LocalZ U.unop) => f
        inv := ↾fun (f : LocalZ U.unop) => f
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)

private lemma constZ_isSheaf : constZPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0}) constZPresheaf]
  exact TopCat.Presheaf.isSheaf_of_iso forgetIso.symm
    (TopCat.subpresheafToTypes.isSheaf localZPred)

private def constZSheaf : Plane.Sheaf AddCommGrpCat.{0} :=
  ⟨constZPresheaf, constZ_isSheaf⟩

private def openU0 : Opens Plane :=
  ⟨{ p : ℝ × ℝ | 1 < |p.1| ∨ 1 < |p.2| },
    (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))⟩

private def openV0 : Opens Plane :=
  ⟨{ p : ℝ × ℝ | p.1 < 1 }, isOpen_lt continuous_fst continuous_const⟩

private def openV1 : Opens Plane :=
  ⟨{ p : ℝ × ℝ | -1 < p.1 }, isOpen_lt continuous_const continuous_fst⟩

private def covU : Fin 3 → Opens Plane
  | 0 => openU0
  | 1 => openV0
  | 2 => openV1

private def covV : Fin 2 → Opens Plane
  | 0 => openV0
  | 1 => openV1

private lemma coverV : Cover covV := by
  intro p
  by_cases hp : p.1 < 1
  · exact ⟨0, hp⟩
  · exact ⟨1, by show (-1 : ℝ) < p.1; linarith⟩

private lemma coverU : Cover covU := by
  intro p
  rcases coverV p with ⟨j, hj⟩
  exact ⟨j.succ, by fin_cases j <;> exact hj⟩

private def refMap : Fin 2 → Fin 3 := Fin.succ

private lemma refMap_le : ∀ j : Fin 2, covV j ≤ covU (refMap j) := by
  intro j
  fin_cases j <;> exact le_rfl

private lemma localZ_segment {W : Opens Plane} (f : LocalZ W) (p q : ℝ × ℝ)
    (hpq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) ∈ W)
    (hpMem : p ∈ W) (hqMem : q ∈ W) :
    f.1 ⟨q, hqMem⟩ = f.1 ⟨p, hpMem⟩ := by
  let γ : ℝ → ℝ × ℝ := fun t => ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)
  have hγ : Continuous γ :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).prodMk
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
  let val : Set.Icc (0 : ℝ) 1 → ℤ := fun t => f.1 ⟨γ t.1, hpq t.1 t.2⟩
  have hopen_pred : ∀ P : ℤ → Prop, IsOpen { t : Set.Icc (0 : ℝ) 1 | P (val t) } := by
    intro P
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    rcases f.2 ⟨γ t.1, hpq t.1 t.2⟩ with ⟨O, htO, hO⟩
    refine ⟨Subtype.val ⁻¹' (γ ⁻¹' (O : Set (ℝ × ℝ))), ?_, ?_, htO⟩
    · intro s hs
      have hval : val s = val t := hO ⟨γ s.1, hpq s.1 s.2⟩ hs
      change P (val s)
      rw [hval]
      exact ht
    · exact (O.isOpen.preimage hγ).preimage continuous_subtype_val
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let S : Set (Set.Icc (0 : ℝ) 1) := { t | val t = val t0 }
  have hSclopen : IsClopen S :=
    ⟨isOpen_compl_iff.mp (hopen_pred (· ≠ val t0)), hopen_pred (· = val t0)⟩
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hSuniv : S = Set.univ := hSclopen.eq_univ ⟨t0, rfl⟩
  have ht1 : val t1 = val t0 := by
    change t1 ∈ S
    rw [hSuniv]
    trivial
  have hq : γ 1 = q := by ext <;> simp [γ]
  have hp : γ 0 = p := by ext <;> simp [γ]
  have h1 : f.1 ⟨q, hqMem⟩ = val t1 :=
    congrArg (fun z : W => f.1 z) (Subtype.ext hq.symm)
  have h0 : f.1 ⟨p, hpMem⟩ = val t0 :=
    congrArg (fun z : W => f.1 z) (Subtype.ext hp.symm)
  rw [h1, h0, ht1]

private lemma localZ_12 (f : LocalZ (Pair covU 1 2))
    (hp : ((0 : ℝ), (2 : ℝ)) ∈ Pair covU 1 2)
    (hm : ((0 : ℝ), (-2 : ℝ)) ∈ Pair covU 1 2) :
    f.1 ⟨(0, 2), hp⟩ = f.1 ⟨(0, -2), hm⟩ := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) * 0 + t * 0, (1 - t) * (-2) + t * 2) ∈ Pair covU 1 2 := by
    intro t _
    exact ⟨by simp [covU, openV0], by simp [covU, openV1]⟩
  exact localZ_segment f (0, -2) (0, 2) hseg hm hp

private lemma localZ_01 (f : LocalZ (Pair covU 0 1))
    (hp : ((0 : ℝ), (2 : ℝ)) ∈ Pair covU 0 1)
    (hm : ((0 : ℝ), (-2 : ℝ)) ∈ Pair covU 0 1) :
    f.1 ⟨(0, 2), hp⟩ = f.1 ⟨(0, -2), hm⟩ := by
  have hm2 : ((-2 : ℝ), (2 : ℝ)) ∈ Pair covU 0 1 :=
    ⟨Or.inl (by norm_num), by simp [covU, openV0]; norm_num⟩
  have hmm : ((-2 : ℝ), (-2 : ℝ)) ∈ Pair covU 0 1 :=
    ⟨Or.inl (by norm_num), by simp [covU, openV0]; norm_num⟩
  have h1 : f.1 ⟨(-2, 2), hm2⟩ = f.1 ⟨(0, 2), hp⟩ := by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) * 0 + t * (-2), (1 - t) * 2 + t * 2) ∈ Pair covU 0 1 := by
      intro t ht
      refine ⟨Or.inr ?_, ?_⟩
      · have hy : (1 - t) * (2 : ℝ) + t * 2 = 2 := by ring
        rw [hy]
        norm_num
      · change (1 - t) * 0 + t * (-2) < 1
        linarith [ht.1, ht.2]
    exact localZ_segment f (0, 2) (-2, 2) hseg hp hm2
  have h2 : f.1 ⟨(-2, -2), hmm⟩ = f.1 ⟨(-2, 2), hm2⟩ := by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) * (-2) + t * (-2), (1 - t) * 2 + t * (-2)) ∈ Pair covU 0 1 := by
      intro t _
      refine ⟨Or.inl ?_, ?_⟩
      · have hx : (1 - t) * (-2 : ℝ) + t * (-2) = -2 := by ring
        rw [hx]
        norm_num
      · change (1 - t) * (-2) + t * (-2) < 1
        linarith
    exact localZ_segment f (-2, 2) (-2, -2) hseg hm2 hmm
  have h3 : f.1 ⟨(0, -2), hm⟩ = f.1 ⟨(-2, -2), hmm⟩ := by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) * (-2) + t * 0, (1 - t) * (-2) + t * (-2)) ∈ Pair covU 0 1 := by
      intro t ht
      refine ⟨Or.inr ?_, ?_⟩
      · have hy : (1 - t) * (-2 : ℝ) + t * (-2) = -2 := by ring
        rw [hy]
        norm_num
      · change (1 - t) * (-2) + t * 0 < 1
        linarith [ht.1, ht.2]
    exact localZ_segment f (-2, -2) (0, -2) hseg hmm hm
  exact (h3.trans (h2.trans h1)).symm

private lemma localZ_02 (f : LocalZ (Pair covU 0 2))
    (hp : ((0 : ℝ), (2 : ℝ)) ∈ Pair covU 0 2)
    (hm : ((0 : ℝ), (-2 : ℝ)) ∈ Pair covU 0 2) :
    f.1 ⟨(0, 2), hp⟩ = f.1 ⟨(0, -2), hm⟩ := by
  have hp2 : ((2 : ℝ), (2 : ℝ)) ∈ Pair covU 0 2 :=
    ⟨Or.inl (by norm_num), by simp [covU, openV1]; norm_num⟩
  have hpm : ((2 : ℝ), (-2 : ℝ)) ∈ Pair covU 0 2 :=
    ⟨Or.inl (by norm_num), by simp [covU, openV1]; norm_num⟩
  have h1 : f.1 ⟨(2, 2), hp2⟩ = f.1 ⟨(0, 2), hp⟩ := by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) * 0 + t * 2, (1 - t) * 2 + t * 2) ∈ Pair covU 0 2 := by
      intro t ht
      refine ⟨Or.inr ?_, ?_⟩
      · have hy : (1 - t) * (2 : ℝ) + t * 2 = 2 := by ring
        rw [hy]
        norm_num
      · change (-1 : ℝ) < (1 - t) * 0 + t * 2
        linarith [ht.1, ht.2]
    exact localZ_segment f (0, 2) (2, 2) hseg hp hp2
  have h2 : f.1 ⟨(2, -2), hpm⟩ = f.1 ⟨(2, 2), hp2⟩ := by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) * 2 + t * 2, (1 - t) * 2 + t * (-2)) ∈ Pair covU 0 2 := by
      intro t _
      refine ⟨Or.inl ?_, ?_⟩
      · have hx : (1 - t) * (2 : ℝ) + t * 2 = 2 := by ring
        rw [hx]
        norm_num
      · change (-1 : ℝ) < (1 - t) * 2 + t * 2
        linarith
    exact localZ_segment f (2, 2) (2, -2) hseg hp2 hpm
  have h3 : f.1 ⟨(0, -2), hm⟩ = f.1 ⟨(2, -2), hpm⟩ := by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) * 2 + t * 0, (1 - t) * (-2) + t * (-2)) ∈ Pair covU 0 2 := by
      intro t ht
      refine ⟨Or.inr ?_, ?_⟩
      · have hy : (1 - t) * (-2 : ℝ) + t * (-2) = -2 := by ring
        rw [hy]
        norm_num
      · change (-1 : ℝ) < (1 - t) * 2 + t * 0
        linarith [ht.1, ht.2]
    exact localZ_segment f (2, -2) (0, -2) hseg hpm hm
  exact (h3.trans (h2.trans h1)).symm

private def sign3 (i j k : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

private lemma sign3_cocycle : ∀ i j k l : Fin 3,
    sign3 j k l - sign3 i k l + sign3 i j l - sign3 i j k = 0 := by
  decide

private lemma sign3_succ : ∀ i j k : Fin 2,
    sign3 (refMap i) (refMap j) (refMap k) = 0 := by
  decide

private lemma mem_triple_y_ne_zero {i j k : Fin 3} (hs : sign3 i j k ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ Triple covU i j k) : p.2 ≠ 0 := by
  have hu0 : p ∈ openU0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [sign3, covU]
  have hv0 : p ∈ openV0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [sign3, covU]
  have hv1 : p ∈ openV1 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [sign3, covU]
  have hlt1 : p.1 < 1 := hv0
  have hgt1 : -1 < p.1 := hv1
  have habsx : |p.1| < 1 := abs_lt.mpr ⟨hgt1, hlt1⟩
  rcases hu0 with hx | hy
  · linarith
  · intro hy0
    rw [hy0, abs_zero] at hy
    linarith

private noncomputable def cocycleC : C2 constZPresheaf covU :=
  fun i j k =>
    (⟨fun p => sign3 i j k * (if 0 < p.1.2 then 1 else 0), by
      intro p
      by_cases hsign : sign3 i j k = 0
      · exact ⟨⊤, trivial, fun q _ => by simp [hsign]⟩
      · have hne : p.1.2 ≠ 0 := mem_triple_y_ne_zero hsign p.2
        by_cases hy : 0 < p.1.2
        · refine ⟨⟨{ q : ℝ × ℝ | 0 < q.2 }, isOpen_lt continuous_const continuous_snd⟩,
            hy, fun q hq => ?_⟩
          simp [hy, show 0 < q.1.2 from hq]
        · have hneg : p.1.2 < 0 := lt_of_le_of_ne (not_lt.mp hy) hne
          refine ⟨⟨{ q : ℝ × ℝ | q.2 < 0 }, isOpen_lt continuous_snd continuous_const⟩,
            hneg, fun q hq => ?_⟩
          have hq' : ¬ (0 < q.1.2) := not_lt.mpr (le_of_lt hq)
          simp [hy, hq']⟩ : LocalZ (Triple covU i j k))

private lemma cocycleC_isCocycle : Cocycle constZPresheaf covU cocycleC := by
  intro i j k l
  apply sec_ext
  intro p
  change sign3 j k l * (if 0 < p.1.2 then 1 else 0) -
      sign3 i k l * (if 0 < p.1.2 then 1 else 0) +
      sign3 i j l * (if 0 < p.1.2 then 1 else 0) -
      sign3 i j k * (if 0 < p.1.2 then 1 else 0) = 0
  have hs := sign3_cocycle i j k l
  calc
    sign3 j k l * (if 0 < p.1.2 then 1 else 0) -
        sign3 i k l * (if 0 < p.1.2 then 1 else 0) +
        sign3 i j l * (if 0 < p.1.2 then 1 else 0) -
        sign3 i j k * (if 0 < p.1.2 then 1 else 0)
        = (sign3 j k l - sign3 i k l + sign3 i j l - sign3 i j k) *
            (if 0 < p.1.2 then 1 else 0) := by ring
    _ = 0 := by rw [hs, zero_mul]

private lemma refine_cocycleC_eq_zero :
    coboundary constZPresheaf covV 0 =
      refineCocycle constZPresheaf refMap refMap_le cocycleC := by
  funext i j k
  apply sec_ext
  intro p
  have hs : sign3 (refMap i) (refMap j) (refMap k) = 0 := sign3_succ i j k
  change (0 : ℤ) - 0 + 0 = sign3 (refMap i) (refMap j) (refMap k) * (if 0 < p.1.2 then 1 else 0)
  rw [hs]
  norm_num

private lemma not_coboundary_cocycleC :
    ¬ ∃ b, coboundary constZPresheaf covU b = cocycleC := by
  rintro ⟨b, hb⟩
  have hp : ((0 : ℝ), (2 : ℝ)) ∈ Triple covU 0 1 2 :=
    ⟨⟨Or.inr (by norm_num), by simp [covU, openV0]⟩, by simp [covU, openV1]⟩
  have hm : ((0 : ℝ), (-2 : ℝ)) ∈ Triple covU 0 1 2 :=
    ⟨⟨Or.inr (by norm_num), by simp [covU, openV0]⟩, by simp [covU, openV1]⟩
  have hbp := congrFun (congrArg (fun s : LocalZ (Triple covU 0 1 2) => s.1)
    (congrFun (congrFun (congrFun hb 0) 1) 2)) ⟨(0, 2), hp⟩
  have hbm := congrFun (congrArg (fun s : LocalZ (Triple covU 0 1 2) => s.1)
    (congrFun (congrFun (congrFun hb 0) 1) 2)) ⟨(0, -2), hm⟩
  have h12 : (b 1 2 : LocalZ (Pair covU 1 2)).1 ⟨(0, 2), ⟨hp.1.2, hp.2⟩⟩ =
      (b 1 2 : LocalZ (Pair covU 1 2)).1 ⟨(0, -2), ⟨hm.1.2, hm.2⟩⟩ :=
    localZ_12 (b 1 2) ⟨hp.1.2, hp.2⟩ ⟨hm.1.2, hm.2⟩
  have h02 : (b 0 2 : LocalZ (Pair covU 0 2)).1 ⟨(0, 2), ⟨hp.1.1, hp.2⟩⟩ =
      (b 0 2 : LocalZ (Pair covU 0 2)).1 ⟨(0, -2), ⟨hm.1.1, hm.2⟩⟩ :=
    localZ_02 (b 0 2) ⟨hp.1.1, hp.2⟩ ⟨hm.1.1, hm.2⟩
  have h01 : (b 0 1 : LocalZ (Pair covU 0 1)).1 ⟨(0, 2), hp.1⟩ =
      (b 0 1 : LocalZ (Pair covU 0 1)).1 ⟨(0, -2), hm.1⟩ :=
    localZ_01 (b 0 1) hp.1 hm.1
  have hc_p : (cocycleC 0 1 2 : LocalZ (Triple covU 0 1 2)).1 ⟨(0, 2), hp⟩ = 1 := by
    change sign3 0 1 2 * (if (0 : ℝ) < 2 then 1 else 0) = 1
    norm_num [sign3]
  have hc_m : (cocycleC 0 1 2 : LocalZ (Triple covU 0 1 2)).1 ⟨(0, -2), hm⟩ = 0 := by
    change sign3 0 1 2 * (if (0 : ℝ) < -2 then 1 else 0) = 0
    norm_num [sign3]
  have heq : (b 1 2 : LocalZ (Pair covU 1 2)).1 ⟨(0, 2), ⟨hp.1.2, hp.2⟩⟩ -
      (b 0 2 : LocalZ (Pair covU 0 2)).1 ⟨(0, 2), ⟨hp.1.1, hp.2⟩⟩ +
      (b 0 1 : LocalZ (Pair covU 0 1)).1 ⟨(0, 2), hp.1⟩ = 1 :=
    hbp.trans hc_p
  have heq' : (b 1 2 : LocalZ (Pair covU 1 2)).1 ⟨(0, -2), ⟨hm.1.2, hm.2⟩⟩ -
      (b 0 2 : LocalZ (Pair covU 0 2)).1 ⟨(0, -2), ⟨hm.1.1, hm.2⟩⟩ +
      (b 0 1 : LocalZ (Pair covU 0 1)).1 ⟨(0, -2), hm.1⟩ = 0 :=
    hbm.trans hc_m
  omega

end OMA.P_mo_462309

open OMA.P_mo_462309

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462309.main) := by
  intro hmain
  exact not_coboundary_cocycleC
    (hmain Plane constZSheaf (Fin 3) (Fin 2) covU covV coverU coverV refMap refMap_le
      cocycleC cocycleC_isCocycle ⟨0, refine_cocycleC_eq_zero⟩)
