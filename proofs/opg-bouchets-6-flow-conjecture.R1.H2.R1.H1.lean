import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1_H2_R1

-- Step opg-bouchets-6-flow-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction opg-bouchets-6-flow-conjecture.R1.H2.R1
-- Credit: @zepedroc
-- H1 := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)     (inSrc inTgt : E → Bool),     Fintype.card V = 3 → (∃ e, inSrc e = inTgt e) →     (∃ e : E, ∀ e' : E, e' ≠ e →       ¬ (src e' = src e ∧ tgt e' = tgt e ∧ inSrc e' = inSrc e ∧ inTgt e' = inTgt e)) →     (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt inSrc inTgt k φ) →       ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

namespace BouchetThree

private def column (j : Fin 9) : Fin 3 → ℤ :=
  ![![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, -1, 0], ![1, 1, 0],
    ![1, 0, -1], ![1, 0, 1], ![0, 1, -1], ![0, 1, 1]] j

private def totalAt (x : Fin 9 → ℤ) (v : Fin 3) : ℤ :=
  ∑ j : Fin 9, column j v * x j

private def maskOf (p : Fin 9 → Bool) : BitVec 9 :=
  (BitVec.ofBoolListLE (List.ofFn p)).cast (by simp)

private theorem maskOf_bit (p : Fin 9 → Bool) (j : Fin 9) :
    (maskOf p).getLsbD j.val = p j := by
  simp only [maskOf, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos j.isLt, Option.getD_some]

-- Each entry packs nine integer totals as base-seven digits, with 3 added to each total.
-- A block gives the entries for the 32 consecutive masks with the given high four bits.
private def packedTotals : ℕ → List ℕ
  | 0 => [20176803, 20176803, 20176803, 20176803, 20176803, 20176803, 20176803, 20176803,
      20176803, 20176803, 20176803, 20177495, 20176803, 20176803, 20176803, 20177495,
      20176803, 20176803, 20176803, 20181597, 20176803, 20176803, 20176803, 20181597,
      20176803, 20179546, 20178854, 20184340, 20176803, 20179546, 20178854, 20184340]
  | 1 => [20176803, 20176803, 20176803, 20176803, 20176803, 20210465, 20176803, 20210465,
      20176803, 20176803, 20176803, 20177495, 20176803, 20210465, 20209773, 20211157,
      20176803, 20176803, 20176803, 20181597, 20176803, 20210465, 20147935, 20215259,
      20176803, 20179546, 20178854, 20184340, 20145884, 20213208, 20149986, 20212516]
  | 2 => [20176803, 20176803, 20176803, 20176803, 20176803, 20412051, 20176803, 20412051,
      20176803, 20176803, 20176803, 20177495, 20176803, 20412051, 20411359, 20412743,
      20176803, 20176803, 20176803, 20181597, 20176803, 20412051, 19946349, 20416845,
      20176803, 20179546, 20178854, 20184340, 20409308, 20414794, 20413410, 20414102]
  | 3 => [20176803, 20311258, 20176803, 20311258, 20277596, 20546506, 20277596, 20546506,
      20176803, 20311258, 20310566, 20311950, 20277596, 20546506, 20512152, 20278288,
      20176803, 20311258, 20047142, 20316052, 20277596, 20546506, 20248728, 20282390,
      20308515, 20314001, 20312617, 20313309, 20510101, 20280339, 20279647, 20548557]
  | 4 => [20176803, 20176803, 20176803, 20176803, 20176803, 20176803, 21823931, 21823931,
      20176803, 20176803, 20176803, 20177495, 20176803, 21824623, 21823931, 18530367,
      20176803, 20176803, 20176803, 20181597, 20176803, 18534469, 21823931, 21828725,
      20176803, 20179546, 20178854, 20184340, 18531726, 18537212, 21825982, 21826674]
  | 5 => [20176803, 20176803, 20176803, 18563337, 20176803, 20210465, 21823931, 21857593,
      19369724, 19369724, 19369724, 19370416, 19369724, 21017544, 21016852, 19404078,
      20176803, 19372467, 20985933, 19377261, 19338805, 19406129, 22633061, 21019595,
      19369724, 20986625, 19371775, 19374518, 17724647, 19341548, 19340856, 19339497]
  | 6 => [20176803, 20176803, 20176803, 22059179, 20176803, 20412051, 21823931, 18764923,
      20176803, 21118337, 21117645, 21119029, 19470517, 21353585, 22764773, 19471209,
      21115594, 21115594, 21115594, 21120388, 21115594, 19473260, 20885140, 21355636,
      21115594, 19240755, 19240063, 21116286, 21348099, 20885832, 19472568, 19475311]
  | 7 => [20176803, 20311258, 21924724, 22193634, 20277596, 20546506, 21723138, 21958386,
      19369724, 19504179, 19503487, 21252100, 21084675, 19604972, 21218438, 21151307,
      21115594, 21250049, 22863515, 19502128, 21216387, 21149256, 21086726, 21221181,
      18430933, 19509665, 21926775, 21927467, 18632519, 18666181, 21955643, 21961129]
  | 8 => [20176803, 20176803, 20176803, 20176803, 20176803, 20176803, 31706349, 31706349,
      20176803, 20176803, 20176803, 20177495, 20176803, 31707041, 31706349, 8647949,
      20176803, 20176803, 20176803, 20181597, 20176803, 8652051, 31706349, 31711143,
      20176803, 20179546, 20178854, 20184340, 31704298, 31709784, 31708400, 31709092]
  | 9 => [20176803, 20176803, 20176803, 31740011, 20176803, 20210465, 31706349, 8680919,
      20176803, 25958753, 25958061, 25959445, 25925091, 25992415, 37487607, 14429207,
      25956010, 25956010, 25956010, 25960804, 25956010, 14431258, 25927142, 25994466,
      25956010, 14400339, 14399647, 25956702, 37483505, 25927834, 14430566, 25929885]
  | 10 => [20176803, 20176803, 20176803, 8882505, 20176803, 20412051, 31706349, 31941597,
      14529308, 14529308, 14529308, 14530000, 14529308, 26059546, 26058854, 14765248,
      20176803, 14532051, 25826349, 14536845, 26056803, 14767299, 37355895, 26061597,
      14529308, 25827041, 14531359, 14534102, 14761813, 14299546, 14298854, 26057495]
  | 11 => [20176803, 20311258, 31605556, 31874466, 20277596, 20546506, 31807142, 31840804,
      14529308, 14663763, 14663071, 26092516, 14630101, 14562970, 25857268, 26193309,
      25956010, 26090465, 37384763, 14661712, 14498389, 26191258, 25725556, 25860011,
      8750101, 14669249, 31607607, 31608299, 31805091, 31838753, 31838061, 31843547]
  | 12 => [20176803, 20176803, 26765140, 26765140, 25118012, 25118012, 38294686, 38294686,
      20176803, 26765832, 26765140, 13589158, 25118012, 36648250, 38294686, 25118704,
      20176803, 13593260, 26765140, 26769934, 25118012, 23475678, 38294686, 25122806,
      13590517, 13596003, 26767191, 26767883, 23472935, 25120755, 25120063, 25125549]
  | 13 => [20176803, 25151674, 26765140, 38328348, 25118012, 15269256, 38294686, 26798802,
      19369724, 24344595, 27572219, 32547090, 24310933, 30899962, 30899270, 27605881,
      25956010, 30930881, 32544347, 12784130, 30897219, 24313676, 27603138, 30902013,
      25148931, 25154417, 32548449, 25153725, 25087093, 13624179, 26734221, 26801545]
  | 14 => [20176803, 15470842, 26765140, 28647516, 25118012, 25353260, 38294686, 27000388,
      14529308, 9823347, 32412635, 27706674, 30765507, 16177128, 16176436, 32647883,
      21115594, 16409633, 27703931, 7943714, 24179221, 9590842, 32645140, 16179179,
      15468099, 15473585, 27708033, 15472893, 25350517, 13825765, 26997645, 27003131]
  | 15 => [15336387, 15605297, 28513061, 26899595, 25218805, 25252467, 26865933, 27134843,
      13722229, 26900287, 26898903, 15337079, 24512519, 26866625, 25251775, 25253159,
      26894801, 13727715, 26635479, 15341181, 31098805, 13694053, 24988351, 25257261,
      13853941, 13724972, 26896852, 26902338, 25249724, 25255210, 26867984, 25254518]
  | _ => []

private def boundedTotals (m : BitVec 9) (j : Fin 9) : ℤ :=
  let code := (packedTotals (m.toNat / 32)).getD (m.toNat % 32) 0
  ((code / 7 ^ j.val % 7 : ℕ) : ℤ) - 3

private theorem boundedTotals_range (m : BitVec 9) (j : Fin 9) :
    -3 ≤ boundedTotals m j ∧ boundedTotals m j ≤ 3 := by
  dsimp only [boundedTotals]
  have h := Nat.mod_lt ((packedTotals (m.toNat / 32)).getD (m.toNat % 32) 0 / 7 ^ j.val)
    (by decide : 0 < 7)
  omega

-- The first nonzero entry is 1. These are all the nonzero rows in {-1, 0, 1}³ up to sign.
private def dualRow (i : Fin 13) : Fin 3 → ℤ :=
  ![![1, -1, -1], ![1, -1, 0], ![1, -1, 1], ![1, 0, -1], ![1, 0, 0], ![1, 0, 1],
    ![1, 1, -1], ![1, 1, 0], ![1, 1, 1], ![0, 1, -1], ![0, 1, 0], ![0, 1, 1], ![0, 0, 1]] i

private def dualDot (i : Fin 13) (j : Fin 9) : ℤ :=
  ∑ v : Fin 3, dualRow i v * column j v

private def dualMask (i : Fin 13) : BitVec 9 :=
  ![303, 491, 207, 445, 121, 477, 183, 499, 343, 254, 410, 382, 484] i

private theorem dualMask_spec : ∀ (i : Fin 13) (j : Fin 9),
    (dualMask i).getLsbD j.val = true ↔ dualDot i j ≠ 0 := by decide

private def unitMask (j : Fin 9) : BitVec 9 := BitVec.ofNat 9 (2 ^ j.val)

private theorem unitMask_bit : ∀ (j k : Fin 9),
    (unitMask j).getLsbD k.val = true ↔ j = k := by decide

-- A zero total on a present column must be certified by a dual row that isolates it.
private def Certificate (m : BitVec 9) : Prop :=
  (∀ v, totalAt (boundedTotals m) v = 0) ∧
  (∀ j : Fin 9, (m.getLsbD j.val = false → boundedTotals m j = 0) ∧
    (m.getLsbD j.val = true → boundedTotals m j = 0 →
      ∃ i : Fin 13, dualMask i &&& m = unitMask j))

private instance (m : BitVec 9) : Decidable (Certificate m) := by
  unfold Certificate
  infer_instance

private def blockMask (hi : Fin 16) (lo : Fin 32) : BitVec 9 :=
  BitVec.ofNat 9 (hi.val * 32 + lo.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certificateBlock (hi : Fin 16) : ∀ lo : Fin 32, Certificate (blockMask hi lo) := by
  fin_cases hi <;> decide +kernel

private theorem certificate (m : BitVec 9) : Certificate m := by
  have hm : m.toNat < 512 := m.isLt
  let hi : Fin 16 := ⟨m.toNat / 32, by omega⟩
  let lo : Fin 32 := ⟨m.toNat % 32, Nat.mod_lt _ (by decide)⟩
  have h : blockMask hi lo = m := by
    have hsplit : hi.val * 32 + lo.val = m.toNat := by dsimp [hi, lo]; omega
    simp [blockMask, hsplit]
  rw [← h]
  exact certificateBlock hi lo

private theorem forcedZero {m : BitVec 9} {x : Fin 9 → ℤ}
    (hzero : ∀ j : Fin 9, m.getLsbD j.val = false → x j = 0)
    (hker : ∀ v, totalAt x v = 0) {j : Fin 9} (i : Fin 13)
    (hisolate : dualMask i &&& m = unitMask j) : x j = 0 := by
  have hterm : ∀ k : Fin 9, (dualDot i k ≠ 0 ∧ m.getLsbD k.val = true) ↔ j = k := by
    intro k
    rw [← dualMask_spec, ← Bool.and_eq_true, ← BitVec.getLsbD_and, hisolate, unitMask_bit]
  have hdot : (∑ k : Fin 9, dualDot i k * x k) = 0 := by
    simp_rw [dualDot, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    change (∑ v : Fin 3, dualRow i v * totalAt x v) = 0
    simp [hker]
  rw [Finset.sum_eq_single j] at hdot
  · exact (mul_eq_zero.mp hdot).resolve_left ((hterm j).mpr rfl).1
  · intro k _ hne
    by_cases h : m.getLsbD k.val = true
    · have hdotzero : dualDot i k = 0 := by
        by_contra hnz
        exact hne ((hterm k).mp ⟨hnz, h⟩).symm
      simp [hdotzero]
    · simp [hzero k (Bool.eq_false_iff.mpr h)]
  · simp

-- Preserve every nonzero coordinate of the input while keeping absent columns zero.
private theorem compress (p : Fin 9 → Bool) (x : Fin 9 → ℤ)
    (hzero : ∀ j, p j = false → x j = 0) (hker : ∀ v, totalAt x v = 0) :
    ∃ y : Fin 9 → ℤ, (∀ v, totalAt y v = 0) ∧
      ∀ j, (-3 ≤ y j ∧ y j ≤ 3) ∧ (p j = false → y j = 0) ∧ (x j ≠ 0 → y j ≠ 0) := by
  let m := maskOf p
  have hm (j : Fin 9) : m.getLsbD j.val = p j := maskOf_bit p j
  obtain ⟨hconserve, hcert⟩ := certificate m
  refine ⟨boundedTotals m, hconserve, fun j => ⟨boundedTotals_range m j, ?_, ?_⟩⟩
  · simpa only [hm] using (hcert j).1
  · intro hx hy
    have hactive : m.getLsbD j.val = true := by
      rw [hm, ← Bool.not_eq_false]
      exact fun h => hx (hzero j h)
    obtain ⟨i, hi⟩ := (hcert j).2 hactive hy
    exact hx (forcedZero (fun k hk => hzero k ((hm k).symm ▸ hk)) hker i hi)

open OMA.S_opg_bouchets_6_flow_conjecture (IsNowhereZeroFlow sgn)
open OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1
  (conservation_eq realize_signed_finset)

private def edgeKind (s t : Fin 3) (bs bt : Bool) : Option (Fin 9) :=
  if s = t then
    if bs = bt then some (s.castLE (by decide)) else none
  else if s ≠ 2 ∧ t ≠ 2 then some (if bs = bt then 4 else 3)
  else if s = 0 ∨ t = 0 then some (if bs = bt then 6 else 5)
  else some (if bs = bt then 8 else 7)

private def edgeSign (s t : Fin 3) (bs bt : Bool) : ℤ :=
  if s ≤ t then sgn bs else sgn bt

private theorem edgeSign_cases : ∀ (s t : Fin 3) (bs bt : Bool),
    edgeSign s t bs bt = 1 ∨ edgeSign s t bs bt = -1 := by decide

private theorem column_cases : ∀ (s t : Fin 3) (bs bt : Bool) (v : Fin 3),
    (if s = v then sgn bs else 0) + (if t = v then sgn bt else 0) =
      (edgeKind s t bs bt).elim 0 (fun j => column j v) * edgeSign s t bs bt := by decide

-- The two-vertex proof by @lzvxck supplies the conservation identity, the bundle
-- realization lemma, and the idea of grouping columns up to sign.
private theorem finThreeSixFlow (E : Type) [Fintype E] (src tgt : E → Fin 3)
    (inSrc inTgt : E → Bool) (k : ℕ) (φ : E → ℤ)
    (hflow : IsNowhereZeroFlow src tgt inSrc inTgt k φ) :
    ∃ ψ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 ψ := by
  classical
  let kind (e : E) := edgeKind (src e) (tgt e) (inSrc e) (inTgt e)
  let sign (e : E) := edgeSign (src e) (tgt e) (inSrc e) (inTgt e)
  let bundle (j : Fin 9) := Finset.univ.filter (fun e => kind e = some j)
  let aggregate (f : E → ℤ) (j : Fin 9) := ∑ e ∈ bundle j, sign e * f e
  have hsign (e : E) : sign e = 1 ∨ sign e = -1 := edgeSign_cases _ _ _ _
  have memBundle (j : Fin 9) (e : E) : e ∈ bundle j ↔ kind e = some j := by simp [bundle]
  have conservation (f : E → ℤ) (v : Fin 3) :
      (∑ e ∈ Finset.univ.filter (fun e => src e = v), sgn (inSrc e) * f e) +
        (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), sgn (inTgt e) * f e) =
      totalAt (aggregate f) v := by
    rw [conservation_eq]
    simp_rw [totalAt, aggregate, Finset.mul_sum, bundle, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [column_cases]
    change (kind e).elim 0 (fun j => column j v) * sign e * f e = _
    cases kind e <;> simp [mul_assoc]
  let active (j : Fin 9) : Bool := decide ((bundle j).card ≠ 0)
  have inactive (j : Fin 9) : active j = false ↔ bundle j = ∅ := by simp [active]
  obtain ⟨y, hyker, hy⟩ := compress active (aggregate φ)
    (fun j h => by simp [aggregate, (inactive j).mp h])
    (fun v => (conservation φ v).symm.trans (hflow.2 v))
  have realization (j : Fin 9) :
      ∃ g : E → ℤ, (∀ e ∈ bundle j, g e ≠ 0 ∧ |g e| < (6 : ℕ)) ∧
        (∀ e ∉ bundle j, g e = 0) ∧ (∑ e ∈ bundle j, sign e * g e) = y j := by
    apply realize_signed_finset E (bundle j) sign (y j) (fun e _ => hsign e) (hy j).1
    · exact fun h => (hy j).2.1 ((inactive j).mpr (Finset.card_eq_zero.mp h))
    · intro hj
      apply (hy j).2.2
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hj
      simp only [aggregate, he, Finset.sum_singleton]
      have hne : sign e ≠ 0 := by rcases hsign e with h | h <;> simp [h]
      exact mul_ne_zero hne (hflow.1 e).1
  choose g hg using realization
  let ψ (e : E) := (kind e).elim 1 (fun j => g j e)
  have hψ (j : Fin 9) (e : E) (he : e ∈ bundle j) : ψ e = g j e := by
    simp [ψ, (memBundle j e).mp he]
  refine ⟨ψ, fun e => ?_, fun v => ?_⟩
  · cases h : kind e with
    | none => simp [ψ, h]
    | some j =>
      have he := (memBundle j e).mpr h
      rw [hψ j e he]
      exact (hg j).1 e he
  · have hagg : aggregate ψ = y := by
      funext j
      refine (Finset.sum_congr rfl (fun e he => congrArg (sign e * ·) (hψ j e he))).trans (hg j).2.2
    rw [conservation, hagg, hyker]

private theorem cardThreeSixFlow (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (inSrc inTgt : E → Bool) (hV : Fintype.card V = 3)
    (k : ℕ) (φ : E → ℤ) (hflow : IsNowhereZeroFlow src tgt inSrc inTgt k φ) :
    ∃ ψ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 ψ := by
  let label := Fintype.equivFinOfCardEq hV
  have relabel (n : ℕ) (f : E → ℤ) :
      IsNowhereZeroFlow (label ∘ src) (label ∘ tgt) inSrc inTgt n f ↔
        IsNowhereZeroFlow src tgt inSrc inTgt n f := by
    unfold IsNowhereZeroFlow
    refine and_congr_right fun _ => ?_
    constructor
    · intro h v
      simpa using h (label v)
    · intro h u
      obtain ⟨v, rfl⟩ := label.surjective u
      simpa using h v
  obtain ⟨ψ, hψ⟩ := finThreeSixFlow E (label ∘ src) (label ∘ tgt) inSrc inTgt k φ
    ((relabel k φ).mpr hflow)
  exact ⟨ψ, (relabel 6 ψ).mp hψ⟩

end BouchetThree

theorem OMA.solution : OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1.H1 := by
  intro V E _ _ _ src tgt inSrc inTgt hV _ _ h
  obtain ⟨k, φ, _, hflow⟩ := h
  exact BouchetThree.cardThreeSixFlow V E src tgt inSrc inTgt hV k φ hflow
