import OMAStatements.S_giansiracusa_tropical_linear_space_dual
import Mathlib

open OMA.S_giansiracusa_tropical_linear_space_dual

namespace BendProof

noncomputable section

open Finset

variable {E : Type*}

lemma factor {x : 𝕋} (hx : x ≠ 0) (y : 𝕋) : ∃ t : 𝕋, t * x = y := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    (show x.untrop ≠ ⊤ from fun e => hx (Tropical.untrop_injective e))
  have he : Tropical.trop (r : WithTop ℝ) = x := congrArg Tropical.trop hr
  have hi : Tropical.trop ((-r : ℝ) : WithTop ℝ) * x = 1 := by
    rw [← he]
    apply Tropical.untrop_injective
    simp
  exact ⟨y * Tropical.trop ((-r : ℝ) : WithTop ℝ), by rw [mul_assoc, hi, mul_one]⟩

lemma mono {x y : 𝕋} (t : 𝕋) (h : x ≤ y) : t * x ≤ t * y := by
  rw [← Tropical.add_eq_left_iff, ← mul_add, Tropical.add_eq_left h]

lemma cancel {x a b : 𝕋} (hx : x ≠ 0) (h : a * x ≤ b * x) : a ≤ b := by
  obtain ⟨t, ht⟩ := factor hx 1
  have hh := mono t h
  rwa [mul_left_comm t a, mul_left_comm t b, ht, mul_one, mul_one] at hh

lemma nz {x y : 𝕋} (h : x ≤ y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hy (le_antisymm (Tropical.le_zero _) h)

lemma lower {s : Finset E} {f : E → 𝕋} {b : 𝕋} (h : ∀ i ∈ s, b ≤ f i) :
    b ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Tropical.le_zero b
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact le_min (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma upper {s : Finset E} (f : E → 𝕋) {i : E} (hi : i ∈ s) :
    ∑ j ∈ s, f j ≤ f i := by
  classical
  rw [← add_sum_erase _ _ hi]
  exact min_le_left _ _

lemma attained {s : Finset E} (f : E → 𝕋) {b : 𝕋} (hb : b ≠ 0)
    (h : ∑ i ∈ s, f i ≤ b) : ∃ i ∈ s, f i ≤ b := by
  have hs : s.Nonempty := by
    by_contra! he
    rw [he, sum_empty] at h
    exact nz h hb rfl
  obtain ⟨i, hi, hm⟩ := exists_min_image s f hs
  exact ⟨i, hi, (lower hm).trans h⟩

variable [Fintype E]

/-- Every finite value of a linear functional has a supporting coordinate. -/
lemma witness (V : Submodule 𝕋 (E → 𝕋)) (f : Module.Dual 𝕋 V)
    (x : V) (hx : f x ≠ 0) :
    ∃ i : E, ∀ y : V, y.val i ≤ x.val i → f y ≤ f x := by
  by_contra! h
  choose y hy hf using h
  have he : (∑ i, y i) + x = ∑ i, y i := by
    apply Subtype.ext
    funext j
    simp only [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply]
    exact Tropical.add_eq_left ((upper (fun i => (y i).val j) (mem_univ j)).trans (hy j))
  have hl := congrArg f he
  rw [map_add, map_sum] at hl
  obtain ⟨i, _, hi⟩ := attained (fun i => f (y i)) hx (Tropical.add_eq_left_iff.mp hl)
  exact (hf i).not_ge hi

/-- Linear functionals on tropical submodules extend to the ambient free module. -/
lemma extend (V : Submodule 𝕋 (E → 𝕋)) (f : Module.Dual 𝕋 V) :
    ∃ a : E → 𝕋, ∀ x : V, ∑ i, a i * x.val i = f x := by
  classical
  let P (i : E) (t : 𝕋) := ∀ y : V, f y ≤ t * y.val i
  have tight (i : E) (x : V) (hx : f x ≠ 0)
      (hw : ∀ y : V, y.val i ≤ x.val i → f y ≤ f x) :
      ∃ t, P i t ∧ (∀ u, P i u → t ≤ u) ∧ t * x.val i = f x := by
    have hi : x.val i ≠ 0 := by
      intro e
      have h0 := hw 0 (by rw [e]; exact Tropical.le_zero _)
      rw [map_zero] at h0
      exact nz h0 hx rfl
    obtain ⟨t, ht⟩ := factor hi (f x)
    refine ⟨t, ?_, fun u hu => cancel hi (ht.le.trans (hu x)), ht⟩
    intro y
    by_cases ey : y.val i = 0
    · rw [ey, mul_zero]; exact Tropical.le_zero _
    obtain ⟨r, hr⟩ := factor ey (x.val i)
    have hr0 : r ≠ 0 := fun e => hi (by rw [← hr, e, zero_mul])
    have hl := hw (r • y) (le_of_eq hr)
    rw [map_smul, smul_eq_mul, ← ht, ← hr, ← mul_assoc, mul_comm t r, mul_assoc] at hl
    apply cancel hr0
    rw [mul_comm _ r, mul_comm _ r]
    exact hl
  have best (i : E) : ∃ t, P i t ∧ ∀ u, P i u → (∀ v, P i v → u ≤ v) → t = u := by
    by_cases h : ∃ u, P i u ∧ ∀ v, P i v → u ≤ v
    · obtain ⟨u, hu, hm⟩ := h
      exact ⟨u, hu, fun v hv hv' => le_antisymm (hm v hv) (hv' u hu)⟩
    exact ⟨0, fun y => by rw [zero_mul]; exact Tropical.le_zero _,
      fun u hu hm => (h ⟨u, hu, hm⟩).elim⟩
  choose a ha hb using best
  refine ⟨a, fun x => le_antisymm ?_ (lower fun i _ => ha i x)⟩
  by_cases hx : f x = 0
  · rw [hx]; exact Tropical.le_zero _
  obtain ⟨i, hi⟩ := witness V f x hx
  obtain ⟨t, ht, hm, he⟩ := tight i x hx hi
  refine (upper (fun j => a j * x.val j) (mem_univ i)).trans ?_
  rw [hb i t ht hm, he]

variable [DecidableEq E] (M : ValuatedMatroid E)

def testVec (H : Finset E) (i : E) : 𝕋 :=
  if i ∈ H then 0 else M.p (insert i H)

/-- Valuated basis exchange gives the circuit bend equations for each test vector. -/
lemma test_mem (H : Finset E) : testVec M H ∈ tropicalLinearSpace M := by
  simp only [tropicalLinearSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  intro S _ i hi
  let c := circuitVector M S
  let d := testVec M H
  let o := omitTerm c i
  change ∑ j, c j * d j = ∑ j, o j * d j
  have off (j : E) (hj : j ≠ i) : o j = c j := Function.update_of_ne hj _ _
  apply le_antisymm
  · apply lower
    intro j _
    by_cases hj : j = i
    · subst j
      have ho : o i = 0 := Function.update_self ..
      rw [ho, zero_mul]
      exact Tropical.le_zero _
    rw [off j hj]
    exact upper (fun k => c k * d k) (mem_univ j)
  apply lower
  intro j _
  by_cases hj : j = i
  · subst j
    by_cases hz : c i * d i = 0
    · rw [hz]; exact Tropical.le_zero _
    have hih : i ∉ H := by
      intro he
      exact hz (by simp [d, testVec, he])
    simp only [c, d, circuitVector, testVec, if_pos hi, if_neg hih] at hz ⊢
    obtain ⟨hb, ha⟩ := not_or.mp (mt Tropical.mul_eq_zero_iff.mpr hz)
    obtain ⟨k, hk, h⟩ := M.exchange (insert i H) (S.erase i) ha hb i
      (mem_sdiff.mpr ⟨mem_insert_self .., by simp⟩)
    obtain ⟨hkS, hkH⟩ := mem_sdiff.mp hk
    obtain ⟨hne, hmem⟩ := mem_erase.mp hkS
    have hn : k ∉ H := fun e => hkH (mem_insert_of_mem e)
    rw [erase_insert hih, erase_right_comm, insert_erase (mem_erase.mpr ⟨Ne.symm hne, hi⟩),
      mul_comm, mul_comm (M.p (insert i H))] at h
    refine (upper (fun k => o k * d k) (mem_univ k)).trans ?_
    rw [off k hne]
    simpa only [c, d, circuitVector, testVec, if_pos hmem, if_neg hn] using h
  refine (upper (fun k => o k * d k) (mem_univ j)).trans ?_
  rw [off j hj]

/-- Among bases containing `j`, first minimize the number of infinite
coefficients, then minimize the weighted basis valuation. -/
lemma optimal (a : E → 𝕋) (j : E) (hj : ∃ B, j ∈ B ∧ M.p B ≠ 0) :
    ∃ B, j ∈ B ∧ M.p B ≠ 0 ∧
      ∀ k ∉ B, a k ≠ 0 → ∀ i ∈ B, i ≠ j →
        a i * M.p B ≤ a k * M.p (insert k (B.erase i)) := by
  classical
  let z (i : E) : ℕ := if a i = 0 then 1 else 0
  let w (i : E) : 𝕋 := if a i = 0 then 1 else a i
  let n (B : Finset E) := ∑ i ∈ B, z i
  let cost (B : Finset E) := (∏ i ∈ B, w i) * M.p B
  let F := univ.filter (fun B : Finset E => j ∈ B ∧ M.p B ≠ 0)
  have memF (B : Finset E) : B ∈ F ↔ j ∈ B ∧ M.p B ≠ 0 := by simp [F]
  obtain ⟨A, hA, hn⟩ := exists_min_image F n (by
    obtain ⟨B, hB⟩ := hj
    exact ⟨B, (memF B).mpr hB⟩)
  let G := F.filter fun B => n B = n A
  obtain ⟨B, hB, hc⟩ := exists_min_image G cost ⟨A, mem_filter.mpr ⟨hA, rfl⟩⟩
  obtain ⟨hF, hN⟩ := mem_filter.mp hB
  obtain ⟨hjb, hb⟩ := (memF B).mp hF
  refine ⟨B, hjb, hb, ?_⟩
  intro k hk hak i hi hij
  let D := insert k (B.erase i)
  by_cases hd : M.p D = 0
  · rw [show M.p (insert k (B.erase i)) = 0 from hd, mul_zero]
    exact Tropical.le_zero _
  have hdf : D ∈ F := (memF D).mpr
    ⟨mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hij, hjb⟩), hd⟩
  have hke : k ∉ B.erase i := fun e => hk (mem_erase.mp e).2
  have hnd : n D = ∑ l ∈ B.erase i, z l := by
    unfold n D
    rw [sum_insert hke, show z k = 0 by simp [z, hak], zero_add]
  have hnb : n B = z i + ∑ l ∈ B.erase i, z l := (add_sum_erase _ _ hi).symm
  have hai : a i ≠ 0 := by
    intro he
    have hh := hn D hdf
    rw [← hN, hnb, hnd, show z i = 1 by simp [z, he]] at hh
    omega
  have hdg : D ∈ G := mem_filter.mpr ⟨hdf, by
    rw [← hN, hnb, hnd, show z i = 0 by simp [z, hai], zero_add]⟩
  have hh := hc D hdg
  have hw : (∏ l ∈ B.erase i, w l) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro l _
    unfold w
    split
    · exact one_ne_zero
    · assumption
  have hwb : ∏ l ∈ B, w l = w i * ∏ l ∈ B.erase i, w l :=
    (mul_prod_erase _ _ hi).symm
  unfold cost at hh
  rw [hwb, show (∏ l ∈ D, w l) = w k * ∏ l ∈ B.erase i, w l from prod_insert hke,
    show w i = a i by simp [w, hai], show w k = a k by simp [w, hak],
    mul_right_comm, mul_right_comm (a k)] at hh
  exact cancel hw hh

def proj : (E → 𝕋) →ₗ[𝕋] bendQuotient M where
  toFun := classOf M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype E] in
lemma absorb_bend (a : E → 𝕋) (j : E) (b : 𝕋) (S : Finset E)
    (hs : S.card = M.rank + 1) (hj : j ∈ S) (hc : circuitVector M S j ≠ 0)
    (h : ∀ i, i ≠ j → a i * circuitVector M S j ≤ b * circuitVector M S i) :
    proj M (a + Pi.single j b) = proj M a := by
  let c := circuitVector M S
  obtain ⟨t, ht⟩ := factor hc b
  have he : proj M c = proj M (omitTerm c j) := by
    apply Quotient.sound
    exact fun C hC => hC S hs j hj
  have ha (i : E) (hi : i ≠ j) : a i + t * c i = a i := by
    apply Tropical.add_eq_left
    apply cancel hc
    rw [mul_right_comm t, ht]
    exact h i hi
  have h1 : a + Pi.single j b = a + t • c := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = j
    · subst i
      rw [Pi.single_eq_same, ← ht]
    rw [Pi.single_eq_of_ne hi, add_zero, ha i hi]
  have h2 : a + t • omitTerm c j = a := by
    funext i
    by_cases hi : i = j
    · subst i; simp [omitTerm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, omitTerm, Function.update_of_ne hi]
    exact ha i hi
  rw [h1, map_add, map_smul, he, ← map_smul, ← map_add, h2]

lemma cross {u v w x y z : 𝕋} (hz : z ≠ 0) (h : u * z ≤ v * w)
    (h' : v * x ≤ y * z) : u * x ≤ y * w := by
  apply cancel hz
  calc
    u * x * z = x * (u * z) := by ac_rfl
    _ ≤ x * (v * w) := mono _ h
    _ = w * (v * x) := by ac_rfl
    _ ≤ w * (y * z) := mono _ h'
    _ = y * w * z := by ac_rfl

/-- A term dominated by a form on the tropical linear space can be
absorbed using a circuit bend. -/
lemma absorb (a : E → 𝕋) (j : E) (b : 𝕋)
    (h : ∀ x : tropicalLinearSpace M, ∑ i, a i * x.val i ≤ b * x.val j) :
    proj M (a + Pi.single j b) = proj M a := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases hj : ∃ B, j ∈ B ∧ M.p B ≠ 0
  · obtain ⟨B, hjb, hB, ho⟩ := optimal M a j hj
    let d := testVec M (B.erase j)
    have hd : d j = M.p B := by simp [d, testVec, insert_erase hjb]
    have hl : ∑ i, a i * d i ≤ b * M.p B := by
      rw [← hd]
      exact h ⟨d, test_mem M _⟩
    obtain ⟨k, _, hk⟩ := attained (fun i => a i * d i) (mul_ne_zero hb hB) hl
    obtain ⟨hak, hdk⟩ :=
      not_or.mp (mt Tropical.mul_eq_zero_iff.mpr (nz hk (mul_ne_zero hb hB)))
    by_cases hkj : k = j
    · subst k
      rw [hd] at hk
      have he : a + Pi.single j b = a := by
        funext i
        by_cases hi : i = j
        · subst i; rw [Pi.add_apply, Pi.single_eq_same, Tropical.add_eq_left (cancel hB hk)]
        simp [hi]
      rw [he]
    have hkb : k ∉ B := by
      intro he
      exact hdk (if_pos (mem_erase.mpr ⟨hkj, he⟩))
    let S := insert k B
    have hs : S.card = M.rank + 1 := by
      unfold S
      rw [card_insert_of_notMem hkb, M.basisCard B hB]
    have hc : circuitVector M S j = d k := by
      simp [S, circuitVector, d, testVec, hjb, hkb, erase_insert_of_ne hkj]
    refine absorb_bend M a j b S hs (mem_insert_of_mem hjb) (hc.symm ▸ hdk) ?_
    intro i hij
    rw [hc]
    apply cross hB _ hk
    by_cases hik : i = k
    · subst i; simp [circuitVector, S, hkb]
    by_cases hi : i ∈ B
    · simpa [S, circuitVector, hi, erase_insert_of_ne (Ne.symm hik)] using
        ho k hkb hak i hi hij
    simp [S, circuitVector, hik, hi]
  obtain ⟨B, hB⟩ := M.hasBasis
  have hn : j ∉ B := fun he => hj ⟨B, he, hB⟩
  refine absorb_bend M a j b (insert j B) (by rw [card_insert_of_notMem hn, M.basisCard B hB])
    (mem_insert_self ..) (by simpa [circuitVector, hn] using hB) ?_
  intro i hi
  have he : M.p ((insert j B).erase i) = 0 := by
    by_contra ht
    exact hj ⟨_, mem_erase.mpr ⟨Ne.symm hi, mem_insert_self ..⟩, ht⟩
  simp [circuitVector, he]

lemma absorb_all (a b : E → 𝕋)
    (h : ∀ x : tropicalLinearSpace M, ∑ i, a i * x.val i = ∑ i, b i * x.val i) :
    proj M (a + b) = proj M a := by
  have aux (s : Finset E) : proj M (a + ∑ j ∈ s, Pi.single j (b j)) = proj M a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have he := absorb M a j (b j) (fun x => (h x).le.trans
        (upper (fun i => b i * x.val i) (mem_univ j)))
      rw [sum_insert hj, ← add_assoc, map_add, he, ← map_add, ih]
  simpa only [univ_sum_single] using aux univ

def evalForm (a : E → 𝕋) : Module.Dual 𝕋 (tropicalLinearSpace M) :=
  (dotProductEquiv 𝕋 E a).comp (tropicalLinearSpace M).subtype

lemma wellDefined (a b : E → 𝕋) (h : (bendCongruence M).r a b) :
    evalForm M a = evalForm M b := by
  let C : ModuleCon 𝕋 (E → 𝕋) :=
    { r := fun u v => evalForm M u = evalForm M v
      iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      add' := by
        intro u v w z huv hwz
        unfold evalForm at *
        rw [map_add, map_add, LinearMap.add_comp, LinearMap.add_comp, huv, hwz]
      smul := by
        intro t u v huv
        unfold evalForm at *
        rw [map_smul, map_smul, LinearMap.smul_comp, LinearMap.smul_comp, huv] }
  apply h C
  intro S hs i hi
  change evalForm M _ = evalForm M _
  ext x
  have hx := x.property
  simp only [tropicalLinearSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus] at hx
  exact hx S hs i hi

def evaluate : bendQuotient M →ₗ[𝕋] Module.Dual 𝕋 (tropicalLinearSpace M) where
  toFun := Quotient.lift (evalForm M) (wellDefined M)
  map_add' := by
    rintro ⟨a⟩ ⟨b⟩
    change evalForm M (a + b) = evalForm M a + evalForm M b
    rw [evalForm, map_add, LinearMap.add_comp]
    rfl
  map_smul' := by
    rintro r ⟨a⟩
    change evalForm M (r • a) = r • evalForm M a
    rw [evalForm, map_smul, LinearMap.smul_comp]
    rfl

lemma bijective : Function.Bijective (evaluate M) := by
  constructor
  · rintro ⟨a⟩ ⟨b⟩ hab
    have h (x : tropicalLinearSpace M) : ∑ i, a i * x.val i = ∑ i, b i * x.val i :=
      DFunLike.congr_fun hab x
    change proj M a = proj M b
    rw [← absorb_all M a b h, add_comm, absorb_all M b a (fun x => (h x).symm)]
  · intro f
    obtain ⟨a, ha⟩ := extend (tropicalLinearSpace M) f
    exact ⟨classOf M a, LinearMap.ext ha⟩

end

end BendProof

theorem OMA.solution : type_of% @OMA.S_giansiracusa_tropical_linear_space_dual.main := by
  intro E _ _ M
  exact ⟨LinearEquiv.ofBijective (BendProof.evaluate M) (BendProof.bijective M),
    fun _ _ => rfl⟩
