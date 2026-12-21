import OMAStatements.S_mo_275979

open OMA.S_mo_275979
open scoped Matrix

namespace OMA.P_mo_275979

noncomputable section

private def mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 1, 0; 1, 0, 0, 1; 0, 0, 0, -1; 0, 0, 1, 0]

private def T : V 4 →ₗ[ℝ] V 4 := Matrix.toLin' mat

private lemma T_apply (x : V 4) :
    T x = ![-x 1 + x 2, x 0 + x 3, -x 3, x 2] := by
  ext i
  fin_cases i <;>
    simp [T, mat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private def N : V 4 →ₗ[ℝ] V 4 := T * T + 1

private lemma N_apply (x : V 4) : N x = T (T x) + x := rfl

private lemma N_coords (x : V 4) : N x = ![-2 * x 3, 2 * x 2, 0, 0] := by
  rw [N_apply, T_apply (T x), T_apply x]
  ext i
  fin_cases i <;> simp <;> ring

private lemma N_sq (x : V 4) : N (N x) = 0 := by
  rw [N_coords (N x), N_coords x]
  ext i
  fin_cases i <;> simp

private lemma N_ne : N ≠ 0 := by
  intro h
  have q := congrArg (fun L : V 4 →ₗ[ℝ] V 4 => L (![0, 0, 1, 0]) 1) h
  change N (![0, 0, 1, 0]) 1 = 0 at q
  rw [N_coords] at q
  change (2 : ℝ) * 1 = 0 at q
  norm_num at q

private lemma no_eigen (x : V 4) (hx : x ≠ 0) (a : ℝ) : a • x ≠ T x := by
  intro h
  have hn : N x = (a * a + 1) • x := by
    rw [N_apply, ← h, map_smul, ← h, smul_smul, add_smul, one_smul]
  have hz := N_sq x
  rw [hn, map_smul, hn, smul_smul] at hz
  have hp : 0 < a * a + 1 := by nlinarith [sq_nonneg a]
  exact hx ((smul_eq_zero.mp hz).resolve_left (mul_ne_zero hp.ne' hp.ne'))

private def lineFrame (x : V 4) (hx : x ≠ 0) : Frame 4 1 :=
  ⟨fun _ => x, linearIndependent_unique_iff.mpr hx⟩

private def doubleFrame (v : Frame 4 1) : Frame 4 2 :=
  ⟨![v.1 0, T (v.1 0)], LinearIndependent.pair_iff' (v.2.ne_zero 0) |>.mpr
    (no_eigen _ (v.2.ne_zero 0))⟩

private lemma range_double (x y : V 4) :
    Set.range (![x, y] : Fin 2 → V 4) = {x, y} := by
  ext z
  simp [or_comm]

private lemma lineFrame_span (v : Frame 4 1) :
    (frameGrass v).1 = ℝ ∙ v.1 0 := by
  change Submodule.span ℝ (Set.range v.1) = _
  rw [Set.range_unique]
  rfl

private lemma frame_surj : Function.Surjective (frameGrass (n := 4) (k := 1)) := by
  intro U
  have hne : U.1 ≠ ⊥ := by
    intro he
    have h := U.2
    rw [he, finrank_bot] at h
    omega
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff U.1).mp hne
  refine ⟨lineFrame x hn, Subtype.ext ?_⟩
  rw [lineFrame_span]
  exact (eq_span_singleton_of_mem_of_finrank_eq_one U.2 hx hn).symm

private lemma plane_span (v : Frame 4 1) :
    (frameGrass v).1 ⊔ (frameGrass v).1.map T = (frameGrass (doubleFrame v)).1 := by
  rw [lineFrame_span, Submodule.map_span, Set.image_singleton, ← Submodule.span_union]
  change Submodule.span ℝ _ = Submodule.span ℝ (Set.range ![v.1 0, T (v.1 0)])
  rw [range_double, Set.singleton_union]

private def liftPlane (U : Grass 4 1) : Grass 4 2 :=
  ⟨U.1 ⊔ U.1.map T, by
    obtain ⟨v, rfl⟩ := frame_surj U
    rw [plane_span]
    exact (frameGrass (doubleFrame v)).2⟩

private lemma continuous_liftPlane : Continuous liftPlane := by
  apply continuous_coinduced_dom.mpr
  have h : liftPlane ∘ frameGrass = frameGrass ∘ doubleFrame := by
    funext v
    exact Subtype.ext (plane_span v)
  rw [h]
  apply continuous_coinduced_rng.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hc : Continuous (fun v : Frame 4 1 => v.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  fin_cases i
  · exact hc
  · exact T.continuous_of_finiteDimensional.comp hc

private abbrev A : Finset ℕ := {1}
private abbrev B : Finset ℕ := {1, 2}

private lemma subAB : A ⊆ B := by simp [A, B, Finset.singleton_subset_iff]

private def small (U : Grass 4 1) : Flag 4 A :=
  ⟨fun k => (Finset.mem_singleton.mp k.property).symm ▸ U,
    by
      intro i j hij
      have h : i = j := Subtype.ext
        ((Finset.mem_singleton.mp i.property).trans (Finset.mem_singleton.mp j.property).symm)
      subst j
      exact le_rfl⟩

private def bigEntry (U : Grass 4 1) (k : B) : Grass 4 k.val :=
  if h : k.val = 1 then h.symm ▸ U else
    (show 2 = k.val by
      have hk : k.val ∈ ({1, 2} : Finset ℕ) := k.property
      simp only [Finset.mem_insert, Finset.mem_singleton, h, false_or] at hk
      exact hk.symm) ▸ liftPlane U

private def oneB : B := ⟨1, by simp [B]⟩
private def twoB : B := ⟨2, by simp [B]⟩
private def oneA : A := ⟨1, by simp [A]⟩

private lemma B_cases (k : B) : k = oneB ∨ k = twoB := by
  have hk : k.val ∈ ({1, 2} : Finset ℕ) := k.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

private lemma big_one (U : Grass 4 1) : bigEntry U oneB = U := by
  simp [bigEntry, oneB]

private lemma big_two (U : Grass 4 1) : bigEntry U twoB = liftPlane U := by
  simp [bigEntry, twoB]

private def big (U : Grass 4 1) : Flag 4 B :=
  ⟨bigEntry U, by
    intro i j hij
    rcases B_cases i with rfl | rfl <;> rcases B_cases j with rfl | rfl
    · exact le_rfl
    · rw [big_one, big_two]
      exact le_sup_left
    · norm_num [oneB, twoB] at hij
    · exact le_rfl⟩

private def sect (f : Flag 4 A) : Flag 4 B := big (f.1 oneA)

private lemma continuous_sect : Continuous sect := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  rcases B_cases k with rfl | rfl
  · have he : (fun f : Flag 4 A => bigEntry (f.1 oneA) oneB) =
        (fun f : Flag 4 A => f.1 oneA) := funext fun f => big_one _
    have hc : Continuous (fun f : Flag 4 A => f.1 oneA) :=
      (continuous_apply oneA).comp continuous_subtype_val
    exact he.symm ▸ hc
  · have he : (fun f : Flag 4 A => bigEntry (f.1 oneA) twoB) =
        (fun f : Flag 4 A => liftPlane (f.1 oneA)) := funext fun f => big_two _
    have hc : Continuous (fun f : Flag 4 A => liftPlane (f.1 oneA)) :=
      continuous_liftPlane.comp ((continuous_apply oneA).comp continuous_subtype_val)
    exact he.symm ▸ hc

private lemma sect_right : Function.RightInverse sect (forget subAB) := by
  intro f
  apply Subtype.ext
  funext k
  have hk : k = oneA := Subtype.ext (Finset.mem_singleton.mp k.property)
  subst k
  exact big_one _

private lemma coord_line (b : Module.Basis (Fin 4) ℝ (V 4)) (i : Fin 4) :
    Coordinate b (small (frameGrass (lineFrame (b i) (b.ne_zero i)))) := by
  intro k
  have hk : k = oneA := Subtype.ext (Finset.mem_singleton.mp k.property)
  subst k
  refine ⟨{i}, rfl, ?_⟩
  change (frameGrass (lineFrame (b i) (b.ne_zero i))).1 = _
  rw [lineFrame_span]
  simp [lineFrame]

private lemma sparse_of_coordinate (b : Module.Basis (Fin 4) ℝ (V 4)) (i : Fin 4)
    (hc : Coordinate b (sect (small (frameGrass (lineFrame (b i) (b.ne_zero i)))))) :
    ∃ j : Fin 4, j ≠ i ∧ ∃ d e : ℝ, T (b i) = d • b i + e • b j := by
  obtain ⟨s, hs, heq⟩ := hc twoB
  change s.card = 2 at hs
  obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp hs
  change (bigEntry (frameGrass (lineFrame (b i) (b.ne_zero i))) twoB).1 = _ at heq
  rw [big_two] at heq
  have heq' : ℝ ∙ b i ⊔ (ℝ ∙ b i).map T = Submodule.span ℝ {b j, b k} := by
    have himage : b '' (({j, k} : Finset (Fin 4)) : Set (Fin 4)) = {b j, b k} := by
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
    rw [himage] at heq
    simpa only [liftPlane, lineFrame_span, lineFrame] using heq
  have hi : b i ∈ Submodule.span ℝ {b j, b k} := by
    rw [← heq']
    exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
  have hTi : T (b i) ∈ Submodule.span ℝ {b j, b k} := by
    rw [← heq']
    exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (Submodule.subset_span (by simp)))
  obtain ⟨a, c, h⟩ := Submodule.mem_span_pair.mp hi
  have hi' : i = j ∨ i = k := by
    by_contra hn
    push Not at hn
    have hcoord := congrArg (b.coord i) h
    simp [Module.Basis.coord_apply, Ne.symm hn.1,
      Ne.symm hn.2] at hcoord
  obtain ⟨d, e, he⟩ := Submodule.mem_span_pair.mp hTi
  rcases hi' with rfl | rfl
  · exact ⟨k, hjk.symm, d, e, he.symm⟩
  · exact ⟨j, hjk, e, d, by rw [add_comm]; exact he.symm⟩

/-- On any invariant real plane generated by a vector and its image, the square
of the restriction of T is minus the identity. -/
private lemma N_zero_of_relation (x : V 4) (hx : x ≠ 0) (a c : ℝ)
    (h2 : T (T x) = a • T x + c • x) : N x = 0 := by
  have hN : N x = a • T x + (c + 1) • x := by
    rw [N_apply, h2]
    module
  have hNT : N (T x) = a • (a • T x + c • x) + (c + 1) • T x := by
    calc
      N (T x) = T (N x) := by simp only [N_apply, map_add]
      _ = _ := by rw [hN, map_add, map_smul, map_smul, h2]
  have hcoeff :
      ((c + 1)^2 + a^2 * c) • x + (a * (a^2 + 2 * (c + 1))) • T x = 0 := by
    calc
      _ = a • N (T x) + (c + 1) • N x := by rw [hNT, hN]; module
      _ = N (N x) := by conv_rhs => rw [hN, map_add, map_smul, map_smul]
      _ = 0 := N_sq x
  have hi := (LinearIndependent.pair_iff' hx).mpr (no_eigen x hx)
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp hi _ _ hcoeff
  have ha : a = 0 := by
    by_contra h
    have he := (mul_eq_zero.mp h₂).resolve_left h
    have hz : a ^ 2 * (a ^ 2 + 4) = 0 := by
      linear_combination (a ^ 2 + 2 * (c + 1)) * he - 4 * h₁
    exact (mul_ne_zero (pow_ne_zero 2 h) (by positivity)) hz
  subst a
  have hc : c + 1 = 0 := by nlinarith [sq_nonneg (c + 1)]
  simp [hN, hc]

private lemma trace_T_sq : LinearMap.trace ℝ (V 4) (T * T) = -4 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4)),
    LinearMap.toMatrix_mul, LinearMap.toMatrix_eq_toMatrix', T, LinearMap.toMatrix'_toLin']
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  change ((0 * 0 + (-1) * 1 + 1 * 0 + 0 * 0) +
    (1 * (-1) + 0 * 0 + 0 * 0 + 1 * 0) +
    (0 * 1 + 0 * 0 + 0 * 0 + (-1) * 1) +
    (0 * 0 + 0 * 1 + 1 * (-1) + 0 * 0) : ℝ) = -4
  norm_num

private lemma sparse_impossible (b : Module.Basis (Fin 4) ℝ (V 4))
    (f : Fin 4 → Fin 4) (d e : Fin 4 → ℝ)
    (hne : ∀ i, f i ≠ i) (hT : ∀ i, T (b i) = d i • b i + e i • b (f i)) : False := by
  have hs : Function.Surjective f := by
    intro i
    by_contra h
    push Not at h
    let L := b.coord i
    have hL' : L.comp T = d i • L := by
      apply b.ext
      intro j
      change L (T (b j)) = d i * L (b j)
      rw [hT j, map_add, map_smul, map_smul]
      by_cases hj : j = i
      · subst j
        simp [L, Module.Basis.coord_apply, h i]
      · simp [L, Module.Basis.coord_apply, hj, h j]
    have hL (x : V 4) : L (T x) = d i * L x := DFunLike.congr_fun hL' x
    have hN (x : V 4) : L (N x) = (d i ^ 2 + 1) * L x := by
      rw [N_apply, map_add, hL, hL]
      ring
    have hval : L (b i) = 1 := by simp [L, Module.Basis.coord_apply]
    have hz := congrArg L (N_sq (b i))
    rw [hN, hN, hval, map_zero, mul_one] at hz
    exact (ne_of_gt (by positivity : 0 < (d i ^ 2 + 1) * (d i ^ 2 + 1))) hz
  have hi := Finite.injective_iff_surjective.mpr hs
  -- The negative trace of the square forces a cycle of length two.
  have hcycle : ∃ i, f (f i) = i := by
    by_contra h
    push Not at h
    have hdiag (i : Fin 4) : LinearMap.toMatrix b b (T * T) i i = d i ^ 2 := by
      rw [LinearMap.toMatrix_apply]
      change b.coord i (T (T (b i))) = _
      conv_lhs => rw [hT i, map_add, map_smul, map_smul, hT i, hT (f i)]
      simp [Module.Basis.coord_apply, hne i, h i, pow_two]
    have hn : 0 ≤ (LinearMap.toMatrix b b (T * T)).trace := by
      unfold Matrix.trace Matrix.diag
      exact Finset.sum_nonneg (fun i _ => hdiag i ▸ sq_nonneg (d i))
    rw [← LinearMap.trace_eq_matrix_trace ℝ b, trace_T_sq] at hn
    norm_num at hn
  have hcycles : ∀ i, f (f i) = i := by
    obtain ⟨j, hj⟩ := hcycle
    let s : Finset (Fin 4) := Finset.univ \ {j, f j}
    have hcard : s.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_pair (hne j).symm]
    obtain ⟨k, l, hkl, heq⟩ := Finset.card_eq_two.mp hcard
    have hmem (i : Fin 4) : i ∈ s ↔ i ≠ j ∧ i ≠ f j := by simp [s]
    have hf (i : Fin 4) (hm : i ∈ s) : f i ∈ s := by
      obtain ⟨hij, hif⟩ := (hmem i).mp hm
      refine (hmem (f i)).mpr ⟨?_, ?_⟩
      · exact fun h => hif (hi (h.trans hj.symm))
      · exact fun h => hij (hi h)
    have hk : f k = l := by
      have h := hf k (by simp [heq])
      simpa [heq, hne k] using h
    have hl : f l = k := by
      have h := hf l (by simp [heq])
      simpa [heq, hne l] using h
    intro i
    by_cases h : i = j
    · simpa [h] using hj
    by_cases h' : i = f j
    · rw [h', hj]
    have hm : i ∈ s := (hmem i).mpr ⟨h, h'⟩
    simp only [heq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hk, hl]
    · rw [hl, hk]
  apply N_ne
  apply b.ext
  intro i
  have he : T (T (b i)) = (d i + d (f i)) • T (b i) +
      (e i * e (f i) - d i * d (f i)) • b i := by
    calc
      T (T (b i)) = d i • T (b i) + e i • T (b (f i)) := by
        conv_lhs => rw [hT i, map_add, map_smul, map_smul]
      _ = _ := by rw [hT (f i), hcycles i, hT i]; module
  simpa using N_zero_of_relation (b i) (b.ne_zero i) _ _ he

theorem counterexample : ¬ (type_of% @OMA.S_mo_275979.main) := by
  intro h
  obtain ⟨b, hb⟩ := h 4 A B subAB (by intro k hk; simp [B] at hk; omega)
    sect continuous_sect sect_right
  have hdata (i : Fin 4) :
      ∃ j : Fin 4, j ≠ i ∧ ∃ d e : ℝ, T (b i) = d • b i + e • b j :=
    sparse_of_coordinate b i (hb _ (coord_line b i))
  choose f hne d e he using hdata
  exact sparse_impossible b f d e hne he

end

end OMA.P_mo_275979

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275979.main) :=
  OMA.P_mo_275979.counterexample
