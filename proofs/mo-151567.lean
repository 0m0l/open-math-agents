import OMAStatements.S_mo_151567

namespace Mo151567

private def rowEquiv {k : ℕ} (s : Equiv.Perm (Fin k)) : Vec k ≃ Vec k where
  toFun := rowAct s
  invFun := rowAct s.symm
  left_inv := by intro v; funext i; simp [rowAct]
  right_inv := by intro v; funext i; simp [rowAct]

private def columnPermEquiv {k n : ℕ} (M : Fin n → Vec k) (s : Equiv.Perm (Fin k)) :
    {p : Equiv.Perm (Fin n) // ∀ j, M (p j) = rowAct s (M j)} ≃
      ∀ v : Vec k, {j : Fin n // M j = v} ≃ {j : Fin n // M j = rowAct s v} where
  toFun p v := p.val.subtypeEquiv fun j => by
    rw [p.property j]
    exact (rowEquiv s).injective.eq_iff.symm
  invFun e := ⟨(Equiv.sigmaFiberEquiv M).symm.trans
    ((Equiv.sigmaCongr (rowEquiv s) e).trans (Equiv.sigmaFiberEquiv M)),
    fun j => (e (M j) ⟨j, rfl⟩).property⟩
  left_inv p := by
    apply Subtype.ext
    ext j
    rfl
  right_inv e := by
    funext v
    ext j
    obtain ⟨j, rfl⟩ := j
    rfl

private def actualOrderByRowEquiv {k n : ℕ} (M : Fin n → Vec k) :
    {sq : Equiv.Perm (Fin k) × Equiv.Perm (Fin n) //
      ∀ j, M (sq.2 j) = rowAct sq.1 (M j)} ≃
    Σ s : Equiv.Perm (Fin k),
      {p : Equiv.Perm (Fin n) // ∀ j, M (p j) = rowAct s (M j)} where
  toFun sq := ⟨sq.val.1, sq.val.2, sq.property⟩
  invFun sp := ⟨(sp.1, sp.2.val), sp.2.property⟩
  left_inv := by rintro ⟨⟨s, p⟩, h⟩; rfl
  right_inv := by rintro ⟨s, ⟨p, h⟩⟩; rfl

private theorem columnCountAtRow {k n : ℕ} (M : Fin n → Vec k) (s : Equiv.Perm (Fin k)) :
    Nat.card {p : Equiv.Perm (Fin n) // ∀ j, M (p j) = rowAct s (M j)} =
      (if ∀ v, fiberSize M (rowAct s v) = fiberSize M v then 1 else 0) *
        ∏ v : Vec k, (fiberSize M v).factorial := by
  classical
  by_cases hc : ∀ v, fiberSize M (rowAct s v) = fiberSize M v
  · rw [if_pos hc, one_mul, Nat.card_congr (columnPermEquiv M s), Nat.card_pi]
    apply Finset.prod_congr rfl
    intro v _
    have he : Fintype.card {j : Fin n // M j = v} =
        Fintype.card {j : Fin n // M j = rowAct s v} := by
      simpa only [fiberSize, Nat.card_eq_fintype_card] using (hc v).symm
    rw [fiberSize, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_equiv (Fintype.equivOfCardEq he)]
  · rw [if_neg hc, zero_mul]
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun p => hc ?_⟩
    intro v
    exact (Nat.card_congr (columnPermEquiv M s p v)).symm

theorem actualOrder_eq_columnOrder {k n : ℕ} (M : Fin n → Vec k) :
    actualOrder M = columnOrder M := by
  classical
  rw [actualOrder, columnOrder, Nat.card_congr (actualOrderByRowEquiv M), Nat.card_sigma,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => columnCountAtRow M s

private theorem fiberSize_comp_perm {k n : ℕ} (M : Fin n → Vec k)
    (p : Equiv.Perm (Fin n)) (v : Vec k) : fiberSize (M ∘ p) v = fiberSize M v :=
  Nat.card_congr (p.subtypeEquiv fun _ => Iff.rfl)

theorem columnOrder_comp_perm {k n : ℕ} (M : Fin n → Vec k)
    (p : Equiv.Perm (Fin n)) : columnOrder (M ∘ p) = columnOrder M := by
  simp only [columnOrder, fiberSize_comp_perm]

end Mo151567

namespace Mo151567

open Function Set Submodule

private abbrev F := ZMod 2

private def earlier {k n : ℕ} (M : Fin n → Vec k) (j : Fin n) : Set (Vec k) :=
  M '' Iio j

private def pivot {k n : ℕ} (M : Fin n → Vec k) (j : Fin n) : Prop :=
  M j ∉ span F (earlier M j)

private theorem prefixSpan {k n : ℕ} (M : Fin n → Vec k) (j : Fin n) :
    M j ∈ span F (M '' {i | i ≤ j ∧ pivot M i}) := by
  classical
  refine (wellFounded_lt (α := Fin n)).induction
    (C := fun j => M j ∈ span F (M '' {i | i ≤ j ∧ pivot M i})) j ?_
  intro j ih
  by_cases hp : pivot M j
  · exact subset_span ⟨j, ⟨le_rfl, hp⟩, rfl⟩
  have hj : M j ∈ span F (earlier M j) := not_not.mp hp
  refine (span_le.mpr ?_) hj
  rintro _ ⟨i, hi, rfl⟩
  change i < j at hi
  have hsub : {a : Fin n | a ≤ i ∧ pivot M a} ⊆ {a | a ≤ j ∧ pivot M a} :=
    fun _ h => ⟨h.1.trans hi.le, h.2⟩
  exact span_mono (image_mono hsub) (ih i hi)

private theorem pivotIndep {k n : ℕ} (M : Fin n → Vec k) :
    LinearIndepOn F M {j | pivot M j} := by
  classical
  have cut (m : ℕ) : LinearIndepOn F M {j : Fin n | j.val < m ∧ pivot M j} := by
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : m < n
      · let q : Fin n := ⟨m, hm⟩
        by_cases hp : pivot M q
        · rw [show {j : Fin n | j.val < m + 1 ∧ pivot M j} =
              insert q {j : Fin n | j.val < m ∧ pivot M j} by
                ext j
                have hj : j = q ↔ j.val = m := Fin.ext_iff
                simp only [mem_ofPred_eq, mem_insert_iff]
                constructor
                · rintro ⟨hlt, hjp⟩
                  by_cases heq : j.val = m
                  · exact Or.inl (hj.mpr heq)
                  · exact Or.inr ⟨by omega, hjp⟩
                · rintro (rfl | ⟨hjlt, hjp⟩)
                  · exact ⟨by simp [q], hp⟩
                  · exact ⟨by omega, hjp⟩]
          apply ih.insert
          intro h
          apply hp
          have hsub : {j : Fin n | j.val < m ∧ pivot M j} ⊆ Iio q :=
            fun _ hi => Fin.lt_def.mpr hi.1
          exact span_mono (image_mono hsub) h
        · convert ih using 1
          ext j
          have hj : j.val = m → j = q := fun e => Fin.ext e
          change (j.val < m + 1 ∧ pivot M j) ↔ j.val < m ∧ pivot M j
          constructor
          · rintro ⟨hlt, hjp⟩
            have hne : j.val ≠ m := fun h => hp (hj h ▸ hjp)
            exact ⟨by omega, hjp⟩
          · rintro ⟨hlt, hjp⟩
            exact ⟨by omega, hjp⟩
      · convert ih using 1
        ext j
        have hj := j.isLt
        change (j.val < m + 1 ∧ pivot M j) ↔ j.val < m ∧ pivot M j
        simp [show j.val < m by omega, show j.val < m + 1 by omega]
  convert cut n using 1
  ext j
  simp

private theorem pivotSpan {k n : ℕ} (M : Fin n → Vec k)
    (hM : span F (range M) = ⊤) : span F (M '' {j | pivot M j}) = ⊤ := by
  rw [← top_le_iff, ← hM, span_le]
  rintro _ ⟨j, rfl⟩
  exact span_mono (image_mono fun _ h => h.2) (prefixSpan M j)

private noncomputable def std (k : ℕ) (i : Fin k) : Vec k := (Pi.basisFun F (Fin k)) i

private theorem std_apply (k : ℕ) (i j : Fin k) : std k i j = if j = i then 1 else 0 := by
  simp [std, Pi.basisFun_apply, Pi.single_apply]

private theorem coordinates_pivot {k n : ℕ} {M : Fin n → Vec k} (b : Frame M) (i : Fin k) :
    coordinates b (M (b.val i)) = std k i := by
  let d := Module.Basis.mk b.2.1 (le_of_eq b.2.2.symm)
  change d.equiv (Pi.basisFun F (Fin k)) (Equiv.refl _) ((M ∘ b.val) i) = _
  rw [← Module.Basis.mk_apply b.2.1 (le_of_eq b.2.2.symm), Module.Basis.equiv_apply]
  rfl

private theorem coordinates_eq {k n : ℕ} {M : Fin n → Vec k} (b : Frame M)
    (e : CoordinateChange k) (h : ∀ i, e (M (b.val i)) = std k i) : coordinates b = e := by
  let d := Module.Basis.mk b.2.1 (le_of_eq b.2.2.symm)
  apply LinearEquiv.toLinearMap_injective
  apply d.ext
  intro i
  change coordinates b (d i) = e (d i)
  rw [show d i = M (b.val i) from Module.Basis.mk_apply _ _ _, coordinates_pivot, h i]

private theorem basisOfPivots {k n : ℕ} (M : Fin n → Vec k)
    (hM : span F (range M) = ⊤) (p : Equiv.Perm (Fin n)) :
    ∃ b : Frame M, compatible b p := by
  classical
  let A : Fin n → Vec k := M ∘ p
  have hA : span F (range A) = ⊤ := by
    simpa [A, range_comp, p.surjective.range_eq] using hM
  let s : Finset (Fin n) := Finset.univ.filter (pivot A)
  have hs : (s : Set (Fin n)) = {j | pivot A j} := by ext j; simp [s]
  have hli : LinearIndepOn F A (s : Set (Fin n)) := hs ▸ pivotIndep A
  have hsp : span F (range (fun i : s => A i)) = ⊤ := by
    change span F (range (A ∘ ((↑) : s → Fin n))) = ⊤
    have hr : range ((↑) : s → Fin n) = (s : Set (Fin n)) := by
      ext j
      exact ⟨fun ⟨⟨_, hx⟩, h⟩ => h ▸ hx, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩
    rw [range_comp, hr, hs]
    exact pivotSpan A hA
  let d : Module.Basis s F (Vec k) := Module.Basis.mk hli (le_of_eq hsp.symm)
  have hsc : s.card = k := by
    simpa [Vec, Module.finrank_fintype_fun_eq_card] using (Module.finrank_eq_card_finset_basis d).symm
  let g := s.orderIsoOfFin hsc
  let bfun : Fin k → Fin n := fun i => p (g i)
  have hbfun : M ∘ bfun = d ∘ g := by funext i; simp [d, bfun, A, Function.comp_def]
  let b : Frame M := ⟨bfun, by rw [hbfun]; exact d.linearIndependent.comp g g.injective,
    by rw [hbfun, range_comp, g.surjective.range_eq, image_univ, d.span_eq]⟩
  refine ⟨b, ?_, ?_⟩
  · intro i j hij
    simpa [b, bfun, Function.comp_def] using g.strictMono hij
  · intro j i hne
    by_contra! hlt
    let l : Vec k →ₗ[F] F := (LinearMap.proj i).comp (coordinates b).toLinearMap
    have hzero : A (p.symm j) ∈ l.ker := by
      apply span_le.mpr _ (prefixSpan A (p.symm j))
      rintro _ ⟨a, ⟨ha, hva⟩, rfl⟩
      have has : a ∈ s := by simp [s, hva]
      obtain ⟨u, hu⟩ := g.surjective ⟨a, has⟩
      have hgu : (g u : Fin n) = a := congrArg Subtype.val hu
      have hui : u ≠ i := by
        rintro rfl
        change p.symm j < p.symm (p (g u)) at hlt
        simp only [Equiv.symm_apply_apply, hgu] at hlt
        exact (not_lt_of_ge ha) hlt
      have hvec : A a = M (b.val u) := by simp [A, b, bfun, hgu]
      change A a ∈ l.ker
      apply LinearMap.mem_ker.mpr
      change coordinates b (A a) i = 0
      rw [hvec]
      simp [coordinates_pivot, std_apply, Ne.symm hui]
    have hz : coordinates b (M j) i = 0 := by
      simpa [A, l, Function.comp_def] using (LinearMap.mem_ker.mp hzero)
    exact hne hz

end Mo151567

namespace Mo151567

open Function Set Submodule

private theorem frameExpansion {k n : ℕ} {M : Fin n → Vec k} (b : Frame M) (v : Vec k) :
    (∑ i : Fin k, (coordinates b v i) • M (b.val i)) = v := by
  apply (coordinates b).injective
  rw [map_sum]
  simp only [map_smul, coordinates_pivot]
  funext i
  simp [Finset.sum_apply, Pi.smul_apply, std_apply, mul_ite]

private theorem compatible_pivots {k n : ℕ} {M : Fin n → Vec k} {b : Frame M}
    {p : Equiv.Perm (Fin n)} (h : compatible b p) :
    range (p.symm ∘ b.val) = {j | pivot (M ∘ p) j} := by
  classical
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    intro hmem
    let l : Vec k →ₗ[F] F := (LinearMap.proj i).comp (coordinates b).toLinearMap
    have hs : span F (earlier (M ∘ p) ((p.symm ∘ b.val) i)) ≤ l.ker := by
      apply span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      apply LinearMap.mem_ker.mpr
      change coordinates b (M (p a)) i = 0
      by_contra hne
      have hh := h.2 (p a) i hne
      simp only [Equiv.symm_apply_apply] at hh
      exact (not_lt_of_ge hh) ha
    have hzero := LinearMap.mem_ker.mp (hs hmem)
    have hsimp : coordinates b (M (b.val i)) i = 0 := by simpa [l, comp_def] using hzero
    simp [coordinates_pivot, std_apply] at hsimp
  · intro hp
    by_contra hnot
    apply hp
    change M (p j) ∈ span F (earlier (M ∘ p) j)
    rw [← frameExpansion b (M (p j))]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : coordinates b (M (p j)) i = 0
    · simp [hi]
    · apply Submodule.smul_mem _ _
      apply subset_span
      refine ⟨p.symm (b.val i), ?_, by simp⟩
      have hle := h.2 (p j) i hi
      simp only [Equiv.symm_apply_apply] at hle
      exact lt_of_le_of_ne hle fun he => hnot ⟨i, he⟩

private theorem compatible_unique {k n : ℕ} {M : Fin n → Vec k} {b c : Frame M}
    {p : Equiv.Perm (Fin n)} (hb : compatible b p) (hc : compatible c p) : b = c := by
  have h := hb.1.range_inj hc.1 |>.mp ((compatible_pivots hb).trans (compatible_pivots hc).symm)
  apply Subtype.ext
  funext i
  exact p.symm.injective (congrFun h i)

private theorem rref_of_compatible {k n : ℕ} {M : Fin n → Vec k} {b : Frame M}
    {p : Equiv.Perm (Fin n)} (h : compatible b p) :
    (matrixOf (coordinates b ∘ M ∘ p)).IsReducedRowEchelon := by
  let A := matrixOf (coordinates b ∘ M ∘ p)
  have hlead (i : Fin k) : A.IsLeadingEntry i (p.symm (b.val i)) := by
    refine ⟨?_, ?_⟩
    · intro j hj
      by_contra hne
      exact (not_lt_of_ge (by simpa using h.2 (p j) i hne)) hj
    · simp [A, matrixOf, coordinates_pivot, std_apply]
  have hone (i : Fin k) : A i (p.symm (b.val i)) = 1 := by
    simp [A, matrixOf, coordinates_pivot, std_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hi j hz
    by_contra hne
    have hj : p.symm (b.val i₂) ≤ j := by simpa using h.2 (p j) i₂ hne
    exact (hlead i₁).2 (hz _ (lt_of_lt_of_le (h.1 hi) hj))
  · intro i j hi
    rw [hi.unique (hlead i)]
    exact hone i
  · intro i₁ i₂ j hlt hj
    rw [hj.unique (hlead i₂)]
    simp [matrixOf, coordinates_pivot, std_apply, ne_of_lt hlt]

private theorem frame_of_rref {k n : ℕ} {M : Fin n → Vec k}
    (hM : span F (range M) = ⊤) (p : Equiv.Perm (Fin n)) (e : CoordinateChange k)
    (h : (matrixOf (e ∘ M ∘ p)).IsReducedRowEchelon) :
    ∃ b : Frame M, compatible b p ∧ coordinates b = e := by
  classical
  let A := matrixOf (e ∘ M ∘ p)
  have hnonzero (i : Fin k) : A i ≠ 0 := by
    intro hz
    let l : Vec k →ₗ[F] F := (LinearMap.proj i).comp e.toLinearMap
    have hle : span F (range M) ≤ l.ker := by
      apply span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply LinearMap.mem_ker.mpr
      simpa [A, l, matrixOf] using congrFun hz (p.symm j)
    have ht : e.symm (std k i) ∈ span F (range M) := by rw [hM]; trivial
    have hzero := LinearMap.mem_ker.mp (hle ht)
    simp [l, std_apply] at hzero
  choose g hg using fun i => Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp (hnonzero i)
  have hstrict : StrictMono g := by
    intro i j hij
    by_contra! hj
    exact (hg j).2 (h.isRowEchelon hij (fun a ha => (hg i).1 a (ha.trans_le hj)))
  let bfun := p ∘ g
  have he (i : Fin k) : e (M (bfun i)) = std k i := by
    funext j
    rw [std_apply]
    by_cases hj : j = i
    · subst j
      simpa [matrixOf, bfun] using h.eq_one (hg i)
    · simpa [matrixOf, bfun, hj] using h.eq_zero_of_ne_of_isLeadingEntry hj (hg i)
  let d := (Pi.basisFun F (Fin k)).map e.symm
  have hd : M ∘ bfun = d := by
    funext i
    exact e.injective (by simpa [d, std, Function.comp_def] using he i)
  let b : Frame M := ⟨bfun, by rw [hd]; exact d.linearIndependent,
    by rw [hd]; exact d.span_eq⟩
  have hcoord : coordinates b = e := coordinates_eq b e he
  refine ⟨b, ⟨?_, ?_⟩, hcoord⟩
  · simpa [b, bfun, comp_def] using hstrict
  · intro j i hj
    rw [hcoord] at hj
    change p.symm (p (g i)) ≤ p.symm j
    simp only [Equiv.symm_apply_apply]
    by_contra! hlt
    apply hj
    simpa [A, matrixOf] using (hg i).1 (p.symm j) hlt

end Mo151567

namespace Mo151567

open Function Set Submodule

private theorem reduced_at_frame {k n : ℕ} {M : Fin n → Vec k}
    (hM : span (ZMod 2) (range M) = ⊤) {p : Equiv.Perm (Fin n)} {b : Frame M}
    (hb : compatible b p) : reducedOrder M p = chartOrder b := by
  classical
  unfold reducedOrder
  rw [Finset.sum_eq_single (coordinates b)]
  · rw [if_pos (rref_of_compatible hb), actualOrder_eq_columnOrder]
    change columnOrder ((coordinates b ∘ M) ∘ p) = columnOrder (coordinates b ∘ M)
    exact columnOrder_comp_perm _ _
  · intro e _ hne
    apply if_neg
    intro he
    obtain ⟨c, hc, heq⟩ := frame_of_rref hM p e he
    exact hne (heq.symm.trans (congrArg coordinates (compatible_unique hc hb)))
  · simp

private theorem card_as_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {a // P a} = ∑ a, if P a then (1 : ℕ) else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem frame_sum {k n : ℕ} {M : Fin n → Vec k}
    (hM : span (ZMod 2) (range M) = ⊤) (g : ℕ → ℕ) :
    (∑ p : Equiv.Perm (Fin n), g (reducedOrder M p)) =
      ∑ b : Frame M, weight b * g (chartOrder b) := by
  classical
  calc
    _ = ∑ p : Equiv.Perm (Fin n), ∑ b : Frame M,
        if compatible b p then g (chartOrder b) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      obtain ⟨b, hb⟩ := basisOfPivots M hM p
      rw [Finset.sum_eq_single b, if_pos hb, reduced_at_frame hM hb]
      · intro c _ hne
        exact if_neg (fun hc => hne (compatible_unique hc hb))
      · simp
    _ = ∑ b : Frame M, ∑ p : Equiv.Perm (Fin n),
        if compatible b p then g (chartOrder b) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [weight, card_as_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : compatible b p <;> simp [hp]

private theorem rref_max {k n : ℕ} {M : Fin n → Vec k}
    (hM : span (ZMod 2) (range M) = ⊤) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).sup (reducedOrder M) =
      (Finset.univ : Finset (Frame M)).sup (fun b => if weight b = 0 then 0 else chartOrder b) := by
  classical
  refine le_antisymm (Finset.sup_le ?_) (Finset.sup_le ?_)
  · intro p hp
    obtain ⟨b, hb⟩ := basisOfPivots M hM p
    have hwb : weight b ≠ 0 := by
      let : Nonempty {p : Equiv.Perm (Fin n) // compatible b p} := ⟨⟨p, hb⟩⟩
      exact Nat.ne_of_gt Nat.card_pos
    rw [reduced_at_frame hM hb]
    have hle := Finset.le_sup (f := fun c : Frame M => if weight c = 0 then 0 else chartOrder c)
      (Finset.mem_univ b)
    simpa [hwb] using hle
  · intro b hb
    by_cases hz : weight b = 0
    · simp [hz]
    · obtain ⟨p, hp⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hz) |>.1
      rw [if_neg hz, ← reduced_at_frame hM hp]
      exact Finset.le_sup (Finset.mem_univ p)

end Mo151567

open Mo151567 in
theorem OMA.solution : type_of% @OMA.S_mo_151567.main := by
  intro k n M hM
  classical
  refine ⟨?_, rref_max hM, ?_, ?_, frame_sum hM id⟩
  · simp only [actualOrder_eq_columnOrder]
  · intro p
    obtain ⟨b, hb⟩ := basisOfPivots M hM p
    refine ⟨coordinates b, rref_of_compatible hb, ?_⟩
    intro e he
    obtain ⟨c, hc, hec⟩ := frame_of_rref hM p e he
    exact hec.symm.trans (congrArg coordinates (compatible_unique hc hb))
  · intro r
    rw [card_as_sum]
    refine (frame_sum hM (fun t => if t = r then 1 else 0)).trans ?_
    apply Finset.sum_congr rfl
    intro b _
    by_cases hr : chartOrder b = r <;> simp [hr]
