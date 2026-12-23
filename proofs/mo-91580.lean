import OMAStatements.S_mo_91580
import Mathlib

-- Problem: mo-91580
-- Upstream: https://mathoverflow.net/questions/91580
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_91580 Submodule
namespace OMA.Aux_mo_91580
variable {K : Type} [Field K] {n : ℕ}
variable {U V : Fin (n+1) → Submodule K (Fin n → K)}

lemma bottom (h : IsCompleteFlag U) : U 0 = ⊥ :=
  finrank_eq_zero.mp (h.2 0)

lemma last (h : IsCompleteFlag U) : U (Fin.last n) = ⊤ :=
  eq_top_of_finrank_eq (by simp [h.2])

def Step (U : Fin (n+1) → Submodule K (Fin n → K)) (i : Fin n) (x : Fin n → K) :=
  x ∈ U i.succ ∧ x ∉ U i.castSucc

lemma gap (h : IsCompleteFlag U) (i : Fin n) : ¬ U i.succ ≤ U i.castSucc := by
  intro he
  have a := finrank_mono he
  simp [h.2] at a

lemma grow (h : IsCompleteFlag U) {i : Fin n} {x} (hx : Step U i x) :
    U i.succ = U i.castSucc ⊔ K ∙ x := by
  symm
  apply eq_of_le_of_finrank_le (sup_le (h.1 (Fin.castSucc_le_succ i)) ((span_singleton_le_iff_mem _ _).mpr hx.1))
  have a := finrank_lt_finrank_of_lt (show U i.castSucc < U i.castSucc ⊔ K ∙ x from
    lt_of_le_not_ge le_sup_left (fun e => hx.2 (e (mem_sup_right (mem_span_singleton_self x)))))
  rw [h.2] at a
  rw [h.2]
  exact a

lemma distinct (h : IsCompleteFlag U) {i j : Fin n} {x} (a : Step U i x)
    (b : Step U j x) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (b.2 (h.1 (l : i.succ ≤ j.castSucc) a.1)).elim
  · exact l
  · exact (a.2 (h.1 (l : j.succ ≤ i.castSucc) b.1)).elim

lemma adapted (h : IsCompleteFlag U) (x : Fin n → Fin n → K) (p : Equiv.Perm (Fin n))
    (hx : ∀ i, Step U (p i) (x i)) (k : Fin (n+1)) :
    U k = span K (x '' {i | (p i).val < k.val}) := by
  apply le_antisymm
  · induction k using Fin.induction with
    | zero => rw [bottom h]; exact bot_le
    | succ i ih =>
      have a := hx (p.symm i)
      rw [p.apply_symm_apply] at a
      rw [grow h a]
      apply sup_le
      · exact ih.trans (span_mono (Set.image_mono (by intro j hj; simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ] at *; omega)))
      · exact (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨p.symm i, by simp, rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact h.1 (show (p i).succ ≤ k from hi) (hx i).1

lemma coords (I : Finset (Fin n)) :
    coordSubspace K I = span K (Pi.basisFun K (Fin n) '' (I : Set (Fin n))) := by
  ext v
  rw [Module.Basis.mem_span_image]
  change (∀ i, i ∉ I → v i = 0) ↔ _
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr]
  grind

lemma unit_mem (I : Finset (Fin n)) (i : Fin n) :
    Pi.basisFun K (Fin n) i ∈ coordSubspace K I ↔ i ∈ I := by
  change (∀ j, j ∉ I → Pi.basisFun K (Fin n) i j = 0) ↔ _
  constructor
  · intro a
    by_contra b
    simpa using a i b
  · intro a j b
    simp [Pi.single_eq_of_ne (show j ≠ i by grind)]

lemma stable (W : Submodule K (Fin n → K))
    (G : Subgroup ((Fin n → K) ≃ₗ[K] (Fin n → K))) :
    G ≤ stabSubspace W ↔ ∀ g ∈ G, ∀ x ∈ W, g x ∈ W := by
  constructor
  · intro h g hg x hx
    have e : W.map g.toLinearMap = W := h hg
    exact e.le (mem_map.mpr ⟨x,hx,rfl⟩)
  · intro h g hg
    change W.map g.toLinearMap = W
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact h g hg x hx
    · intro x hx
      exact ⟨g.symm x, h _ (G.inv_mem hg) x hx, g.apply_symm_apply x⟩

lemma fixed (I : Finset (Fin n)) : diagTorus K n ≤ stabSubspace (coordSubspace K I) := by
  rw [stable]
  rintro g ⟨d,hd⟩ x hx i hi
  rw [hd, hx i hi, mul_zero]

lemma classify (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1) (W : Submodule K (Fin n → K))
    (h : diagTorus K n ≤ stabSubspace W) : ∃ I, W = coordSubspace K I := by
  classical
  obtain ⟨c,hc,h1⟩ := hc
  let I := Finset.univ.filter (fun i => Pi.basisFun K (Fin n) i ∈ W)
  refine ⟨I, le_antisymm ?_ ?_⟩
  · intro v hv i hi
    by_contra hn
    let d : Fin n → Kˣ := fun j => if j = i then Units.mk0 c hc else 1
    let g : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      LinearEquiv.piCongrRight (fun j => LinearEquiv.smulOfUnit (M := K) (d j))
    have hg : ∀ w j, g w j = (d j : K) * w j := fun _ _ => rfl
    have a := W.sub_mem ((stable W _).mp h g ⟨d,hg⟩ v hv) hv
    let t := (c - 1) * v i
    have ht : t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h1) hn
    have e : g v - v = t • Pi.basisFun K (Fin n) i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hg,d,t,sub_mul]
      · simp [hg,d,hj]
    rw [e] at a
    apply hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [smul_smul,ht] using W.smul_mem t⁻¹ a⟩
  · rw [coords]
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2

lemma earliest (h : IsCompleteFlag U) (v : IsCompleteFlag V) (i : Fin n) :
    ∃ (j : Fin n) (x : Fin n → K), Step U i x ∧ Step V j x ∧
      U i.succ ⊓ V j.castSucc ≤ U i.castSucc := by
  classical
  let S := Finset.univ.filter (fun k => ¬ U i.succ ⊓ V k ≤ U i.castSucc)
  have hn : S.Nonempty := ⟨Fin.last n, by simp [S,last v,gap h i]⟩
  have a := (Finset.mem_filter.mp (S.min'_mem hn)).2
  have nz : S.min' hn ≠ 0 := by
    intro e
    simp [e,bottom v] at a
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero nz
  rw [← hj] at a
  have b : U i.succ ⊓ V j.castSucc ≤ U i.castSucc := by
    by_contra hb
    have d := S.min'_le j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
    rw [← hj] at d
    exact (Fin.not_le.mpr Fin.castSucc_lt_succ) d
  change ¬ ∀ ⦃x⦄, x ∈ U i.succ ⊓ V j.succ → x ∈ U i.castSucc at a
  push Not at a
  obtain ⟨x,hx,hy⟩ := a
  exact ⟨j,x,⟨hx.1,hy⟩,⟨hx.2,fun e => hy (b ⟨hx.1,e⟩)⟩,b⟩

lemma common (h : IsCompleteFlag U) (v : IsCompleteFlag V) :
    ∃ (p : Equiv.Perm (Fin n)) (x : Fin n → Fin n → K),
      ∀ i, Step U i (x i) ∧ Step V (p i) (x i) := by
  choose p x hx using earliest h v
  have ne : ∀ i j, i < j → p i ≠ p j := by
    intro i j l e
    have a := (hx i).2.1
    rw [e] at a
    have b := (hx j).2.1.1
    rw [grow v a] at b
    obtain ⟨y,hy,z,hz,he⟩ := mem_sup.mp b
    have c : K ∙ x i ≤ U j.castSucc :=
      (span_singleton_le_iff_mem _ _).mpr (h.1 (show i.succ ≤ j.castSucc from l) (hx i).1.1)
    have d := c hz
    have f := (U j.succ).sub_mem (hx j).1.1 (h.1 (Fin.castSucc_le_succ j) d)
    rw [← he,add_sub_cancel_right] at f
    apply (hx j).1.2
    rw [← he]
    exact ((U j.castSucc).add_mem ((hx j).2.2 ⟨f,hy⟩) d)
  have inj : Function.Injective p := by
    intro i j e
    exact le_antisymm (le_of_not_gt (fun l => ne j i l e.symm))
      (le_of_not_gt (fun l => ne i j l e))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj), x,
    fun i => ⟨(hx i).1,(hx i).2.1⟩⟩

lemma filtered (p : Equiv.Perm (Fin n)) (k : Fin (n+1)) :
    coordSubspace K (Finset.univ.filter (fun i => (p i).val < k.val)) =
    span K (Pi.basisFun K (Fin n) '' {i | (p i).val < k.val}) := by
  rw [coords]
  simp

lemma chamber (hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1) (h : IsCompleteFlag U)
    (a : ∀ k, diagTorus K n ≤ stabSubspace (U k)) :
    ∃! σ : Equiv.Perm (Fin n), ∀ k : Fin (n+1),
      U k = coordSubspace K (Finset.univ.filter (fun i => (σ.symm i).val < k.val)) := by
  have ex (i : Fin n) : ∃ j, Step U i (Pi.basisFun K (Fin n) j) := by
    obtain ⟨I,e⟩ := classify hc _ (a i.succ)
    by_contra! hn
    apply gap h i
    rw [e,coords]
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    by_contra b
    exact hn j ⟨by rw [e,unit_mem]; exact hj,b⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j e
    have b := hf i
    rw [e] at b
    exact distinct h b (hf j)
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨p, fun k => ?_, ?_⟩
  · rw [filtered]
    apply adapted h
    intro i
    have b : Step U (p.symm i) (Pi.basisFun K (Fin n) (p (p.symm i))) := hf _
    rwa [p.apply_symm_apply] at b
  · intro q hq
    apply Equiv.ext
    intro i
    have b (k) : Pi.basisFun K (Fin n) (p i) ∈ U k ↔ (q.symm (p i)).val < k.val := by
      rw [hq, unit_mem]
      simp
    have d := (b i.succ).mp (hf i).1
    have e := mt (b i.castSucc).mpr (hf i).2
    simp only [Fin.val_succ, Fin.val_castSucc] at d e
    have eq : q.symm (p i) = i := Fin.ext (by omega)
    exact (q.symm_apply_eq.mp eq).symm

lemma count (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun I => I.Nonempty ∧ I ≠ Finset.univ)).card = 2 ^ n - 2 := by
  have : NeZero n := ⟨by omega⟩
  have e : ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun I => I.Nonempty ∧ I ≠ Finset.univ)) = ({∅,Finset.univ} : Finset (Finset (Fin n)))ᶜ := by
    ext I
    simp [Finset.nonempty_iff_ne_empty]
  rw [e,Finset.card_compl]
  simp [Fintype.card_finset,Ne.symm (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset (Fin n)) ≠ ∅)]

lemma mapped (x : Fin n → Fin n → K) (g : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (eg : ∀ i, g (Pi.basisFun K (Fin n) i) = x i)
    (h : IsCompleteFlag U) (p : Equiv.Perm (Fin n)) (hx : ∀ i, Step U (p i) (x i))
    (k : Fin (n+1)) :
    U k = (coordSubspace K (Finset.univ.filter (fun i => (p i).val < k.val))).map g.toLinearMap := by
  rw [filtered,map_span,Set.image_image]
  simpa only [LinearEquiv.coe_coe,eg] using adapted h x p hx k

end OMA.Aux_mo_91580
open OMA.Aux_mo_91580

theorem OMA.solution : type_of% @OMA.S_mo_91580.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro K _ hc n
    refine ⟨?_,?_,count⟩
    · intro W hw ht
      constructor
      · intro a
        obtain ⟨I,rfl⟩ := classify hc W a
        refine ⟨I,?_,?_,rfl⟩
        · by_contra b
          apply hw
          rw [Finset.not_nonempty_iff_eq_empty.mp b,coords]
          simp
        · intro e
          apply ht
          subst I
          exact eq_top_iff.mpr (fun x _ i hi => (hi (Finset.mem_univ i)).elim)
      · rintro ⟨I,_,_,rfl⟩
        exact fixed I
    · intro I J e
      ext i
      rw [← unit_mem (K := K),e,unit_mem]
  · intro K _ n g W
    rw [stable,stable]
    constructor
    · intro h d hd x hx
      have a := h _ (Subgroup.mem_map.mpr ⟨d,hd,rfl⟩) (g x) hx
      change g (d (g.symm (g x))) ∈ W at a
      rwa [g.symm_apply_apply] at a
    · rintro h _ ⟨d,hd,rfl⟩ x hx
      exact h d hd (g.symm x) (show g (g.symm x) ∈ W by simpa)
  · intro K _ hc n U h
    refine ⟨chamber hc h,?_⟩
    rintro ⟨p,hp,_⟩ k
    rw [hp]
    exact fixed _
  · intro K _ n U V h v
    obtain ⟨p,x,hx⟩ := common h v
    have hu : ∀ i, Step U ((Equiv.refl _) i) (x i) := fun i => (hx i).1
    have sp : ⊤ ≤ span K (Set.range x) := by
      rw [← last h,adapted h x (Equiv.refl _) hu]
      exact span_mono (Set.image_subset_range _ _)
    have li := linearIndependent_of_top_le_span_of_card_eq_finrank sp (by simp)
    let g := (Pi.basisFun K (Fin n)).equiv (Module.Basis.mk li sp) (Equiv.refl _)
    have eg : ∀ i, g (Pi.basisFun K (Fin n) i) = x i := by
      intro i
      simp only [g,Module.Basis.equiv_apply,Module.Basis.mk_apply,Equiv.refl_apply]
    exact ⟨g,p.symm,fun k => ⟨mapped x g eg h (Equiv.refl _) hu k,
      mapped x g eg v p (fun i => (hx i).2) k⟩⟩
