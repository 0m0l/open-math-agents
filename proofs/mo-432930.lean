import OMAStatements.S_mo_432930

namespace OMA.Iwasawa

open OMA.S_mo_432930 MeasureTheory Set
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable {U K : Subgroup G} {dg : Measure G} {du : Measure U}

private noncomputable def mark {X : Type} (s : Set X) : X → ℝ≥0∞ :=
  s.indicator fun _ => 1

private theorem mark_meas {X : Type} [MeasurableSpace X] {s : Set X} (h : MeasurableSet s) :
    Measurable (mark s) := measurable_const.indicator h

private theorem intMark {X : Type} [MeasurableSpace X] (μ : Measure X) {s : Set X} (h : MeasurableSet s) :
    ∫⁻ x, mark s x ∂μ = μ s := by simp [mark,lintegral_indicator h]

private theorem writeCell {t g : G} : g∈cell U K t ↔ ∃ (u : U) (k : K), g=u.val*t*k.val := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,⟨_,hu⟩,by dsimp; group⟩
  · rintro ⟨u,k,rfl⟩
    refine ⟨u,?_⟩
    simpa [mul_assoc] using k.property

private theorem openCell (o : IsOpen (K : Set G)) (t : G) : IsOpen (cell U K t) := by
  have eq : cell U K t=⋃ u : U, (fun g : G => t⁻¹*(u.val⁻¹*g)) ⁻¹' (K : Set G) := by
    ext g; simp [cell]
  rw [eq]; exact isOpen_iUnion fun u => o.preimage (by fun_prop)

private theorem openStab (o : IsOpen (K : Set G)) (t : G) : IsOpen (stab U K t) :=
  o.preimage (by fun_prop : Continuous (fun u : U => t⁻¹*u.val*t))

private theorem compactStab (c : IsCompact (K : Set G)) (cl : IsClosed (U : Set G)) (t : G) :
    IsCompact (stab U K t) := by
  let a := (Homeomorph.mulLeft t⁻¹).trans (Homeomorph.mulRight t)
  exact cl.isClosedEmbedding_subtypeVal.isCompact_preimage (a.isClosedEmbedding.isCompact_preimage c)

private theorem weight [du.IsHaarMeasure] (o : IsOpen (K : Set G)) (c : IsCompact (K : Set G))
    (cl : IsClosed (U : Set G)) (t : G) :
    (du (stab U K t))⁻¹ * du (stab U K t)=1 := by
  apply ENNReal.inv_mul_cancel
  · exact ((openStab o t).measure_pos du ⟨1,by simp [stab]⟩).ne'
  · exact (compactStab c cl t).measure_lt_top.ne

private theorem factor [dg.IsMulLeftInvariant] (o : IsOpen (K : Set G)) (a : G) (f : G → ℝ≥0∞) :
    ∫⁻ k in (K : Set G), f (a*k) ∂dg = ∫⁻ g, mark (K:Set G) (a⁻¹*g)*f g ∂dg := by
  rw [←lintegral_mul_left_eq_self (μ:=dg) (fun g => mark (K:Set G) (a⁻¹*g)*f g) a]
  simp only [inv_mul_cancel_left]
  rw [←lintegral_indicator o.measurableSet]
  apply lintegral_congr; intro k
  by_cases hk : k∈K <;> simp [mark,hk]

private theorem forward [du.IsMulLeftInvariant] (o : IsOpen (K : Set G)) (t g : G) :
    ∫⁻ u : U, mark (K:Set G) ((u.val*t)⁻¹*g) ∂du =
      du (stab U K t)*mark (cell U K t) g := by
  classical
  by_cases h : g∈cell U K t
  · obtain ⟨a,k,rfl⟩ := writeCell.mp h
    rw [show mark (cell U K t) (a.val*t*k.val)=1 by simp [mark,h],mul_one]
    calc
      _ = ∫⁻ u : U, mark (stab U K t) (a⁻¹*u) ∂du := by
        apply lintegral_congr; intro u
        have eq : (u.val*t)⁻¹*(a.val*t*k.val)=(t⁻¹*a.val⁻¹*u.val*t)⁻¹*k.val := by group
        rw [eq]; simp only [mark,Set.indicator_apply,SetLike.mem_coe,K.mul_mem_cancel_right k.property,
          Subgroup.inv_mem_iff,stab,Set.mem_setOf_eq,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]
      _ = _ := (lintegral_mul_left_eq_self _ _).trans (intMark du (openStab o t).measurableSet)
  · have miss (u : U) : (u.val*t)⁻¹*g∉K := fun yes => h ⟨u,by simpa [mul_assoc] using yes⟩
    have z (u : U) : mark (K:Set G) ((u.val*t)⁻¹*g)=0 := Set.indicator_of_notMem (miss u) _
    calc
      _ = ∫⁻ _u : U, (0 : ℝ≥0∞) ∂du := lintegral_congr z
      _ = _ := by simp [mark,h]

private theorem backward [du.IsMulRightInvariant] (o : IsOpen (K : Set G)) (t g : G) :
    ∫⁻ u : U, mark (K:Set G) (t⁻¹*(u.val*g)) ∂du =
      du (stab U K t)*mark (cell U K t) g := by
  classical
  by_cases h : g∈cell U K t
  · obtain ⟨a,k,rfl⟩ := writeCell.mp h
    rw [show mark (cell U K t) (a.val*t*k.val)=1 by simp [mark,h],mul_one]
    calc
      _ = ∫⁻ u : U, mark (stab U K t) (u*a) ∂du := by
        apply lintegral_congr; intro u
        have eq : t⁻¹*(u.val*(a.val*t*k.val))=(t⁻¹*(u.val*a.val)*t)*k.val := by group
        rw [eq]; simp only [mark,Set.indicator_apply,SetLike.mem_coe,K.mul_mem_cancel_right k.property,
          stab,Set.mem_setOf_eq,Subgroup.coe_mul]
      _ = _ := (lintegral_mul_right_eq_self _ _).trans (intMark du (openStab o t).measurableSet)
  · have miss (u : U) : t⁻¹*(u.val*g)∉K := fun yes => h ⟨u⁻¹,by simpa using yes⟩
    simp [mark,h,miss]

private theorem cellInt [dg.IsMulLeftInvariant] [du.IsMulLeftInvariant] [SFinite dg] [SFinite du]
    (o : IsOpen (K : Set G)) (t : G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u : U, ∫⁻ k in (K : Set G), f (u.val*t*k) ∂dg ∂du = du (stab U K t)*∫⁻ g in cell U K t, f g ∂dg := by
  let F := fun (u : U) (g : G) => mark (K:Set G) ((u.val*t)⁻¹*g)*f g
  have joint : Measurable (Function.uncurry F) := ((mark_meas o.measurableSet).comp
    (by fun_prop : Measurable (fun p : U × G => (p.1.val*t)⁻¹*p.2))).mul (hf.comp measurable_snd)
  calc
    _ = ∫⁻ u : U, ∫⁻ g, F u g ∂dg ∂du := by apply lintegral_congr; intro u; exact factor o _ _
    _ = ∫⁻ g, ∫⁻ u : U, F u g ∂du ∂dg := lintegral_lintegral_swap joint.aemeasurable
    _ = ∫⁻ g, du (stab U K t)*((cell U K t).indicator f g) ∂dg := by
      apply lintegral_congr; intro g
      dsimp only [F]; rw [lintegral_mul_const (f:=fun u : U => mark (K:Set G) ((u.val*t)⁻¹*g)) (f g) ((mark_meas o.measurableSet).comp (by fun_prop)),forward o]
      by_cases hg : g∈cell U K t <;> simp [mark,hg]
    _ = _ := by rw [lintegral_const_mul _ (hf.indicator (openCell o t).measurableSet),lintegral_indicator (openCell o t).measurableSet]

private theorem whole {ι : Type} [Countable ι] (t : ι → G) [dg.IsHaarMeasure] [du.IsHaarMeasure]
    [SFinite dg] [SFinite du] (o : IsOpen (K:Set G)) (c : IsCompact (K:Set G)) (cl : IsClosed (U:Set G))
    (dec : ∀ g, ∃! i, g∈cell U K (t i)) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂dg = ∑' i, (du (stab U K (t i)))⁻¹*
      ∫⁻ u : U, ∫⁻ k in (K:Set G), f (u.val*t i*k) ∂dg ∂du := by
  have cover : ⋃ i, cell U K (t i)=Set.univ := by
    ext g; simpa using (dec g).exists
  have dis : Pairwise (fun i j => Disjoint (cell U K (t i)) (cell U K (t j))) :=
    fun i j ne => Set.disjoint_left.mpr fun g a b => ne ((dec g).unique a b)
  have eq := lintegral_iUnion (μ:=dg) (fun i => (openCell o (t i)).measurableSet) dis f
  rw [cover,Measure.restrict_univ] at eq; rw [eq]
  apply tsum_congr; intro i
  rw [cellInt o _ hf,←mul_assoc,weight o c cl,one_mul]

private theorem projMeas : Measurable (proj U) :=
  measurable_quotient_mk''.comp measurable_inv

private theorem projLeft (u : U) (g : G) : proj U (u.val*g)=proj U g := by
  unfold proj; rw [mul_inv_rev]
  exact QuotientGroup.mk_mul_of_mem _ (U.inv_mem u.property)

private theorem quotInt {ι : Type} [Countable ι] (t : ι → G) [dg.IsHaarMeasure] [du.IsHaarMeasure]
    [du.IsMulRightInvariant] [SFinite dg] [SFinite du] (o : IsOpen (K:Set G)) (c : IsCompact (K:Set G))
    (cl : IsClosed (U:Set G)) (dec : ∀ g, ∃! i, g∈cell U K (t i)) {dq : Measure (G ⧸ U)}
    (weil : Weil U dg du dq) {h : G ⧸ U → ℝ≥0∞} (mh : Measurable h) :
    ∫⁻ q, h q ∂dq = ∑' i, (du (stab U K (t i)))⁻¹*∫⁻ k in (K:Set G), h (proj U (t i*k)) ∂dg := by
  classical
  let w i := (du (stab U K (t i)))⁻¹
  let s (i : ι) (g : G) := w i*mark (K:Set G) ((t i)⁻¹*g)
  let z (g : G) := ∑' i, s i g
  have ms (i : ι) : Measurable (s i) := measurable_const.mul ((mark_meas o.measurableSet).comp (measurable_const_mul _))
  have mz : Measurable z := Measurable.ennreal_tsum ms
  have fiber (g : G) : ∫⁻ u : U, z (u.val*g) ∂du=1 := by
    dsimp only [z]
    rw [lintegral_tsum (f:=fun i (u:U) => s i (u.val*g)) (fun i => ((ms i).comp (by fun_prop : Measurable (fun u : U => u.val*g))).aemeasurable)]
    have part (i : ι) : ∫⁻ u : U, s i (u.val*g) ∂du = mark (cell U K (t i)) g := by
      dsimp only [s]
      rw [lintegral_const_mul (f:=fun u : U => mark (K:Set G) ((t i)⁻¹*(u.val*g))) _ ((mark_meas o.measurableSet).comp (by fun_prop :
        Measurable (fun u : U => (t i)⁻¹*(u.val*g)))),backward o,←mul_assoc,show w i*du (stab U K (t i))=1 from weight o c cl _,one_mul]
    simp_rw [part]
    obtain ⟨i,hi,uniq⟩ := dec g
    rw [tsum_eq_single i]
    · simp [mark,hi]
    · intro j ne
      exact Set.indicator_of_notMem (fun hj => ne (uniq j hj)) _
  let f (g : G) := z g*h (proj U g)
  have hm := mh.comp (projMeas (U:=U))
  have eq := weil f h (mz.mul hm) mh (fun g => by
    dsimp only [f]; simp_rw [projLeft]
    rw [lintegral_mul_const (f:=fun u : U => z (u.val*g)) (h (proj U g)) (mz.comp (by fun_prop : Measurable (fun u : U => u.val*g))),fiber,one_mul])
  rw [eq]
  have form (g : G) : f g=∑' i, s i g*h (proj U g) := ENNReal.tsum_mul_right.symm
  simp_rw [form]
  rw [lintegral_tsum (f:=fun i g => s i g * h (proj U g)) (fun i => ((ms i).mul hm).aemeasurable)]
  apply tsum_congr; intro i
  simp only [s,mul_assoc]
  rw [lintegral_const_mul (f:=fun a : G => mark (K:Set G) ((t i)⁻¹*a)*h (proj U a)) _ (((mark_meas o.measurableSet).comp (measurable_const_mul _)).mul hm)]
  congr 1
  exact (factor o (t i) (fun g => h (proj U g))).symm

end OMA.Iwasawa

theorem OMA.solution : type_of% @OMA.S_mo_432930.main := by
  intro n F nf ms bs sc O pi
  dsimp only
  intro dg du hg hu ur sd su ko kc uc kg ku dec
  exact ⟨fun f hf => OMA.Iwasawa.whole _ ko kc uc dec hf,
    fun dq hw h hh => OMA.Iwasawa.quotInt _ ko kc uc dec hw hh⟩
