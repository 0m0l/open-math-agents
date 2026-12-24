import OMAStatements.S_mo_489833

namespace OMA.CompactFamilies

open Set Filter Function Metric
open scoped Topology
private abbrev C := ℕ → Bool
noncomputable local instance : MetricSpace C := PiNat.metricSpaceOfDiscreteUniformity (fun _ => DiscreteUniformity.eq_principal_setRelId Bool)

private def active (a : C) := ∀ n, ∃ j ≥ n, a (2*j)=true
private def data (a : C) (j : ℕ) := a (2*j+1)
private def mix (u v : C) (j : ℕ) := if j%2=0 then v (j/2) else u (j/2)
private theorem mix_even (u v : C) (j : ℕ) : mix u v (2*j)=v j := by
  simp [mix]
private theorem mix_odd (u v : C) (j : ℕ) : mix u v (2*j+1)=u j := by
  simp [mix,show (2*j+1)/2=j by omega]
private def hit (a : C) := ∃ j, a (2*j)=true
private theorem hit_of {a : C} (ha : active a) : hit a := by obtain ⟨j,_,h⟩ := ha 0; exact ⟨j,h⟩
private noncomputable def first (a : C) : ℕ := by
  classical
  exact if h : hit a then Nat.find h else 0
private theorem first_eq {a : C} (ha : hit a) : first a=Nat.find ha := by simp only [first,dif_pos ha]
private theorem first_mark {a : C} (ha : hit a) : a (2*first a)=true := by rw [first_eq ha]; exact Nat.find_spec ha
private theorem first_le {a : C} (ha : hit a) {j : ℕ} (hj : a (2*j)=true) : first a≤j := by
  rw [first_eq ha]; exact Nat.find_min' ha hj
private def marked (n : ℕ) : C := fun j => decide (n≤j)
private theorem mix_marked (u : C) (n : ℕ) : active (mix u (marked n)) := by
  intro m
  exact ⟨max m n,le_max_left _ _,by rw [mix_even]; simp [marked]⟩
private theorem first_mix (u : C) (n : ℕ) : first (mix u (marked n))=n := by
  have ha := hit_of (mix_marked u n)
  apply le_antisymm (first_le ha (by simp [mix_even,marked]))
  simpa [mix_even,marked] using first_mark ha
private def Small {X : Type} [MetricSpace X] (p : C → X) := ∀ ε > 0, ∃ n : ℕ,
  ∀ a b, active a → active b → (∀ i<n, a i=b i) → dist (p a) (p b)<ε

private lemma cube_modulus {X : Type} [MetricSpace X] {p : C → X} (hp : Continuous p) :
    ∀ ε > 0, ∃ n : ℕ, ∀ a b : C, (∀ i<n, a i=b i) → dist (p a) (p b)<ε := by
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hp) ε he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1/2:ℝ)<1)
  refine ⟨n,fun a b hab => h ?_⟩
  exact (PiNat.mem_cylinder_iff_dist_le.mp (show a ∈ PiNat.cylinder b n from hab)).trans_lt hn

private theorem retract_approx (A : ℕ → Set C) (mono : Monotone A)
    (R : ℕ → C → C) (fix : ∀ n, ∀ x ∈ A n, R n x=x) (lip : ∀ n, LipschitzWith 1 (R n)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ closure (⋃ i, A i), dist (R n x) x<ε := by
  intro ε he
  let U := fun n => ⋃ z ∈ A n, ball z (ε/3)
  have hu (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hm : Monotone U := by
    intro i j hij z hz
    obtain ⟨a,ha,hh⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨a,mono hij ha,hh⟩
  have cover : closure (⋃ i, A i) ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨a,ha,h⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨a,hi,h⟩⟩
  obtain ⟨N,hN⟩ := isClosed_closure.isCompact.elim_directed_cover U hu cover hm.directed_le
  refine ⟨N,?_⟩
  intro n hn x hx
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp (hN hx)
  change dist x a < ε/3 at h
  have hclose := (lip n).dist_le_mul x a
  rw [fix n a (mono hn ha)] at hclose
  simp only [NNReal.coe_one,one_mul] at hclose
  linarith [dist_triangle (R n x) a x,dist_comm a x]

private theorem parametrize {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (K : ℕ → Set X) (closed : ∀ n, IsClosed (K n)) (mono : Monotone K) (non : (K 0).Nonempty) :
    ∃ p : C → X, Small p ∧ p '' {a | active a} = ⋃ n, K n := by
  classical
  obtain ⟨q,cq,sq⟩ := exists_nat_bool_continuous_surjective_of_compact X
  let A (n : ℕ) := q ⁻¹' K n
  have cA (n : ℕ) : IsClosed (A n) := (closed n).preimage cq
  have mA : Monotone A := fun _ _ h => preimage_mono (mono h)
  have nA (n : ℕ) : (A n).Nonempty := (non.mono (mono (Nat.zero_le n))).preimage sq
  choose R fix ran lip using fun n => PiNat.exists_lipschitz_retraction_of_isClosed (cA n) (nA n)
  let L := closure (⋃ i, A i)
  have hL : L.Nonempty := (nA 0).mono ((subset_iUnion A 0).trans subset_closure)
  obtain ⟨r,fr,rr,lr⟩ := PiNat.exists_lipschitz_retraction_of_isClosed (s:=L) isClosed_closure hL
  have Rlip (n : ℕ) : LipschitzWith 1 (R n) := lip n
  have rlip : LipschitzWith 1 r := lr
  let p (a : C) := q (R (first a) (r (data a)))
  refine ⟨p,?_,?_⟩
  · intro ε he
    obtain ⟨δ,hd,hq⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cq) ε he
    obtain ⟨N,hN⟩ := retract_approx A mA R fix lip (δ/3) (by positivity)
    obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (by positivity : 0<δ/3) (by norm_num : (1/2:ℝ)<1)
    refine ⟨2*(max N M)+2,?_⟩
    intro a b ha hb hab
    have hmN := le_max_left N M
    have hmM := le_max_right N M
    have da : data a ∈ PiNat.cylinder (data b) M := fun i hi => hab (2*i+1) (by omega)
    have dr := rlip.dist_le_mul (data a) (data b)
    simp only [NNReal.coe_one,one_mul] at dr
    have hdist := dr.trans_lt ((PiNat.mem_cylinder_iff_dist_le.mp da).trans_lt hM)
    change dist (q _) (q _) < ε
    apply hq
    by_cases eq : first a=first b
    · rw [eq]
      have h := (Rlip (first b)).dist_le_mul (r (data a)) (r (data b))
      simp only [NNReal.coe_one,one_mul] at h; linarith
    · have early {u v : C} (hu : active u) (hv : active v)
          (same : ∀ i < 2*(max N M)+2, u i=v i) (less : first u<N) : first v=first u := by
        have z := first_mark (hit_of hu)
        rw [same (2*first u) (by omega)] at z
        have le := first_le (hit_of hv) z
        have y := first_mark (hit_of hv)
        rw [←same (2*first v) (by omega)] at y
        exact le_antisymm le (first_le (hit_of hu) y)
      have na : N ≤ first a := by by_contra! e; exact eq (early ha hb hab e).symm
      have nb : N ≤ first b := by by_contra! e; exact eq (early hb ha (fun i hi => (hab i hi).symm) e)
      have lrng (s : C) : r s ∈ L := rr ▸ mem_range_self s
      have aa := hN _ na _ (lrng (data a))
      have bb := hN _ nb _ (lrng (data b))
      calc _ ≤ dist (R (first a) (r (data a))) (r (data a)) +
            dist (r (data a)) (r (data b)) + dist (r (data b)) (R (first b) (r (data b))) :=
              dist_triangle4 _ _ _ _
           _ < δ := by rw [dist_comm (r (data b))]; linarith
  · ext x
    constructor
    · rintro ⟨a,_,rfl⟩
      apply mem_iUnion.mpr
      refine ⟨first a,?_⟩
      change R (first a) (r (data a)) ∈ A (first a)
      rw [←ran]; exact mem_range_self _
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      obtain ⟨a,rfl⟩ := sq x
      have aA : a ∈ A n := hn
      have aL : a ∈ L := subset_closure (mem_iUnion.mpr ⟨n,aA⟩)
      refine ⟨mix a (marked n),mix_marked a n,?_⟩
      have mq : data (mix a (marked n))=a := funext (mix_odd _ _)
      simp only [p,first_mix,mq,fr a aL,fix n a aA]

private theorem outside {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] (h : C → X)
    (ch : Continuous h) (ih : Injective h) : ∃ p : C → X, Small p ∧
      p '' {a | active a} = (h '' {a | active a})ᶜ := by
  let S (n : ℕ) := {a : C | ∀ j ≥ n, a (2*j)=false}
  have cS (n : ℕ) : IsClosed (S n) := by
    have eq : S n = ⋂ j, ⋂ (_ : n≤j), {a : C | a (2*j)=false} := by ext; simp [S]
    rw [eq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
  have mS : Monotone S := fun _ _ hij _ hz j hj => hz j (hij.trans hj)
  let K (n : ℕ) := h '' S n ∪ {x : X | 1 ≤ (n+1:ℝ)*infDist x (range h)}
  have cK (n : ℕ) : IsClosed (K n) := ((cS n).isCompact.image ch).isClosed.union
    (isClosed_le continuous_const (continuous_const.mul (continuous_infDist_pt _)))
  have mK : Monotone K := by
    intro i j hij x hx
    obtain hx|hx := hx
    · exact Or.inl (image_mono (mS hij) hx)
    · apply Or.inr
      exact hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) infDist_nonneg)
  have nK : (K 0).Nonempty := ⟨h (fun _ => false),Or.inl ⟨_,fun _ _ => rfl,rfl⟩⟩
  obtain ⟨p,hp,ep⟩ := parametrize K cK mK nK
  refine ⟨p,hp,ep.trans ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,eq⟩|far := hn
    · obtain rfl := ih eq
      obtain ⟨j,hj,e⟩ := ha n
      have := hb j hj
      simp_all
    · change 1 ≤ _ * infDist (h a) (range h) at far
      rw [infDist_zero_of_mem (mem_range_self a),mul_zero] at far
      norm_num at far
  · intro hx
    by_cases inside : x∈range h
    · obtain ⟨a,rfl⟩ := inside
      have notA : ¬active a := fun ha => hx ⟨a,ha,rfl⟩
      change ¬∀ n, ∃ j ≥ n, a (2*j)=true at notA
      push Not at notA
      obtain ⟨n,hn⟩ := notA
      exact mem_iUnion.mpr ⟨n,Or.inl ⟨a,fun j hj => by simpa using hn j hj,rfl⟩⟩
    · have pos := (isCompact_range ch).isClosed.notMem_iff_infDist_pos (range_nonempty h) |>.mp inside
      obtain ⟨n,hn⟩ := exists_nat_ge (1 / infDist x (range h))
      refine mem_iUnion.mpr ⟨n,Or.inr ?_⟩
      exact (div_le_iff₀ pos).mp hn |>.trans (by nlinarith)

private def pre (u : Bool × Bool) (a : C) : C
  | 0 => u.1
  | 1 => u.2
  | j+2 => a j
private def tail (a : C) (j : ℕ) := a (j+2)
private theorem pre_tail (a : C) : pre (a 0,a 1) (tail a)=a := by
  funext j; rcases j with _|(_|j) <;> rfl
private theorem pre_active {a : C} (ha : active a) (u : Bool × Bool) : active (pre u a) := by
  intro n
  obtain ⟨j,hj,m⟩ := ha n
  refine ⟨j+1,by omega,?_⟩
  rw [show 2*(j+1)=2*j+2 by omega]; exact m
private theorem tail_active {a : C} (ha : active a) : active (tail a) := by
  intro n
  obtain ⟨j,hj,m⟩ := ha (n+1)
  refine ⟨j-1,by omega,?_⟩
  change a (2*(j-1)+2)=true
  rw [show 2*(j-1)+2=2*j by omega]; exact m
private theorem pre_agree (u : Bool × Bool) (a b : C) {n : ℕ} (e : ∀ i<n,a i=b i) :
    ∀ i<n+1,pre u a i=pre u b i := by
  intro i hi
  rcases i with _|(_|j)
  · rfl
  · rfl
  · exact e j (by omega)

open OMA.S_mo_489833

private theorem build {X : Type} [MetricSpace X] (h : C → X) (ch : Continuous h) (ih : Injective h)
    (p : C → X) (hp : Small p) (range_p : p '' {a | active a}=(h '' {a | active a})ᶜ) :
    ∃ k : ℕ, ∃ f : Fin k → X → X, Contracting f ∧ (⋃ i, range (f i))=univ := by
  classical
  let D := h '' {a | active a}
  let base : C := fun _ => true
  have ab : active base := fun n => ⟨n,le_rfl,rfl⟩
  let enc (x : X) := if hy : x∈D then hy.choose else base
  have enc_h {a : C} (ha : active a) : enc (h a)=a := by
    have hy : h a∈D := ⟨a,ha,rfl⟩
    simp only [enc,dif_pos hy]; exact ih hy.choose_spec.2
  have enc_p {a : C} (ha : active a) : enc (p a)=base := by
    have hy : p a∈p '' {a | active a} := ⟨a,ha,rfl⟩
    rw [range_p] at hy
    exact dif_neg hy
  have ae (x : X) : active (enc x) := by
    by_cases hy : x∈D
    · have henc : enc x=hy.choose := dif_pos hy
      rw [henc]
      exact hy.choose_spec.1
    · simpa only [enc,dif_neg hy] using ab
  let I := Option (Bool × Bool)
  let key := (Fintype.equivFin I).symm
  let action (z : I) (a : C) := match z with
    | none => p a
    | some u => h (pre u a)
  let f := fun i x => action (key i) (enc x)
  refine ⟨Fintype.card I,f,?_,?_⟩
  · have common (w : List (Fin (Fintype.card I))) (x y : X) :
        ∀ j<w.length, enc (comp f w x) j=enc (comp f w y) j := by
      induction w with
      | nil => simp
      | cons i w ihw =>
        change ∀ j<w.length+1, enc (action (key i) (enc (comp f w x))) j=
          enc (action (key i) (enc (comp f w y))) j
        cases key i with
        | none => simp only [action,enc_p (ae _),implies_true]
        | some u =>
          simp only [action,enc_h (pre_active (ae _) u)]
          exact pre_agree u _ _ ihw
    intro ε he
    obtain ⟨M,hM⟩ := hp (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := cube_modulus ch (ε/2) (by positivity)
    refine ⟨max M N+1,?_⟩
    intro w hw
    cases w with
    | nil => simp at hw
    | cons i w =>
      have len : w.length=max M N := by simpa using hw
      apply lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (by positivity : 0≤ε/2) ?_) (by linarith)
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      have e := common w x y
      change dist (action (key i) (enc (comp f w x))) (action (key i) (enc (comp f w y))) ≤ ε/2
      cases key i with
      | none => exact (hM _ _ (ae _) (ae _) (fun j hj => e j (len ▸ hj.trans_le (le_max_left _ _)))).le
      | some u => exact (hN _ _ (fun j hj => pre_agree u _ _ e j (by rw [len]; have := le_max_right M N; omega))).le
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x∈D
    · obtain ⟨a,ha,rfl⟩ := hx
      let u := (a 0,a 1)
      refine mem_iUnion.mpr ⟨key.symm (some u),h (tail a),?_⟩
      simp only [f,Equiv.apply_symm_apply,action,enc_h (tail_active ha),u,pre_tail]
    · have hy : x∈p '' {a | active a} := range_p ▸ hx
      obtain ⟨a,ha,rfl⟩ := hy
      refine mem_iUnion.mpr ⟨key.symm none,h a,?_⟩
      simp only [f,Equiv.apply_symm_apply,action,enc_h ha]

end OMA.CompactFamilies

open OMA.CompactFamilies OMA.S_mo_489833 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_489833.main := by
  intro X _ _ noisol
  cases isEmpty_or_nonempty X with
  | inl h =>
    let _ := h
    refine ⟨1,fun _ => id,?_,?_⟩
    · intro ε he
      exact ⟨0,fun w _ => by simpa only [Set.range_eq_empty,Metric.diam_empty] using he⟩
    · exact Set.eq_univ_of_forall fun x => isEmptyElim x
  | inr h =>
    let _ := h
    have perf : Perfect (univ : Set X) := ⟨isClosed_univ,fun x _ => by simpa [AccPt] using noisol x⟩
    obtain ⟨c,_,cc,ic⟩ := perf.exists_nat_bool_injection univ_nonempty
    obtain ⟨p,hp,rp⟩ := outside c cc ic
    exact build c cc ic p hp rp
