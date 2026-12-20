import OMAStatements.S_mo_484045
import Mathlib

-- Problem: mo-484045
-- Upstream: https://mathoverflow.net/questions/484045
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped unitInterval NNReal

open OMA.S_mo_484045
namespace OMA.Aux_mo_484045
open ContinuousMap Set Filter Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma post {f : C(Y,Y)} (h : Homotopic f (.id Y)) :
    Homotopic (⟨comp f, continuous_postcomp f⟩ : C(C(X,Y), C(X,Y))) (.id _) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨fun p => H.toContinuousMap.comp (prodMk (const X p.1) p.2),
    (continuous_postcomp _).comp continuous_prodMk_const⟩,
    fun g => ContinuousMap.ext fun x => H.map_zero_left (g x),
    fun g => ContinuousMap.ext fun x => H.map_one_left (g x)⟩⟩

lemma pre {f : C(X,X)} (h : Homotopic f (.id X)) :
    Homotopic (⟨fun g => g.comp f, continuous_precomp f⟩ : C(C(X,Y), C(X,Y))) (.id _) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun p => p.2.comp (H.toContinuousMap.curry p.1), ?_⟩,
    fun g => ContinuousMap.ext fun x => congrArg g (H.map_zero_left x),
    fun g => ContinuousMap.ext fun x => congrArg g (H.map_one_left x)⟩⟩
  simp_rw [continuous_iff_continuousAt, ContinuousAt, tendsto_nhds_compactOpen]
  rintro ⟨t,g⟩ K hK U hU h
  obtain ⟨V,W,hV,_,ht,hW,hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := t))
    hK (hU.preimage (g.continuous.comp H.continuous)) (by
      rintro ⟨s,x⟩ ⟨hs,hx⟩
      change s = t at hs
      subst s
      exact h hx)
  obtain ⟨L,hc,hL,hl⟩ := exists_compact_subset hV (ht rfl)
  refine eventually_of_mem (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hL) (ContinuousMap.eventually_mapsTo
    ((hc.prod hK).image H.continuous) hU ?_)) ?_
  · rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
    exact hsub (mk_mem_prod (hl hs) (hW hx))
  · rintro ⟨s,k⟩ ⟨hs,hk⟩ x hx
    exact hk (mem_image_of_mem H (mk_mem_prod hs hx))


lemma part0 : (∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        [LocallyCompactSpace X] [LocallyCompactSpace Z],
      Nonempty (C(X × Z, Y) ≃ₜ C(Z, C(X, Y)))) := by
  intros X Y Z _ _ _ _ _
  exact ⟨((Homeomorph.prodComm X Z).arrowCongr (Homeomorph.refl Y)).trans Homeomorph.curry⟩

lemma part1 : (∀ (X Y₁ Y₂ : Type) [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂],
      Nonempty (S_mo_484045.HomotopyEquiv Y₁ Y₂) → Nonempty (S_mo_484045.HomotopyEquiv C(X, Y₁) C(X, Y₂))) := by
  rintro X A B _ _ _ ⟨e⟩
  exact ⟨⟨⟨_, continuous_postcomp e.toFun⟩, ⟨_, continuous_postcomp e.invFun⟩,
    post e.left_inv, post e.right_inv⟩⟩

lemma part2 : (∀ (X₁ X₂ Y : Type) [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y],
      Nonempty (S_mo_484045.HomotopyEquiv X₁ X₂) → Nonempty (S_mo_484045.HomotopyEquiv C(X₁, Y) C(X₂, Y))) := by
  rintro A B Y _ _ _ ⟨e⟩
  exact ⟨⟨⟨_, continuous_precomp e.invFun⟩, ⟨_, continuous_precomp e.toFun⟩,
    pre e.left_inv, pre e.right_inv⟩⟩

variable (K : PointedSpace)
lemma red (a b : JamesRaw K) : jamesReduce K (jamesRawAppend a b) =
    jamesReduce K a ++ jamesReduce K b := by
  simp [jamesReduce, jamesRawAppend, List.ofFn_fin_append]

variable {M : Type} [TopologicalSpace M] [Monoid M] [ContinuousMul M]
lemma cp (f : C(K.carrier,M)) (n : ℕ) :
    Continuous (fun v : Fin n → K.carrier => ((List.ofFn v).map f).prod) := by
  induction n with
  | zero => simp; exact continuous_const
  | succ n ih =>
    simp only [List.ofFn_succ, List.map_cons, List.prod_cons]
    exact (f.continuous.comp (f := fun v : Fin (n+1) → K.carrier => v 0) (continuous_apply 0)).mul
      (ih.comp (f := fun v : Fin (n+1) → K.carrier => fun i : Fin n => v i.succ) (by fun_prop))

omit [ContinuousMul M] in
lemma rp (f : C(K.carrier,M)) (hf : f K.pt = 1) (a : JamesRaw K) :
    ((jamesReduce K a).map f).prod = ((List.ofFn a.2).map f).prod := by
  classical
  unfold jamesReduce
  induction List.ofFn a.2 with
  | nil => simp
  | cons x l ih =>
    simp at ih
    by_cases h : x = K.pt
    · subst x; simp [hf, ih]
    · simp [h, ih]

lemma part3 : (∀ K : PointedSpace,
      (∀ a b c : (JamesSpace K).carrier,
        jamesMul K (jamesMul K a b) c = jamesMul K a (jamesMul K b c)) ∧
      (∀ a : (JamesSpace K).carrier, jamesMul K (jamesOne K) a = a) ∧
      (∀ a : (JamesSpace K).carrier, jamesMul K a (jamesOne K) = a) ∧
      (∀ (M : Type) [TopologicalSpace M] [Monoid M] [ContinuousMul M]
          (f : C(K.carrier, M)), f K.pt = 1 →
        ∃! F : C((JamesSpace K).carrier, M),
          (∀ x : K.carrier, F ((jamesIncl K).toFun x) = f x) ∧
          F (jamesOne K) = 1 ∧
          (∀ a b : (JamesSpace K).carrier, F (jamesMul K a b) = F a * F b))) := by
  intro K
  refine ⟨?_,?_,?_,?_⟩
  · intro a b c
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    induction c using Quotient.inductionOn with | _ c =>
    apply Quotient.sound
    change jamesReduce K (jamesRawAppend (jamesRawAppend a b) c) =
      jamesReduce K (jamesRawAppend a (jamesRawAppend b c))
    simp [red]
  · intro a
    induction a using Quotient.inductionOn with | _ a =>
    apply Quotient.sound
    change jamesReduce K (jamesRawAppend ⟨0, Fin.elim0⟩ a) = jamesReduce K a
    rw [red]; rfl
  · intro a
    induction a using Quotient.inductionOn with | _ a =>
    apply Quotient.sound
    change jamesReduce K (jamesRawAppend a ⟨0, Fin.elim0⟩) = jamesReduce K a
    rw [red]; exact List.append_nil _
  intro M _ _ _ f hf
  let F : C((JamesSpace K).carrier,M) :=
    ⟨Quotient.lift (fun a => ((jamesReduce K a).map f).prod)
      (fun _ _ h => congrArg (fun l : List K.carrier => (l.map f).prod) h), by
        apply continuous_quot_lift
        apply continuous_sigma_iff.mpr
        intro n
        simp_rw [rp K f hf]
        exact cp K f n⟩
  have ev (a : JamesRaw K) : F (Quotient.mk (jamesSetoid K) a) =
      ((List.ofFn a.2).map f).prod := rp K f hf a
  refine ⟨F, ⟨?_,rfl,?_⟩,?_⟩
  · intro x
    exact (ev ⟨1,fun _ => x⟩).trans (by simp)
  · intro a b
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact (ev (jamesRawAppend a b)).trans (by
      rw [ev, ev]; simp [jamesRawAppend, List.ofFn_fin_append])
  rintro G ⟨gi,go,gm⟩
  apply ContinuousMap.ext
  intro a
  induction a using Quotient.inductionOn with | _ a =>
  rw [ev]
  obtain ⟨n,v⟩ := a
  induction n with
  | zero =>
    have e : v = Fin.elim0 := Subsingleton.elim _ _
    subst v
    exact go
  | succ n ih =>
    let b : JamesRaw K := ⟨n, fun i => v i.succ⟩
    have e : Quotient.mk (jamesSetoid K) ⟨n+1,v⟩ =
        jamesMul K ((jamesIncl K).toFun (v 0)) (Quotient.mk (jamesSetoid K) b) := by
      apply Quotient.sound
      change jamesReduce K ⟨n+1,v⟩ = jamesReduce K (jamesRawAppend ⟨1,fun _ => v 0⟩ b)
      simp [jamesReduce, jamesRawAppend, List.ofFn_fin_append, b, List.ofFn_succ]
    erw [e, gm, gi, ih b.2]
    simp [b, List.ofFn_succ]

lemma part4 : (∀ K : PointedSpace,
      (∀ m n : ℕ, m ≤ n → jamesFiltration K m ⊆ jamesFiltration K n) ∧
      (⋃ m : ℕ, jamesFiltration K m) = Set.univ ∧
      jamesFiltration K 0 = {jamesOne K} ∧
      jamesFiltration K 1 = Set.range (jamesIncl K).toFun) := by
  intro K
  refine ⟨?_,?_,?_,?_⟩
  · rintro m n h _ ⟨k,v,hk,rfl⟩
    exact ⟨k,v,hk.trans h,rfl⟩
  · apply eq_univ_of_forall
    intro a
    induction a using Quotient.inductionOn with | _ a =>
    exact mem_iUnion.mpr ⟨a.1,a.1,a.2,le_rfl,rfl⟩
  · ext a
    constructor
    · rintro ⟨n,v,h,rfl⟩
      obtain rfl := Nat.eq_zero_of_le_zero h
      exact congrArg (fun w => Quotient.mk (jamesSetoid K) ⟨0,w⟩)
        (Subsingleton.elim v Fin.elim0)
    · rintro rfl
      exact ⟨0, Fin.elim0,le_rfl,rfl⟩
  · ext a
    constructor
    · rintro ⟨n,v,h,rfl⟩
      interval_cases n
      · refine ⟨K.pt, (jamesIncl K).map_pt.trans ?_⟩
        exact congrArg (fun w => Quotient.mk (jamesSetoid K) ⟨0,w⟩)
          (Subsingleton.elim Fin.elim0 v)
      · exact ⟨v 0, congrArg (fun w => Quotient.mk (jamesSetoid K) ⟨1,w⟩)
          (show (fun _ => v 0) = v by funext i; rw [Subsingleton.elim i 0])⟩
    · rintro ⟨x,rfl⟩
      exact ⟨1,fun _ => x,le_rfl,rfl⟩

section
variable {A : Type} (d : A → ℕ)
def tails (k : ℕ) (a : A) : Set (List A) := {w | d a + wordDim d w = k}

noncomputable def splitWord (k : ℕ) (hk : 1 ≤ k) :
    (Σ a, ↥(tails d k a)) ≃ ↥(jamesCellsOfDim d k) := by
  refine Equiv.ofBijective (fun p => ⟨p.1 :: p.2.val, p.2.property⟩) ⟨?_,?_⟩
  · rintro ⟨a,⟨w,h⟩⟩ ⟨b,⟨v,g⟩⟩ e
    obtain ⟨rfl,rfl⟩ := List.cons.inj (congrArg Subtype.val e)
    rfl
  · rintro ⟨_|⟨a,w⟩,h⟩
    · change 0 = k at h
      omega
    · exact ⟨⟨a,⟨w,h⟩⟩,rfl⟩

lemma tailEq (k : ℕ) (a : A) : tails d k a =
    if d a ≤ k then jamesCellsOfDim d (k - d a) else ∅ := by
  ext w
  split <;> simp [tails,jamesCellsOfDim] <;> omega
end

lemma part5 : (∀ (Cells : Type) [Fintype Cells] (dim : Cells → ℕ),
      (∀ c : Cells, 1 ≤ dim c) →
      ∃ count : ℕ → ℕ,
        (∀ k : ℕ, Nonempty ((jamesCellsOfDim dim k) ≃ Fin (count k))) ∧
        count 0 = 1 ∧
        (∀ k : ℕ, 1 ≤ k →
          count k = ∑ c : Cells, if dim c ≤ k then count (k - dim c) else 0)) := by
  intro A _ d hd
  have z : jamesCellsOfDim d 0 = {[]} := by
    ext w
    cases w with
    | nil => simp [jamesCellsOfDim,wordDim]
    | cons a w =>
      have := hd a
      simp [jamesCellsOfDim,wordDim, show d a ≠ 0 by omega]
  have fin (k : ℕ) : Finite ↥(jamesCellsOfDim d k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k = 0
      · rw [hk,z]; infer_instance
      have ft (a : A) : Finite ↥(tails d k a) := by
        rw [tailEq]
        split
        · have := hd a
          exact ih _ (by omega)
        · infer_instance
      exact Finite.of_surjective _ (splitWord d k (by omega)).surjective
  refine ⟨fun k => Nat.card ↥(jamesCellsOfDim d k), fun k => ⟨Finite.equivFin _⟩,?_,?_⟩
  · simp [z]
  intro k hk
  have ft (a : A) : Finite ↥(tails d k a) := by
    rw [tailEq]; split <;> infer_instance
  dsimp only
  rw [← Nat.card_congr (splitWord d k hk), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [tailEq]
  split <;> simp

lemma part6 : (∀ r : ℕ, 1 ≤ r →
      ∀ k : ℕ, Nonempty ((jamesCellsOfDim (fun _ : Unit => r) k) ≃ Fin (if r ∣ k then 1 else 0))) := by
  intro r hr
  obtain ⟨c,e,z,h⟩ := part5 Unit (fun _ => r) (fun _ => hr)
  intro k
  suffices c k = if r ∣ k then 1 else 0 by rw [← this]; exact e k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · simp [hk,z]
    rw [h k (by omega)]
    simp only [Fintype.sum_unique]
    by_cases le : r ≤ k
    · rw [if_pos le, ih _ (by omega)]
      have eq : r ∣ k - r ↔ r ∣ k := by
        rw [Nat.dvd_add_iff_left (dvd_refl r), Nat.sub_add_cancel le]
      simp [eq]
    · simp [le, show ¬ r ∣ k from fun h => le (Nat.le_of_dvd (by omega) h)]

lemma se {A B : SimpSet} {f g : SimpHom A B}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f; cases g
  congr
  exact funext fun n => funext (h n)

def sc {A K L : SimpSet} (f : SimpHom (simpProd A K) L) : SimpHom A (simpMap K L) where
  app n a :=
    { app := fun m p => f.app m (A.map p.1 a,p.2)
      natural := by
        intro i j g p
        change f.app i (A.map (p.1.comp g) a,K.map g p.2) = _
        erw [A.map_comp]
        exact f.natural g (A.map p.1 a,p.2) }
  natural := by
    intro m n g a
    apply se
    intro i p
    exact congrArg (fun x => f.app i (x,p.2)) (A.map_comp g p.1 a).symm

def su {A K L : SimpSet} (f : SimpHom A (simpMap K L)) : SimpHom (simpProd A K) L where
  app n p := simpMapEval (f.app n p.1) n OrderHom.id p.2
  natural := by
    intro m n g p
    change simpMapEval (f.app m (A.map g p.1)) m OrderHom.id (K.map g p.2) = _
    rw [f.natural]
    exact (f.app n p.1).natural g (OrderHom.id,p.2)

lemma part8 : (∀ (A K L : SimpSet),
      Nonempty (SimpHom (simpProd A K) L ≃ SimpHom A (simpMap K L))) := by
  intro A K L
  refine ⟨⟨sc,su,?_,?_⟩⟩
  · intro f
    apply se
    intro n p
    exact congrArg (fun x => f.app n (x,p.2)) (A.map_id p.1)
  · intro f
    apply se
    intro n a
    apply se
    intro m p
    exact congrArg (fun z => simpMapEval (K := K) (L := L) (k := m) z m OrderHom.id p.2)
      (f.natural p.1 a)

lemma part9 : (∀ (K L : SimpSet),
      Nonempty ((simpMap K L).obj 0 ≃ SimpHom K L) ∧
      ∀ (h : (simpMap K L).obj 1),
        (∀ n (x : K.obj n), simpMapEval h n (faceOne.comp (OrderHom.const _ 0)) x =
          simpMapEval ((simpMap K L).map faceOne h) n (OrderHom.const _ 0) x) ∧
        (∀ n (x : K.obj n), simpMapEval h n (faceZero.comp (OrderHom.const _ 0)) x =
          simpMapEval ((simpMap K L).map faceZero h) n (OrderHom.const _ 0) x)) := by
  intro K L
  refine ⟨⟨⟨fun f => ⟨fun n x => f.app n (OrderHom.const _ 0,x),?_⟩,
    fun g => ⟨fun n p => g.app n p.2,?_⟩,?_,?_⟩⟩, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · intro m n g x
    exact f.natural g (OrderHom.const _ 0,x)
  · intro m n h x
    exact g.natural h x.2
  · intro f
    apply se
    intro n p
    have e : (OrderHom.const (Fin (n+1)) (0 : Fin 1)) = p.1 := by
      apply OrderHom.ext
      funext i
      exact Subsingleton.elim _ _
    exact congrArg (fun a => f.app n (a,p.2)) e
  · intro g; rfl

variable {Z : PointedSpace}

lemma me {a b : MooreLoop Z} (h : a.len = b.len) (g : ∀ t, a.path t = b.path t) :
    a = b := by
  have e := ContinuousMap.ext g
  cases a; cases b
  congr

lemma cl : Continuous (fun a : MooreLoop Z => a.len) :=
  continuous_fst.comp (continuous_induced_dom (f := mooreToPair))

lemma cpM : Continuous (fun a : MooreLoop Z => a.path) :=
  continuous_snd.comp (continuous_induced_dom (f := mooreToPair))

lemma cm {T : Type} [TopologicalSpace T] {f : T → MooreLoop Z}
    (l : Continuous fun t => (f t).len)
    (p : Continuous fun t : T × ℝ≥0 => (f t.1).path t.2) : Continuous f :=
  continuous_induced_rng.mpr (l.prodMk (continuous_of_continuous_uncurry _ p))

lemma mult : Continuous (fun p : MooreLoop Z × MooreLoop Z => mooreMul p.1 p.2) := by
  apply cm
  · exact (cl.comp continuous_fst).add (cl.comp continuous_snd)
  · let T := (MooreLoop Z × MooreLoop Z) × ℝ≥0
    have la : Continuous (fun p : T => p.1.1.len) := cl.comp continuous_fst.fst
    have pa : Continuous (fun p : T => p.1.1.path) := cpM.comp continuous_fst.fst
    have pb : Continuous (fun p : T => p.1.2.path) := cpM.comp continuous_fst.snd
    refine Continuous.if_le (pa.eval continuous_snd) (pb.eval (continuous_snd.sub la))
      continuous_snd la ?_
    intro p h
    change p.2 = p.1.1.len at h
    rw [h, tsub_self, p.1.2.source, p.1.1.stop _ le_rfl]

def u (t : I) : ℝ≥0 := ⟨t.val,t.property.1⟩
lemma cu : Continuous u := continuous_subtype_val.subtype_mk _

noncomputable def normLoop (Z : PointedSpace) : C(MooreLoop Z,Path Z.pt Z.pt) where
  toFun m :=
    { toFun := fun t => m.path (u t * max 1 m.len)
      continuous_toFun := m.path.continuous.comp (cu.mul continuous_const)
      source' := by change m.path (0 * _) = _; rw [zero_mul,m.source]
      target' := by change m.path (1 * _) = _; rw [one_mul]; exact m.stop _ (le_max_right _ _) }
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    exact (cpM.comp continuous_fst).eval
      ((cu.comp continuous_snd).mul (continuous_const.max (cl.comp continuous_fst)))

noncomputable def inc (Z : PointedSpace) : C(Path Z.pt Z.pt,MooreLoop Z) where
  toFun p :=
    { len := 1
      path := ⟨fun t => p.extend t.val,p.extend.continuous.comp NNReal.continuous_coe⟩
      source := p.extend_zero
      stop := fun _ h => p.extend_of_one_le h }
  continuous_toFun := by
    apply cm
    · exact continuous_const
    exact Continuous.pathExtend (γ := fun p : Path Z.pt Z.pt × ℝ≥0 => p.1)
      (by fun_prop) (NNReal.continuous_coe.comp continuous_snd)

noncomputable def speed (p : I × MooreLoop Z) : ℝ≥0 := max 1 ((1 - u p.1) * p.2.len)

lemma sp (p : I × MooreLoop Z) : 0 < speed p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

noncomputable def deform (Z : PointedSpace) : C(I × MooreLoop Z,MooreLoop Z) where
  toFun p :=
    { len := max (1 - u p.1) (p.2.len / speed p)
      path := ⟨fun t => p.2.path (t * speed p),p.2.path.continuous.comp
        (continuous_id.mul continuous_const)⟩
      source := by change p.2.path (0 * _) = _; rw [zero_mul,p.2.source]
      stop := fun t h => p.2.stop _ ((div_le_iff₀ (sp p)).mp ((le_max_right _ _).trans h)) }
  continuous_toFun := by
    have cs : Continuous (speed (Z := Z)) :=
      continuous_const.max ((continuous_const.sub (cu.comp continuous_fst)).mul
        (cl.comp continuous_snd))
    apply cm
    · exact (continuous_const.sub (cu.comp continuous_fst)).max
        ((cl.comp continuous_snd).div cs (fun p => (sp p).ne'))
    · exact (cpM.comp continuous_fst.snd).eval (continuous_snd.mul (cs.comp continuous_fst))

lemma dl (m : MooreLoop Z) : deform Z (0,m) = inc Z (normLoop Z m) := by
  have e : speed (0,m) = max 1 m.len := by
    change max 1 ((1 - (0 : ℝ≥0)) * m.len) = _
    simp
  apply me
  · change max (1 - (0 : ℝ≥0)) (m.len / speed (0,m)) = 1
    rw [tsub_zero,max_eq_left]
    exact (div_le_iff₀ (sp _)).mpr (by rw [one_mul,e]; exact le_max_right _ _)
  intro t
  change m.path (t * speed (0,m)) = (normLoop Z m).extend t.val
  by_cases ht : t ≤ 1
  · rw [Path.extend_apply _ (show t.val ∈ I from ⟨t.property,ht⟩),e]
    rfl
  · rw [Path.extend_of_one_le _ (show 1 ≤ t.val from (le_of_not_ge ht : 1 ≤ t)),e]
    exact m.stop _ ((le_max_right _ _).trans (le_mul_of_one_le_left zero_le (le_of_not_ge ht)))

lemma dr (m : MooreLoop Z) : deform Z (1,m) = m := by
  have e : speed (1,m) = 1 := by
    change max 1 ((1 - (1 : ℝ≥0)) * m.len) = _
    simp
  apply me
  · change max (1 - (1 : ℝ≥0)) (m.len / speed (1,m)) = _
    simp [e]
  intro t
  change m.path (t * speed (1,m)) = _
  rw [e,mul_one]

lemma ri (Z : PointedSpace) : (normLoop Z).comp (inc Z) = .id _ := by
  apply ContinuousMap.ext
  intro p
  apply Path.ext
  funext t
  change p.extend (↑(u t * max 1 1) : ℝ) = p t
  rw [max_self,mul_one]
  exact p.extend_extends' t

lemma part7 : (∀ Z : PointedSpace,
      (∀ a b c : MooreLoop Z, mooreMul (mooreMul a b) c = mooreMul a (mooreMul b c)) ∧
      (∀ a : MooreLoop Z, mooreMul (mooreOne Z) a = a) ∧
      (∀ a : MooreLoop Z, mooreMul a (mooreOne Z) = a) ∧
      Continuous (fun p : MooreLoop Z × MooreLoop Z => mooreMul p.1 p.2) ∧
      Nonempty (S_mo_484045.HomotopyEquiv (MooreLoop Z) (Path Z.pt Z.pt))) := by
  intro Z
  refine ⟨?_,?_,?_,mult,⟨⟨normLoop Z,inc Z,⟨⟨deform Z,dl,dr⟩⟩,?_⟩⟩⟩
  · intro a b c
    apply me (add_assoc _ _ _)
    intro t
    simp only [mooreMul, ContinuousMap.coe_mk]
    by_cases h : t ≤ a.len
    · erw [if_pos (show t ≤ a.len + b.len from h.trans le_self_add), if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, tsub_tsub]
      have eq : t - a.len ≤ b.len ↔ t ≤ a.len + b.len := by
        rw [tsub_le_iff_right, add_comm]
      by_cases g : t ≤ a.len + b.len
      · erw [if_pos g, if_pos (eq.mpr g)]
      · erw [if_neg g, if_neg (mt eq.mp g)]
  · intro a
    apply me (zero_add _)
    intro t
    simp only [mooreMul, mooreOne, ContinuousMap.coe_mk, const_apply, tsub_zero]
    split
    · next h => rw [le_antisymm h zero_le,a.source]
    · rfl
  · intro a
    apply me (add_zero _)
    intro t
    simp only [mooreMul, mooreOne, ContinuousMap.coe_mk, const_apply]
    split
    · rfl
    · next h => exact (a.stop _ (le_of_not_ge h)).symm
  · rw [ri]

end OMA.Aux_mo_484045

open OMA.Aux_mo_484045

theorem OMA.solution : type_of% @OMA.S_mo_484045.main := by
  exact ⟨part0, part1, part2, part3, part4, part5, part6, part7, part8, part9⟩
