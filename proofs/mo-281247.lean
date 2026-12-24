import OMAStatements.S_mo_281247

/-!
# Local retractions characterize Hurewicz fibrations over manifolds
Source: https://mathoverflow.net/questions/281247/what-is-the-local-structure-of-a-fibration
Credit: @Cameron-Lyons

A product retract over U is a family of idempotents. In one direction,
include the graph of p in the product and use the retraction in model.
Conversely, given maps i into U × A and j back, over U with j i = id,
take T(e,b) = j(b,pr₂(i(e))). All homeomorphisms over U are allowed.
Such objects restrict along open embeddings. This class is strictly
smaller than all Hurewicz fibrations, as witnessed by the circle cover.

Choose endpoints of local paths at a time tending to zero as the
endpoints coalesce. Evaluating a lift then gives T even if the original
lifting operation need not respect constant paths.

For the converse we construct a lift, without assuming the local-to-
global theorem for fibrations. Choose countably many pairs V ⊂ U with
closure(V) ⊆ U. At a given path and time, half the distance in path
space times the interval to the complement of evaluation-in-V gives
a continuous safe step size. Visit every chart infinitely often. The
subdivision reaches its target in locally finitely many steps. At the
supremum of the times some chart has positive step size, so at a late
visit the unclipped step goes strictly past that supremum. The lift
therefore stabilizes locally. It is stationary on constant paths.
-/

namespace OMA.S_mo_281247

open Function Filter Set Metric Topology
open scoped Classical unitInterval

noncomputable section

/-! ## A fibration outside the class of global models -/

lemma cover_lifts : hurewicz Circle.exp := by
  intro X _ H g hg
  let K : C(I × X, Circle) :=
    ⟨fun q => H q.2 q.1, (H.continuous.comp continuous_snd).eval continuous_fst⟩
  have h : ∀ x, K (0,x) = Circle.exp (g x) := fun x => (hg x).symm
  let cov := Circle.isCoveringMap_exp
  let L := cov.liftHomotopy K g h
  refine ⟨⟨fun q => L q.swap, L.continuous.comp continuous_swap⟩,
    cov.liftHomotopy_zero K g h, ?_⟩
  exact fun x t => congrFun (cov.liftHomotopy_lifts K g h) (t,x)

lemma cover_not_model : ¬ model Circle.exp univ := by
  rintro ⟨T, hc, he, hi⟩
  have ct : Continuous T := by simpa using hc
  let f := fun r : ℝ => T (0, Circle.exp r)
  have cf : Continuous f := ct.comp (continuous_const.prodMk Circle.exp.continuous)
  have e : Circle.exp ∘ f = Circle.exp ∘ id :=
    funext fun _ => he _ _ (mem_univ _) (mem_univ _)
  have eq := Circle.isCoveringMap_exp.eq_of_comp_eq cf continuous_id e 0 (hi 0 (mem_univ _))
  have hs : f (2 * Real.pi) = f 0 := by simp only [f, Circle.exp_two_pi, Circle.exp_zero]
  rw [eq] at hs
  exact (mul_pos zero_lt_two Real.pi_pos).ne' hs

/-! ## Reparametrization near the diagonal -/

lemma constant_slice {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (c : C(A × I, B)) (r : A × I → I) {z : A × I}
    (h : ∀ u : I, c (z.1,u) = c (z.1, r z)) :
    ContinuousAt (fun q => c (q.1,r q)) z := by
  apply continuousAt_def.mpr
  intro W hw
  obtain ⟨O, ho, oo, hm⟩ := mem_nhds_iff.mp hw
  have sub : {z.1} ×ˢ (univ : Set I) ⊆ c ⁻¹' O := by
    rintro ⟨x,y⟩ ⟨hx, _⟩
    change x = z.1 at hx
    change c (x,y) ∈ O
    rwa [hx, h]
  obtain ⟨U,V,ou,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (oo.preimage c.continuous) sub
  apply mem_of_superset ((ou.preimage continuous_fst).mem_nhds
    (show z.1 ∈ U from hu (mem_singleton _)))
  exact fun q hq => ho (hs (show (q.1, r q) ∈ U ×ˢ V from ⟨hq,hv (mem_univ _)⟩))

def deadline {A : Type*} [MetricSpace A] (u : A × A) : I :=
  projIcc 0 1 zero_le_one (dist u.1 u.2)

lemma deadline_cont {A : Type*} [MetricSpace A] : Continuous (@deadline A _) :=
  continuous_projIcc.comp (continuous_fst.dist continuous_snd)

lemma deadline_zero {A : Type*} [MetricSpace A] (x y : A) :
    deadline (x,y) = 0 ↔ x = y := by simp [deadline]

def speedup {A : Type*} [MetricSpace A] (q : (A × A) × I) : I :=
  projIcc 0 1 zero_le_one ((q.2 : ℝ) / (deadline q.1 : ℝ))

lemma compressed {A B : Type*} [MetricSpace A] [TopologicalSpace B]
    (c : C((A × A) × I, B)) (h : ∀ x t, c ((x,x),t) = c ((x,x),0)) :
    Continuous (fun q : (A × A) × I => c (q.1, speedup q)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨⟨x,y⟩,t⟩
  by_cases e : x = y
  · subst y
    exact constant_slice c speedup (fun u => (h x u).trans (h x _).symm)
  · have hd : (deadline (x,y) : ℝ) ≠ 0 :=
      fun he => e ((deadline_zero x y).mp (Subtype.ext he))
    have d : ContinuousAt (@speedup A _) ((x,y),t) :=
      continuous_projIcc.continuousAt.comp
        ((continuous_subtype_val.comp continuous_snd).continuousAt.div
          (continuous_subtype_val.comp (deadline_cont.comp continuous_fst)).continuousAt hd)
    exact c.continuous.continuousAt.comp (continuous_fst.continuousAt.prodMk_nhds d)

/-! ## A lifting property produces the local retractions -/

section

universe v

variable {B E : Type v} [MetricSpace B] [TopologicalSpace E] {p : E → B}

lemma compressed_paths {U : Set B} (c : C((U × U) × I, B))
    (he : ∀ x y : U, c ((x,y),0) = x.val ∧ c ((x,y),1) = y.val)
    (h : ∀ (x : U) (t : I), c ((x,x),t) = x.val) :
    ∃ K : C(U × U,C(I,B)), ∀ x y : U,
      K (x,y) 0 = x.val ∧ K (x,y) (deadline (x,y)) = y.val := by
  let k : C((U × U) × I, B) := ⟨_, compressed c
    (fun x t => (h x t).trans (h x 0).symm)⟩
  refine ⟨k.curry, fun x y => ?_⟩
  change c ((x,y), speedup ((x,y), 0)) = x.val ∧
    c ((x,y), speedup ((x,y), deadline (x,y))) = y.val
  have h0 : speedup ((x,y), 0) = 0 := by simp [speedup]
  rw [h0]
  refine ⟨(he x y).1, ?_⟩
  by_cases hxy : x = y
  · subst y
    exact h _ _
  have hd : (deadline (x,y) : ℝ) ≠ 0 :=
    fun hz => hxy ((deadline_zero x y).mp (Subtype.ext hz))
  have h1 : speedup ((x,y), deadline (x,y)) = 1 := by
    apply projIcc_eq_one.mpr
    exact le_of_eq (div_self hd).symm
  rw [h1]
  exact (he x y).2

lemma necessary (hp : Continuous p) (hb : localPaths B) (hl : hurewicz p) :
    localModel p := by
  intro b
  obtain ⟨U,hbU,ho,c,he,h⟩ := hb b
  obtain ⟨K,hK⟩ := compressed_paths c he h
  let A : Set (E × B) := (p ⁻¹' U) ×ˢ U
  let g : C(A, E) := ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let a : C(A,U) := ⟨fun z => ⟨p (g z), z.property.1⟩,
    (hp.comp g.continuous).subtype_mk _⟩
  let d : C(A,U) := ⟨fun z => ⟨z.val.2, z.property.2⟩,
    (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  let j : C(A,U × U) := ⟨fun z => (a z,d z), a.continuous.prodMk d.continuous⟩
  obtain ⟨F,F0,Fl⟩ := hl A (K.comp j) g (fun z => (hK (a z) (d z)).1.symm)
  let r : C(A,E) := ⟨fun z => F (z,deadline (j z)),
    F.continuous.comp (continuous_id.prodMk (deadline_cont.comp j.continuous))⟩
  let T : E × B → E := fun z => if hz : z ∈ A then r ⟨z,hz⟩ else z.1
  have tr (z : A) : T z.val = r z := dif_pos z.property
  refine ⟨U, hbU, ho, T, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_, ?_⟩
  · exact r.continuous.congr (fun z => (tr z).symm)
  · intro e y he hy
    let z : A := ⟨(e,y),he,hy⟩
    rw [show T (e,y) = r z from tr z]
    exact (Fl z (deadline (j z))).trans (hK (a z) (d z)).2
  · intro e he
    let z : A := ⟨(e,p e),he,he⟩
    have same : deadline (j z) = 0 := (deadline_zero (a z) (d z)).mpr (Subtype.ext rfl)
    rw [show T (e,p e) = F (z, deadline (j z)) from tr z, same]
    exact F0 z

end

/-! ## A countable shrinking and a safe step size in path space -/

section

universe v

variable {B E : Type v} [MetricSpace B] [TopologicalSpace E] {p : E → B}

lemma countable_charts [Nonempty B] [SecondCountableTopology B] (hl : localModel p) :
    ∃ V U : ℕ → Set B, (∀ b, ∃ n, b ∈ V n) ∧
      ∀ n, IsOpen (V n) ∧ closure (V n) ⊆ U n ∧ IsOpen (U n) ∧ model p (U n) := by
  choose U hU ho hm using hl
  have sh (b : B) : ∃ V, IsOpen V ∧ b ∈ V ∧ closure V ⊆ U b := by
    obtain ⟨V, hV, hs, hh⟩ :=
      normal_exists_closure_subset (isClosed_singleton (x := b)) (ho b) (singleton_subset_iff.mpr (hU b))
    exact ⟨V, hV, hs (mem_singleton _), hh⟩
  choose V hV hv hvu using sh
  obtain ⟨S, hs, hc⟩ := TopologicalSpace.countable_cover_nhds (fun b => (hV b).mem_nhds (hv b))
  have cover (b : B) : ∃ x ∈ S, b ∈ V x := by
    simpa only [mem_iUnion, exists_prop] using (show b ∈ ⋃ x ∈ S, V x by rw [hc]; exact mem_univ _)
  obtain ⟨x,hx,_⟩ := cover (Classical.arbitrary B)
  obtain ⟨f,hf⟩ := Set.Countable.exists_surjective ⟨x,hx⟩ hs
  refine ⟨fun n => V (f n), fun n => U (f n), ?_,
    fun n => ⟨hV _, hvu _, ho _, hm _⟩⟩
  intro b
  obtain ⟨y,hy,he⟩ := cover b
  obtain ⟨n,hn⟩ := hf ⟨y,hy⟩
  exact ⟨n, by change b ∈ V (f n); rw [hn]; exact he⟩

abbrev Track (B : Type*) [MetricSpace B] := C(I,B) × I

def located (V : Set B) : Set (Track B) := {q | q.1 q.2 ∈ V}

lemma safe_radius {V : Set B} (ho : IsOpen V) :
    ∃ d : C(Track B,ℝ), ∀ a : Track B,
      0 ≤ d a ∧ (0 < d a ↔ a.1 a.2 ∈ V) ∧
      ∀ b, dist a b < 2 * d a → b ∈ located V := by
  let W := (located V)ᶜ
  have hc : IsClosed W := (ho.preimage (continuous_fst.eval continuous_snd)).isClosed_compl
  by_cases hn : W.Nonempty
  · let d : C(Track B,ℝ) := ⟨fun a => infDist a W / 2,
      (continuous_infDist_pt W).div_const _⟩
    refine ⟨d, fun a => ⟨div_nonneg infDist_nonneg zero_le_two, ?_, ?_⟩⟩
    · change 0 < infDist a W / 2 ↔ a ∈ located V
      rw [div_pos_iff_of_pos_right zero_lt_two, ← hc.notMem_iff_infDist_pos hn]
      exact not_not
    · intro b hb
      change dist a b < 2 * (infDist a W / 2) at hb
      by_contra hn'
      have hle := infDist_le_dist_of_mem (x := a) (show b ∈ W from hn')
      linarith
  · have ha : ∀ a, a ∈ located V := fun a => by
      by_contra h
      exact hn ⟨a,h⟩
    exact ⟨ContinuousMap.const _ 1, fun a => ⟨zero_le_one, iff_of_true zero_lt_one (ha a),
      fun b _ => ha b⟩⟩

end

/-! ## Applying a local retraction without a jump -/

section

universe v

variable {B E : Type v} [MetricSpace B] [TopologicalSpace E] {p : E → B}

lemma move {U V : Set B} (hu : IsOpen U) (hv : closure V ⊆ U)
    (ht : model p U) (hp : Continuous p)
    {X : Type*} [TopologicalSpace X] (a b : C(X,B))
    (inside : ∀ x, a x ∈ V → b x ∈ U) (away : ∀ x, a x ∉ V → b x = a x)
    (g : C(X,E)) (hg : ∀ x, p (g x) = a x) :
    ∃ f : C(X,E), (∀ x, p (f x) = b x) ∧ ∀ x, b x = a x → f x = g x := by
  obtain ⟨T,tc,tp,ti⟩ := ht
  let f : X → E := fun x => if a x ∈ U then T (g x,b x) else g x
  have stay (x) (h : b x = a x) : f x = g x := by
    unfold f
    split
    · rename_i hx
      rw [h, ← hg x]
      exact ti _ ((hg x).symm ▸ hx)
    · rfl
  have jumps (x) (h : a x ∈ U) : b x ∈ U := by
    by_cases ha : a x ∈ V
    · exact inside x ha
    · rwa [away x ha]
  have fc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : a x ∈ U
    · have mt : (g x, b x) ∈ (p ⁻¹' U) ×ˢ U :=
        ⟨show p (g x) ∈ U by rwa [hg], jumps x hx⟩
      have dt : ContinuousAt T (g x,b x) :=
        tc.continuousAt (((hu.preimage hp).prod hu).mem_nhds mt)
      apply (dt.comp (f := fun z => (g z, b z)) (x := x) (g.continuous.prodMk b.continuous).continuousAt).congr
      exact (a.continuous.continuousAt.eventually_mem (hu.mem_nhds hx)).mono
        fun y hy => (if_pos hy).symm
    · have ne : a x ∈ (closure V)ᶜ := fun h => hx (hv h)
      apply g.continuous.continuousAt.congr
      exact (a.continuous.continuousAt.eventually_mem
        (isClosed_closure.isOpen_compl.mem_nhds ne)).mono
          fun y hy => (stay y (away y (fun h => hy (subset_closure h)))).symm
  refine ⟨⟨f,fc⟩, ?_, stay⟩
  intro x
  change p (f x) = b x
  by_cases hx : a x ∈ U
  · simp only [f, if_pos hx]
    exact tp _ _ (by rwa [hg]) (jumps x hx)
  · have ne : a x ∉ V := fun h => hx (hv (subset_closure h))
    exact (congrArg p (stay x (away x ne))).trans ((hg x).trans (away x ne).symm)

end

/-! ## Visiting the charts and advancing the time -/

section

universe v

variable {B X : Type v} [MetricSpace B] [TopologicalSpace X]

def visit (n : ℕ) : ℕ := (Nat.unpair n).1

lemma visit_late (k N : ℕ) : ∃ n ≥ N, visit n = k :=
  ⟨Nat.pair k N, (Nat.le_add_left _ _).trans (Nat.add_le_pair k N),
    by simp [visit]⟩

lemma make_times (H : C(X,C(I,B))) (r : C(X,I)) (d : ℕ → C(Track B,ℝ))
    (hd : ∀ k q, 0 ≤ d k q) :
    ∃ s : ℕ → C(X,I), (∀ x, s 0 x = 0) ∧
      (∀ n x, (s (n+1) x : ℝ) =
        min (r x : ℝ) ((s n x : ℝ) + d (visit n) (H x,s n x))) ∧
      (∀ n x, s n x ≤ r x) ∧ ∀ x, Monotone (fun n => s n x) := by
  let bump (n : ℕ) (a : C(X,I)) := fun x =>
    min (r x : ℝ) ((a x : ℝ) + d (visit n) (H x, a x))
  have cb (n : ℕ) (a : C(X,I)) : Continuous (bump n a) :=
    (continuous_subtype_val.comp r.continuous).min
      ((continuous_subtype_val.comp a.continuous).add
        ((d (visit n)).continuous.comp (H.continuous.prodMk a.continuous)))
  have bounds (n : ℕ) (a : C(X,I)) (x : X) : bump n a x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (r x).property.1 (add_nonneg (a x).property.1 (hd _ _)),
      (min_le_left _ _).trans (r x).property.2⟩
  let next (n : ℕ) (a : C(X,I)) : C(X,I) :=
    ⟨fun x => ⟨_, bounds n a x⟩, (cb n a).subtype_mk _⟩
  let s : ℕ → C(X,I) := Nat.rec (motive := fun _ => C(X,I)) (ContinuousMap.const _ 0) next
  have ub (n : ℕ) (x : X) : s n x ≤ r x := by
    cases n with
    | zero => exact (r x).property.1
    | succ n => exact min_le_left (r x : ℝ) ((s n x : ℝ) + d (visit n) (H x,s n x))
  refine ⟨s, fun _ => rfl, fun _ _ => rfl, ub, ?_⟩
  intro x
  apply monotone_nat_of_le_succ
  intro n
  change (s n x : ℝ) ≤ min (r x : ℝ) ((s n x : ℝ) + d (visit n) (H x,s n x))
  exact le_min (ub n x) (le_add_of_nonneg_right (hd _ _))

end

/-! ## The clipped times reach their target locally in finitely many steps -/

section

universe v

variable {B X : Type v} [MetricSpace B] [TopologicalSpace X]

lemma finite_near (H : C(X,C(I,B))) (r : C(X,I)) (d : ℕ → C(Track B,ℝ))
    (pos : ∀ q, ∃ k, 0 < d k q) (s : ℕ → C(X,I))
    (step : ∀ n x, (s (n+1) x : ℝ) = min (r x : ℝ)
      ((s n x : ℝ) + d (visit n) (H x,s n x)))
    (mono : ∀ x, Monotone (fun n => s n x)) (x : X) :
    ∃ n, ∀ᶠ y in 𝓝 x, s n y = r y := by
  let c : I := ⨆ n, s n x
  obtain ⟨k,hk⟩ := pos (H x,c)
  have t : Tendsto (fun n => s n x) atTop (𝓝 c) := tendsto_atTop_iSup (mono x)
  have u : Tendsto (fun n => (s n x : ℝ) + d k (H x, s n x)) atTop
      (𝓝 ((c : ℝ) + d k (H x,c))) :=
    (continuous_subtype_val.continuousAt.tendsto.comp t).add
      ((d k).continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds t))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (u.eventually_const_lt (lt_add_of_pos_right _ hk))
  obtain ⟨n,hn,hnk⟩ := visit_late k N
  have hs : (s (n+1) x : ℝ) ≤ c := le_iSup (fun n => s n x) (n+1)
  rw [step, hnk] at hs
  have hr : (r x : ℝ) ≤ c := (min_le_iff.mp hs).resolve_right (hN n hn).not_ge
  have hc : Continuous (fun y => (s n y : ℝ) + d k (H y, s n y)) :=
    (continuous_subtype_val.comp (s n).continuous).add
      ((d k).continuous.comp (H.continuous.prodMk (s n).continuous))
  have lt := (continuous_subtype_val.comp r.continuous).continuousAt.eventually_lt
    hc.continuousAt (hr.trans_lt (hN n hn))
  refine ⟨n+1, lt.mono ?_⟩
  intro y hy
  exact Subtype.ext (by rw [step, hnk]; exact min_eq_left hy.le)

end

/-! ## Continuous times controlled by the charts -/

section

universe v

variable {B X : Type v} [MetricSpace B] [TopologicalSpace X]

lemma subdivision (V : ℕ → Set B) (ho : ∀ k, IsOpen (V k)) (cov : ∀ b, ∃ k, b ∈ V k)
    (H : C(X,C(I,B))) (r : C(X,I)) :
    ∃ s : ℕ → C(X,I), (∀ x, s 0 x = 0) ∧ (∀ n x, s n x ≤ r x) ∧
      (∀ x, Monotone (fun n => s n x)) ∧
      (∀ x, ∃ n, ∀ᶠ y in 𝓝 x, s n y = r y) ∧
      ∀ n x, (H x (s n x) ∈ V (visit n) → H x (s (n+1) x) ∈ V (visit n)) ∧
        (H x (s n x) ∉ V (visit n) → s (n+1) x = s n x) := by
  choose d hd using fun k => safe_radius (ho k)
  have pos : ∀ q, ∃ k, 0 < d k q := by
    intro q
    obtain ⟨k,hk⟩ := cov (q.1 q.2)
    exact ⟨k, (hd k q).2.1.mpr hk⟩
  obtain ⟨s,h0,step,ub,mono⟩ := make_times H r d (fun k q => (hd k q).1)
  refine ⟨s,h0,ub,mono,finite_near H r d pos s step mono, ?_⟩
  intro n x
  let a : Track B := (H x, s n x)
  let b : Track B := (H x, s (n+1) x)
  let e := d (visit n) a
  have le : (s n x : ℝ) ≤ s (n+1) x := mono x (Nat.le_succ n)
  have eq : (s (n+1) x : ℝ) = min (r x : ℝ) ((s n x : ℝ) + e) := step n x
  have bound : (s (n+1) x : ℝ) ≤ (s n x : ℝ) + e := eq.le.trans (min_le_right _ _)
  obtain ⟨hn,hp,hs⟩ := hd (visit n) a
  constructor
  · intro hi
    have he : 0 < e := hp.mpr hi
    have hd' : dist a b < 2 * e := by
      rw [Prod.dist_eq]
      change max (dist (H x) (H x)) (dist (s n x) (s (n+1) x)) < 2 * e
      rw [dist_self, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr le)]
      exact max_lt (by linarith) (by linarith)
    exact hs b hd'
  · intro ho'
    have he : e = 0 := le_antisymm (not_lt.mp (mt hp.mp ho')) hn
    apply Subtype.ext
    rw [eq, he, add_zero]
    exact min_eq_right (ub n x)

end

/-! ## Iterating the retractions and gluing stationary values -/

section

universe v

variable {B X E : Type v} [MetricSpace B] [TopologicalSpace X] [TopologicalSpace E]
  {p : E → B}

lemma iterate_moves (a : ℕ → C(X,B)) (g : C(X,E)) (hg : ∀ x, p (g x) = a 0 x)
    (step : ∀ (n : ℕ) (f : C(X,E)), (∀ x, p (f x) = a n x) →
      ∃ j : C(X,E), (∀ x, p (j x) = a (n+1) x) ∧
        ∀ x, a (n+1) x = a n x → j x = f x) :
    ∃ f : ℕ → C(X,E), f 0 = g ∧ (∀ n x, p (f n x) = a n x) ∧
      ∀ n x, a (n+1) x = a n x → f (n+1) x = f n x := by
  let D := fun n => {i : C(X,E) // ∀ x, p (i x) = a n x}
  let h (n : ℕ) (f : D n) := step n f.val f.property
  let next (n : ℕ) (f : D n) : D (n+1) :=
    ⟨Classical.choose (h n f), (Classical.choose_spec (h n f)).1⟩
  let f : ∀ n, D n := Nat.rec (motive := D) ⟨g,hg⟩ next
  exact ⟨fun n => (f n).val, rfl, fun n => (f n).property,
    fun n => (Classical.choose_spec (h n (f n))).2⟩

lemma glue_stable (r : C(X,I)) (s : ℕ → C(X,I)) (f : ℕ → C(X,E))
    (ub : ∀ n x, s n x ≤ r x) (mono : ∀ x, Monotone (fun n => s n x))
    (done : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, s n y = r y)
    (fixed : ∀ n x, s (n+1) x = s n x → f (n+1) x = f n x) :
    ∃ F : C(X,E), ∀ n x, s n x = r x → F x = f n x := by
  have stable (x) (n m) (hn : s n x = r x) (hm : n ≤ m) : f m x = f n x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      have eq : s m x = r x := le_antisymm (ub m x) (hn ▸ mono x h)
      exact (fixed m x (le_antisymm ((ub (m+1) x).trans eq.ge)
        (mono x (Nat.le_succ m)))).trans ih
  choose k hk using done
  let F : X → E := fun x => f (k x) x
  have agrees (n x) (hn : s n x = r x) : F x = f n x := by
    have hx := (hk x).self_of_nhds
    rcases le_total n (k x) with h|h
    · exact stable x _ _ hn h
    · exact (stable x _ _ hx h).symm
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (f (k x)).continuous.continuousAt.congr
      ((hk x).mono fun y hy => (agrees _ y hy).symm)
  exact ⟨⟨F,hc⟩, agrees⟩

end

/-! ## Lifting to a variable target time -/

section

universe v

variable {B X E : Type v} [MetricSpace B] [TopologicalSpace X] [TopologicalSpace E]
  {p : E → B}

lemma lift_target [SecondCountableTopology B] (hp : Continuous p) (hl : localModel p)
    (H : C(X,C(I,B))) (g : C(X,E)) (hg : ∀ x, p (g x) = H x 0) (r : C(X,I)) :
    ∃ F : C(X,E), (∀ x, p (F x) = H x (r x)) ∧ (∀ x, r x = 0 → F x = g x) ∧
      ∀ x, (∀ t, H x t = H x 0) → F x = g x := by
  rcases isEmpty_or_nonempty B with he|he
  · exact ⟨g, fun x => isEmptyElim (p (g x)), fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨V,U,cov,hm⟩ := countable_charts hl
  obtain ⟨s,h0,ub,mono,done,jump⟩ := subdivision V (fun k => (hm k).1) cov H r
  let a (n : ℕ) : C(X,B) := ⟨fun x => H x (s n x), H.continuous.eval (s n).continuous⟩
  have init (x) : p (g x) = a 0 x := (hg x).trans (congrArg (H x) (h0 x).symm)
  have step (n : ℕ) (f : C(X,E)) (hf : ∀ x, p (f x) = a n x) :
      ∃ j : C(X,E), (∀ x, p (j x) = a (n+1) x) ∧
        ∀ x, a (n+1) x = a n x → j x = f x := by
    obtain ⟨_,hv,hu,ht⟩ := hm (visit n)
    exact move hu hv ht hp _ _
      (fun x hx => hv (subset_closure ((jump n x).1 hx)))
      (fun x hx => congrArg (H x) ((jump n x).2 hx)) f hf
  obtain ⟨f,hf0,hf,fix⟩ := iterate_moves a g init step
  obtain ⟨F,hF⟩ := glue_stable r s f ub mono done
    (fun n x hx => fix n x (congrArg (H x) hx))
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n,hn⟩ := done x
    rw [hF _ _ hn.self_of_nhds, hf]
    exact congrArg (H x) hn.self_of_nhds
  · intro x hx
    rw [hF 0 x ((h0 x).trans hx.symm), hf0]
  · intro x hx
    have eq (n : ℕ) : f n x = g x := by
      induction n with
      | zero => rw [hf0]
      | succ n ih => exact (fix n x ((hx _).trans (hx _).symm)).trans ih
    obtain ⟨n,hn⟩ := done x
    exact (hF _ _ hn.self_of_nhds).trans (eq n)

lemma sufficient [SecondCountableTopology B] (hp : Continuous p) (hl : localModel p) :
    regularLifts p := by
  intro Y _ H g hg
  let q : C(Y × I,Y) := ⟨Prod.fst,continuous_fst⟩
  let r : C(Y × I,I) := ⟨Prod.snd,continuous_snd⟩
  obtain ⟨F,hf,h0,hc⟩ := lift_target hp hl (H.comp q) (g.comp q) (fun z => hg z.1) r
  exact ⟨F, fun y => h0 (y,0) rfl, fun y t => hf (y,t),
    fun y he t => hc (y,t) he⟩

lemma ordinary (hr : regularLifts p) : hurewicz p := by
  intro Y _ H g hg
  obtain ⟨F,hg',hf,_⟩ := hr Y H g hg
  exact ⟨F,hg',hf⟩

end

end

end OMA.S_mo_281247

open OMA.S_mo_281247

theorem OMA.solution : type_of% @OMA.S_mo_281247.main := by
  refine ⟨?_, Circle.exp.continuous, cover_lifts, cover_not_model⟩
  intro B E _ _ _ p hp
  exact ⟨sufficient hp, fun hb =>
    ⟨necessary hp hb, fun h => ordinary (sufficient hp h)⟩⟩
