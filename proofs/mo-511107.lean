import OMAStatements.S_mo_511107

namespace OMA.S_mo_511107

open Set FirstOrder FirstOrder.Language

private theorem part_ext {X : Type*} {R : RelFamily X} {f g : Part R}
    (h : ∀ x y, f.graph x y ↔ g.graph x y) : f = g := by
  cases f
  cases g
  congr
  funext x y
  exact propext (h x y)

private def zeroPart {X : Type*} (R : RelFamily X) : Part R := diag R ∅

private def point {X : Type*} (R : RelFamily X) (x : X) : Part R := diag R {x}

private theorem zero_right {X : Type*} {R : RelFamily X} (f : Part R) :
    f * zeroPart R = zeroPart R := by
  apply part_ext
  intro x y
  change (∃ z, (x = z ∧ x ∈ (∅ : Set X)) ∧ f.graph z y) ↔ _
  simp [zeroPart, diag]

private theorem zero_left {X : Type*} {R : RelFamily X} (f : Part R) :
    zeroPart R * f = zeroPart R := by
  apply part_ext
  intro x y
  change (∃ z, f.graph x z ∧ (z = y ∧ z ∈ (∅ : Set X))) ↔ _
  simp [zeroPart, diag]

private theorem map_zero {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (F : Part R ≃ Part S) (h : RespectsMul F) : F (zeroPart R) = zeroPart S := by
  obtain ⟨a, ha⟩ := F.surjective (zeroPart S)
  calc
    F (zeroPart R) = F (zeroPart R * a) := by rw [zero_left]
    _ = F (zeroPart R) * F a := h _ _
    _ = zeroPart S := by rw [ha, zero_right]

private theorem diag_mul {X : Type*} {R : RelFamily X} (s t : Set X) :
    diag R s * diag R t = diag R (s ∩ t) := by
  apply part_ext
  intro x y
  change (∃ z, (x = z ∧ x ∈ t) ∧ (z = y ∧ z ∈ s)) ↔ x = y ∧ x ∈ s ∩ t
  constructor
  · rintro ⟨z, ⟨rfl, ht⟩, rfl, hs⟩
    exact ⟨rfl, hs, ht⟩
  · rintro ⟨rfl, hs, ht⟩
    exact ⟨x, ⟨rfl, ht⟩, rfl, hs⟩

private theorem idem_diag {X : Type*} {R : RelFamily X} (f : Part R) (hf : f * f = f) :
    f = diag R {x | f.graph x x} := by
  apply part_ext
  intro x y
  change f.graph x y ↔ x = y ∧ f.graph x x
  constructor
  · intro h
    have hh : (f * f).graph x y := hf.symm ▸ h
    obtain ⟨z, hxz, hzy⟩ := hh
    have hzy' : f.graph y y := f.functional hxz h ▸ hzy
    have hxy : x = y := f.injective h hzy'
    exact ⟨hxy, hxy.symm ▸ h⟩
  · rintro ⟨rfl, h⟩
    exact h

private def Atom {X : Type*} {R : RelFamily X} (f : Part R) : Prop :=
  f * f = f ∧ f ≠ zeroPart R ∧
    ∀ g, g * g = g → g * f = g → g ≠ zeroPart R → g = f

private theorem point_ne_zero {X : Type*} {R : RelFamily X} (x : X) :
    point R x ≠ zeroPart R := by
  intro h
  have he : (point R x).graph x x := ⟨rfl, rfl⟩
  rw [h] at he
  exact he.2

private theorem point_injective {X : Type*} {R : RelFamily X} :
    Function.Injective (point R) := by
  intro x y h
  have he : (point R x).graph x x := ⟨rfl, rfl⟩
  rw [h] at he
  exact he.2

private theorem atom_point {X : Type*} {R : RelFamily X} (x : X) : Atom (point R x) := by
  refine ⟨by simp [point, diag_mul], point_ne_zero x, ?_⟩
  intro g hg hgp hgz
  let s : Set X := {y | g.graph y y}
  have hs : g = diag R s := idem_diag _ hg
  have hsub : s ⊆ {x} := by
    intro y hy
    have hh : (g * point R x).graph y y := hgp.symm ▸ hy
    obtain ⟨z, hzy, _⟩ := hh
    exact hzy.2
  have hx : x ∈ s := by
    by_contra hn
    apply hgz
    have hempty : s = ∅ := by
      ext y
      exact iff_false_intro (fun hy => hn ((Set.mem_singleton_iff.mp (hsub hy)) ▸ hy))
    rw [hs, hempty, zeroPart]
  rw [hs, point, show s = {x} from Subset.antisymm hsub (by simpa using hx)]

private theorem atom_iff {X : Type*} {R : RelFamily X} (f : Part R) :
    Atom f ↔ ∃ x, point R x = f := by
  constructor
  · rintro ⟨hf, hfz, hmin⟩
    let s : Set X := {x | f.graph x x}
    have hfs : f = diag R s := idem_diag _ hf
    obtain ⟨x, hx⟩ : s.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact hfz (by rw [hfs, h, zeroPart])
    refine ⟨x, hmin _ (atom_point x).1 ?_ (point_ne_zero x)⟩
    conv_lhs => rw [hfs]
    rw [point, diag_mul, inter_eq_left.mpr (by simpa using hx)]
  · rintro ⟨x, rfl⟩
    exact atom_point x

private theorem inverse_mul {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (F : Part R ≃ Part S) (h : RespectsMul F) : RespectsMul F.symm := by
  intro a b
  apply F.injective
  simp [h _ _]

private theorem atom_map {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (F : Part R ≃ Part S) (h : RespectsMul F) {f : Part R} (hf : Atom f) : Atom (F f) := by
  have h0 := map_zero F h
  refine ⟨by rw [← h, hf.1], fun hz => hf.2.1 (F.injective (hz.trans h0.symm)), ?_⟩
  intro g hg hgf hgz
  obtain ⟨p, rfl⟩ := F.surjective g
  have hp : p * p = p := F.injective ((h _ _).trans hg)
  have hpf : p * f = p := F.injective ((h _ _).trans hgf)
  have hpz : p ≠ zeroPart R := fun e => hgz ((congrArg F e).trans h0)
  rw [hf.2.2 p hp hpf hpz]

private theorem sandwich {X : Type*} {R : RelFamily X} (f : Part R) (x y : X) :
    (point R y * f) * point R x ≠ zeroPart R ↔ f.graph x y := by
  let q := (point R y * f) * point R x
  have hq (a b : X) : q.graph a b ↔ a = x ∧ b = y ∧ f.graph x y := by
    change (∃ c, (a = c ∧ a = x) ∧ ∃ d, f.graph c d ∧ (d = b ∧ d = y)) ↔ _
    constructor
    · rintro ⟨_, ⟨rfl, rfl⟩, _, h, rfl, rfl⟩
      exact ⟨rfl, rfl, h⟩
    · rintro ⟨rfl, rfl, h⟩
      exact ⟨a, ⟨rfl, rfl⟩, b, h, rfl, rfl⟩
  change q ≠ zeroPart R ↔ _
  constructor
  · contrapose!
    intro h
    apply part_ext
    simp [hq, h, zeroPart, diag]
  · intro h he
    have hx := (hq x y).mpr ⟨rfl, rfl, h⟩
    rw [he] at hx
    exact hx.2

private theorem reconstruct {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (F : Part R ≃ Part S) (h : RespectsMul F) :
    ∃! e : X ≃ Y, ∀ f x y, (F f).graph (e x) (e y) ↔ f.graph x y := by
  classical
  have hp (x : X) : ∃ y, point S y = F (point R x) :=
    (atom_iff _).1 (atom_map F h (atom_point x))
  choose p hp using hp
  have hpi : Function.Injective p := by
    intro x y he
    apply point_injective (R := R)
    apply F.injective
    rw [← hp x, ← hp y, he]
  have hps : Function.Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := (atom_iff _).1 (atom_map F.symm (inverse_mul F h) (atom_point y))
    refine ⟨x, point_injective (R := S) ?_⟩
    rw [hp, hx, F.apply_symm_apply]
  let e := Equiv.ofBijective p ⟨hpi, hps⟩
  have he (f : Part R) (x y : X) : (F f).graph (e x) (e y) ↔ f.graph x y := by
    change (F f).graph (p x) (p y) ↔ _
    rw [← sandwich, ← sandwich, hp, hp, ← h, ← h, ← map_zero F h]
    exact F.injective.ne_iff
  refine ⟨e, he, ?_⟩
  intro e' he'
  ext x
  have hh : (F (point R x)).graph (e' x) (e' x) :=
    (he' (point R x) x x).2 ⟨rfl, rfl⟩
  rw [← hp x] at hh
  exact hh.2

private theorem qf_iff_graph {X : Type*} {R : RelFamily X} {n : ℕ} (a b : Fin n → X) :
    SameQF R a b ↔ ∃ f : Part R, ∀ i, f.graph (a i) (b i) := by
  classical
  constructor
  · rintro ⟨he, hr⟩
    refine ⟨⟨fun x y => ∃ i, a i = x ∧ b i = y, ?_, ?_, ?_⟩, fun i => ⟨i, rfl, rfl⟩⟩
    · rintro x y z ⟨i, hix, hiy⟩ ⟨j, hjx, hjz⟩
      exact hiy.symm.trans (((he i j).1 (hix.trans hjx.symm)).trans hjz)
    · rintro x y z ⟨i, hix, hiz⟩ ⟨j, hjy, hjz⟩
      exact hix.symm.trans (((he i j).2 (hiz.trans hjz.symm)).trans hjy)
    · intro k r hmem c d h
      choose s hs ht using h
      have hc : a ∘ s = c := funext hs
      have hd : b ∘ s = d := funext ht
      simpa only [hc, hd] using hr k r hmem s
  · rintro ⟨f, hf⟩
    refine ⟨fun i j => ⟨?_, ?_⟩, ?_⟩
    · intro h
      exact f.functional (h ▸ hf i) (hf j)
    · intro h
      exact f.injective (h ▸ hf i) (hf j)
    · intro k r hr s
      exact f.preserves k r hr _ _ (fun i => hf (s i))

private theorem qf_preserves {X : Type*} {R : RelFamily X} (p : X → X → Prop)
    (h : ∀ (n : ℕ) (a b : Fin n → X), (∀ i, p (a i) (b i)) → SameQF R a b) :
    Preserves R p := by
  intro n r hr a b hp
  exact (h n a b hp).2 n r hr id

private theorem qf_transport {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (e : X ≃ Y)
    (h : ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b)) :
    ∀ n (a b : Fin n → Y), SameQF S a b ↔ SameQF R (e.symm ∘ a) (e.symm ∘ b) := by
  intro n a b
  have ha : e ∘ (e.symm ∘ a) = a := funext (fun i => e.apply_symm_apply (a i))
  have hb : e ∘ (e.symm ∘ b) = b := funext (fun i => e.apply_symm_apply (b i))
  simpa only [ha, hb] using (h n (e.symm ∘ a) (e.symm ∘ b)).symm

private def relabel {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (e : X ≃ Y)
    (h : ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b))
    (f : Part R) : Part S where
  graph x y := f.graph (e.symm x) (e.symm y)
  functional h₁ h₂ := e.symm.injective (f.functional h₁ h₂)
  injective h₁ h₂ := e.symm.injective (f.injective h₁ h₂)
  preserves := by
    apply qf_preserves
    intro n a b hab
    exact (qf_transport e h n a b).2 ((qf_iff_graph _ _).2 ⟨f, hab⟩)

private def relabelEquiv {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (e : X ≃ Y)
    (h : ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b)) :
    Part R ≃ Part S where
  toFun := relabel e h
  invFun := relabel e.symm (qf_transport e h)
  left_inv f := by
    apply part_ext
    intro x y
    change f.graph (e.symm (e x)) (e.symm (e y)) ↔ _
    simp
  right_inv f := by
    apply part_ext
    intro x y
    change f.graph (e (e.symm x)) (e (e.symm y)) ↔ _
    simp

private theorem relabel_mul {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (e : X ≃ Y)
    (h : ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b)) :
    RespectsMul (relabelEquiv e h) := by
  intro f g
  apply part_ext
  intro x y
  change (∃ a, g.graph (e.symm x) a ∧ f.graph a (e.symm y)) ↔
    ∃ b, g.graph (e.symm x) (e.symm b) ∧ f.graph (e.symm b) (e.symm y)
  constructor
  · rintro ⟨a, h₁, h₂⟩
    exact ⟨e a, by simpa using h₁, by simpa using h₂⟩
  · rintro ⟨b, h₁, h₂⟩
    exact ⟨e.symm b, h₁, h₂⟩

private theorem qf_of_graph_equiv {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (F : Part R ≃ Part S) (e : X ≃ Y)
    (h : ∀ f x y, (F f).graph (e x) (e y) ↔ f.graph x y)
    (n : ℕ) (a b : Fin n → X) :
    SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b) := by
  rw [qf_iff_graph, qf_iff_graph]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨F f, fun i => (h f _ _).2 (hf i)⟩
  · rintro ⟨g, hg⟩
    obtain ⟨f, rfl⟩ := F.surjective g
    exact ⟨f, fun i => (h f _ _).1 (hg i)⟩

private theorem subbasis_preimage {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (F : Part R → Part S) (e : X ≃ Y)
    (h : ∀ f x y, (F f).graph (e x) (e y) ↔ f.graph x y)
    (t : Bool) (U : Set (Part S)) (hU : U ∈ subbasis S t) :
    F ⁻¹' U ∈ subbasis R t := by
  have hh (f : Part R) (x y : Y) :
      (F f).graph x y ↔ f.graph (e.symm x) (e.symm y) := by
    simpa only [e.apply_symm_apply] using h f (e.symm x) (e.symm y)
  have hd (f : Part R) (x : Y) :
      (∃ y, (F f).graph x y) ↔ ∃ y, f.graph (e.symm x) y := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨e.symm y, (hh _ _ _).1 hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨e y, (hh _ _ _).2 (by simpa using hy)⟩
  have hr (f : Part R) (y : Y) :
      (∃ x, (F f).graph x y) ↔ ∃ x, f.graph x (e.symm y) := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e.symm x, (hh _ _ _).1 hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨e x, (hh _ _ _).2 (by simpa using hx)⟩
  rcases hU with ⟨x, y, rfl⟩ | hn
  · apply Or.inl
    exact ⟨e.symm x, e.symm y, Set.ext (fun f => hh f x y)⟩
  · apply Or.inr
    cases t
    · obtain ⟨x, y, rfl⟩ := hn
      exact ⟨e.symm x, e.symm y, Set.ext (fun f => not_congr (hh f x y))⟩
    · rcases hn with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨e.symm x, Set.ext (fun f => not_congr (hd f x))⟩
      · exact Or.inr ⟨e.symm y, Set.ext (fun f => not_congr (hr f y))⟩

private theorem graph_continuous {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (F : Part R → Part S) (e : X ≃ Y)
    (h : ∀ f x y, (F f).graph (e x) (e y) ↔ f.graph x y) (t : Bool) :
    @Continuous _ _ (partTopology R t) (partTopology S t) F := by
  change @Continuous _ _ (TopologicalSpace.generateFrom (subbasis R t))
    (TopologicalSpace.generateFrom (subbasis S t)) F
  rw [continuous_generateFrom_iff]
  intro U hU
  exact TopologicalSpace.GenerateOpen.basic _ (subbasis_preimage F e h t U hU)

private theorem aut_qf {X : Type*} {R : RelFamily X} (g : X ≃ X) :
    IsAut R g ↔ ∀ (n : ℕ) (a : Fin n → X), SameQF R a (g ∘ a) := by
  constructor
  · intro hg n a
    exact ⟨fun i j => g.injective.eq_iff.symm, fun k r hr s =>
      hg k r hr (a ∘ s) (g ∘ a ∘ s) (fun _ => rfl)⟩
  · intro h n r hr a b hab
    have hb : g ∘ a = b := funext hab
    exact hb ▸ (h n a).2 n r hr id

private theorem aut_conjugate {X Y : Type*} {R : RelFamily X} {S : RelFamily Y}
    (e : X ≃ Y)
    (h : ∀ (n : ℕ) (a b : Fin n → X), SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b))
    (g : X ≃ X) : IsAut R g ↔ IsAut S ((e.symm.trans g).trans e) := by
  rw [aut_qf, aut_qf]
  constructor
  · intro hg n a
    have ha : e ∘ e.symm ∘ a = a := funext (fun i => e.apply_symm_apply (a i))
    change SameQF S a (e ∘ g ∘ e.symm ∘ a)
    simpa only [ha] using (h n (e.symm ∘ a) (g ∘ e.symm ∘ a)).1 (hg n (e.symm ∘ a))
  · intro hg n a
    apply (h n a (g ∘ a)).2
    have hb : ((e.symm.trans g).trans e) ∘ e ∘ a = e ∘ g ∘ a :=
      funext (fun i => by simp)
    simpa only [hb] using hg n (e ∘ a)

private theorem reconstruction {X Y : Type*} (R : RelFamily X) (S : RelFamily Y) :
    ((∃ F : Part R ≃ Part S, RespectsMul F) ↔
      (∃ e : X ≃ Y, ∀ (n : ℕ) (a b : Fin n → X),
        SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b))) ∧
    (∀ F : Part R ≃ Part S, RespectsMul F →
      (∃! e : X ≃ Y, ∀ f x y, (F f).graph (e x) (e y) ↔ f.graph x y) ∧
      ∀ t : Bool,
        @Continuous _ _ (partTopology R t) (partTopology S t) F ∧
        @Continuous _ _ (partTopology S t) (partTopology R t) F.symm) ∧
    (∀ e : X ≃ Y, (∀ (n : ℕ) (a b : Fin n → X),
        SameQF R a b ↔ SameQF S (e ∘ a) (e ∘ b)) →
      ∀ g : X ≃ X, IsAut R g ↔ IsAut S ((e.symm.trans g).trans e)) := by
  refine ⟨⟨?_, ?_⟩, ?_, aut_conjugate⟩
  · rintro ⟨F, hF⟩
    obtain ⟨e, he, _⟩ := reconstruct F hF
    exact ⟨e, qf_of_graph_equiv F e he⟩
  · rintro ⟨e, he⟩
    exact ⟨relabelEquiv e he, relabel_mul e he⟩
  · intro F hF
    have h := reconstruct F hF
    obtain ⟨e, he, _⟩ := reconstruct F hF
    refine ⟨h, fun t => ⟨graph_continuous F e he t, graph_continuous F.symm e.symm ?_ t⟩⟩
    intro f x y
    simpa only [e.apply_symm_apply, F.apply_symm_apply] using
      (he (F.symm f) (e.symm x) (e.symm y)).symm

private theorem interpreted_symbol {X : Type*} {n : ℕ} (r : (Fin n → X) → Prop)
    (a : Fin n → X) :
    @Structure.RelMap (oneRel n) X (oneRelStructure r) n (relation n) a = r a := rfl

private theorem marker_family : marker ∈ unaryFamily 1 :=
  ⟨relation 1, funext (interpreted_symbol marker)⟩

private theorem arrows_family_elim {n : ℕ} {r : (Fin n → ℕ) → Prop}
    (h : r ∈ binaryFamily n) : ∃ e : n = 2, ∀ a, r a ↔ arrows (fun i => a (Fin.cast e.symm i)) := by
  obtain ⟨⟨e⟩, rfl⟩ := h
  exact ⟨e, fun _ => Iff.rfl⟩

private theorem unary_no_edge (f : Part unaryFamily) : ¬ f.graph 0 1 := by
  intro hf
  have h := f.preserves 1 marker marker_family (fun _ => 0) (fun _ => 1) (fun _ => hf)
  exact Nat.one_ne_zero (h.1 rfl)

private def binarySingleton (x y : ℕ) : Part binaryFamily where
  graph a b := a = x ∧ b = y
  functional h k := h.2.trans k.2.symm
  injective h k := h.1.trans k.1.symm
  preserves := by
    intro n r hr a b h
    obtain ⟨e, he⟩ := arrows_family_elim hr
    rw [he a, he b]
    have ha (i : Fin n) : a i = x := (h i).1
    have hb (i : Fin n) : b i = y := (h i).2
    simp [arrows, ha, hb]

private theorem monoids_differ :
    ¬ ∃ F : Part binaryFamily ≃ Part unaryFamily, RespectsMul F := by
  rintro ⟨F, hF⟩
  obtain ⟨e, he, _⟩ := reconstruct F hF
  let f := binarySingleton (e.symm 0) (e.symm 1)
  apply unary_no_edge (F f)
  simpa only [e.apply_symm_apply] using (he f (e.symm 0) (e.symm 1)).2 ⟨rfl, rfl⟩

private theorem unary_realize_iff (X : Type*) [(oneRel 1).Structure X] :
    X ⊨ unarySentence ↔ ∃ z : X, ∀ x : X, Structure.RelMap (relation 1) ![x] ↔ x = z := by
  simp only [Sentence.Realize, Formula.Realize, unarySentence, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_rel₁,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  rfl

private theorem binary_realize_iff (X : Type*) [(oneRel 2).Structure X] :
    X ⊨ binarySentence ↔
      ∃ z : X, ∀ x y : X, Structure.RelMap (relation 2) ![x, y] ↔ x = z ∧ x ≠ y := by
  simp only [Sentence.Realize, Formula.Realize, binarySentence, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_rel₂,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.realize_var, Sum.elim_inr]
  rfl

private theorem unary_model : @Sentence.Realize _ ℕ (oneRelStructure marker) unarySentence := by
  letI := oneRelStructure marker
  exact (unary_realize_iff ℕ).2 ⟨0, fun _ => Iff.rfl⟩

private theorem binary_model : @Sentence.Realize _ ℕ (oneRelStructure arrows) binarySentence := by
  letI := oneRelStructure arrows
  exact (binary_realize_iff ℕ).2 ⟨0, fun _ _ => Iff.rfl⟩

private theorem pointed_equiv (X : Type) [Countable X] [Infinite X] (z : X) :
    ∃ e : ℕ ≃ X, e 0 = z := by
  classical
  have h : Cardinal.mk ℕ = Cardinal.mk X :=
    (Cardinal.mk_eq_aleph0 ℕ).trans (Cardinal.mk_eq_aleph0 X).symm
  obtain ⟨e⟩ := Cardinal.eq.1 h
  exact ⟨e.trans (_root_.Equiv.swap (e 0) z), by simp⟩

private theorem unary_categorical (X : Type) [Countable X] [Infinite X]
    [s : (oneRel 1).Structure X] :
    X ⊨ unarySentence → Nonempty (@Language.Equiv _ ℕ X (oneRelStructure marker) s) := by
  intro h
  obtain ⟨z, hz⟩ := (unary_realize_iff X).1 h
  letI : (oneRel 1).Structure ℕ := oneRelStructure marker
  obtain ⟨e, he⟩ := pointed_equiv X z
  refine ⟨{ toEquiv := e, map_fun' := fun f => Empty.elim f, map_rel' := ?_ }⟩
  rintro n ⟨rfl⟩ a
  have hvec : (e ∘ a) = ![e (a 0)] := funext fun i => by fin_cases i; rfl
  change Structure.RelMap (relation 1) (e ∘ a) ↔ marker a
  rw [hvec, hz, ← he]
  exact e.injective.eq_iff

private theorem binary_categorical (X : Type) [Countable X] [Infinite X]
    [s : (oneRel 2).Structure X] :
    X ⊨ binarySentence → Nonempty (@Language.Equiv _ ℕ X (oneRelStructure arrows) s) := by
  intro h
  obtain ⟨z, hz⟩ := (binary_realize_iff X).1 h
  letI : (oneRel 2).Structure ℕ := oneRelStructure arrows
  obtain ⟨e, he⟩ := pointed_equiv X z
  refine ⟨{ toEquiv := e, map_fun' := fun f => Empty.elim f, map_rel' := ?_ }⟩
  rintro n ⟨rfl⟩ a
  have hvec : (e ∘ a) = ![e (a 0), e (a 1)] := funext fun i => by fin_cases i <;> rfl
  change Structure.RelMap (relation 2) (e ∘ a) ↔ arrows a
  rw [hvec, hz, ← he]
  exact and_congr e.injective.eq_iff (not_congr e.injective.eq_iff)

private theorem define_arrows (a : Fin 2 → ℕ) :
    @Formula.Realize _ ℕ (oneRelStructure marker) _ fromUnary a ↔ arrows a := by
  letI := oneRelStructure marker
  simp [fromUnary, interpreted_symbol, marker, arrows]

private theorem define_marker (a : Fin 1 → ℕ) :
    @Formula.Realize _ ℕ (oneRelStructure arrows) _ fromBinary a ↔ marker a := by
  letI := oneRelStructure arrows
  simp only [fromBinary, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    interpreted_symbol, arrows, marker, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∃ y : ℕ, a 0 = 0 ∧ a 0 ≠ y) ↔ a 0 = 0
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨1, h, by omega⟩⟩

end OMA.S_mo_511107

open OMA.S_mo_511107 in
theorem OMA.solution : type_of% @OMA.S_mo_511107.main := by
  exact ⟨fun _ _ R S => reconstruction R S, unary_model, binary_model,
    unary_categorical, binary_categorical, define_arrows, define_marker, monoids_differ⟩
