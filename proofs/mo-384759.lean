import OMAStatements.S_mo_384759
import Mathlib

namespace OMA_Helpers
universe u
open CategoryTheory Opposite Simplicial SimplexCategory
open OMA.S_mo_384759

/-- restriction of a simplex to an edge -/
def res (X : SSet.{u}) {m : ℕ} (s : X _⦋m⦌) (i j : Fin (m + 1)) (h : i ≤ j) : X _⦋1⦌ :=
  X.map (mkOfLe i j h).op s

/-- vertex -/
def vtx (X : SSet.{u}) {m : ℕ} (s : X _⦋m⦌) (i : Fin (m + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op s

lemma map_map (X : SSet.{u}) {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (k : ⦋a⦌ ⟶ ⦋c⦌)
    (h : f ≫ g = k) (s : X _⦋c⦌) : X.map f.op (X.map g.op s) = X.map k.op s := by
  rw [← h, op_comp, Functor.map_comp_apply]

lemma vtx_map (X : SSet.{u}) {a c : ℕ} (g : ⦋a⦌ ⟶ ⦋c⦌) (s : X _⦋c⦌) (i : Fin (a + 1)) :
    vtx X (X.map g.op s) i = vtx X s (g.toOrderHom i) :=
  map_map X _ _ _ (by ext x; rfl) s

lemma res_map (X : SSet.{u}) {a c : ℕ} (g : ⦋a⦌ ⟶ ⦋c⦌) (s : X _⦋c⦌) (i j : Fin (a + 1))
    (h : i ≤ j) :
    res X (X.map g.op s) i j h = res X s (g.toOrderHom i) (g.toOrderHom j)
      (g.toOrderHom.monotone h) :=
  map_map X _ _ _ (by ext x; fin_cases x <;> rfl) s

lemma vtx_res0 (X : SSet.{u}) {c : ℕ} (s : X _⦋c⦌) (i j : Fin (c + 1)) (h : i ≤ j) :
    vtx X (res X s i j h) 0 = vtx X s i := vtx_map X _ s 0

lemma vtx_res1 (X : SSet.{u}) {c : ℕ} (s : X _⦋c⦌) (i j : Fin (c + 1)) (h : i ≤ j) :
    vtx X (res X s i j h) 1 = vtx X s j := vtx_map X _ s 1

lemma res_self (X : SSet.{u}) (s : X _⦋1⦌) : res X s 0 1 (by simp) = s := by
  have : mkOfLe (0 : Fin 2) 1 (by simp) = 𝟙 ⦋1⦌ := by ext x; fin_cases x <;> rfl
  unfold res
  rw [this, op_id, CategoryTheory.Functor.map_id]; rfl

lemma segal_inj (X : SSet.{u}) [hX : X.IsStrictSegal] {m : ℕ} (s t : X _⦋m⦌)
    (hv : ∀ i, vtx X s i = vtx X t i)
    (h : ∀ i : Fin m, res X s i.castSucc i.succ (Fin.castSucc_le_succ i) =
      res X t i.castSucc i.succ (Fin.castSucc_le_succ i)) : s = t := by
  apply (hX.segal m).injective
  apply SSet.Path.ext
  · funext i; exact hv i
  · funext i; exact h i

lemma d1_eq (X : SSet.{u}) (e : X _⦋1⦌) : X.map (δ (1 : Fin 2)).op e = vtx X e 0 := by
  have : δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext x; fin_cases x; rfl
  rw [this]; rfl

lemma d0_eq (X : SSet.{u}) (e : X _⦋1⦌) : X.map (δ (0 : Fin 2)).op e = vtx X e 1 := by
  have : δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext x; fin_cases x; rfl
  rw [this]; rfl

lemma segal_ex (X : SSet.{u}) [hX : X.IsStrictSegal] {m : ℕ} (v : Fin (m + 1) → X _⦋0⦌)
    (a : Fin m → X _⦋1⦌) (h0 : ∀ i, vtx X (a i) 0 = v i.castSucc)
    (h1 : ∀ i, vtx X (a i) 1 = v i.succ) :
    ∃ s : X _⦋m⦌, (∀ i, vtx X s i = v i) ∧
      ∀ i : Fin m, res X s i.castSucc i.succ (Fin.castSucc_le_succ i) = a i := by
  let p : X.Path m :=
    { vertex := v, arrow := a
      arrow_src := fun i => (d1_eq X (a i)).trans (h0 i)
      arrow_tgt := fun i => (d0_eq X (a i)).trans (h1 i) }
  obtain ⟨s, hs⟩ := (hX.segal m).surjective p
  exact ⟨s, fun i => congrArg (fun q : X.Path m => q.vertex i) hs,
    fun i => congrArg (fun q : X.Path m => q.arrow i) hs⟩

lemma ex2 (X : SSet.{u}) [X.IsStrictSegal] (f g : X _⦋1⦌) (h : vtx X f 1 = vtx X g 0) :
    ∃ s : X _⦋2⦌, res X s 0 1 (by decide) = f ∧ res X s 1 2 (by decide) = g := by
  obtain ⟨s, -, hs⟩ := segal_ex X (m := 2) ![vtx X f 0, vtx X f 1, vtx X g 1] ![f, g]
    (by intro i; fin_cases i <;> simp [h]) (by intro i; fin_cases i <;> simp)
  exact ⟨s, hs 0, hs 1⟩

lemma ex3 (X : SSet.{u}) [X.IsStrictSegal] (f g k : X _⦋1⦌) (h : vtx X f 1 = vtx X g 0)
    (h' : vtx X g 1 = vtx X k 0) :
    ∃ s : X _⦋3⦌, res X s 0 1 (by decide) = f ∧ res X s 1 2 (by decide) = g ∧
      res X s 2 3 (by decide) = k := by
  obtain ⟨s, -, hs⟩ := segal_ex X (m := 3) ![vtx X f 0, vtx X f 1, vtx X g 1, vtx X k 1] ![f, g, k]
    (by intro i; fin_cases i <;> simp [h, h']) (by intro i; fin_cases i <;> simp)
  exact ⟨s, hs 0, hs 1, hs 2⟩

noncomputable def cmp (X : SSet.{u}) [X.IsStrictSegal] (f g : X _⦋1⦌)
    (h : vtx X f 1 = vtx X g 0) : X _⦋1⦌ := res X (ex2 X f g h).choose 0 2 (by decide)

lemma cmp_two (X : SSet.{u}) [X.IsStrictSegal] (s : X _⦋2⦌) (h) :
    cmp X (res X s 0 1 (by decide)) (res X s 1 2 (by decide)) h = res X s 0 2 (by decide) := by
  unfold cmp
  congr 1
  have H := (ex2 X _ _ h).choose_spec
  apply segal_inj
  · intro i
    fin_cases i
    · have := congrArg (vtx X · 0) H.1
      simp only [vtx_res0] at this
      exact this
    · have := congrArg (vtx X · 1) H.1
      simp only [vtx_res1] at this
      exact this
    · have := congrArg (vtx X · 1) H.2
      simp only [vtx_res1] at this
      exact this
  · intro i
    fin_cases i
    · exact H.1
    · exact H.2

lemma cmp_res (X : SSet.{u}) [X.IsStrictSegal] {m : ℕ} (s : X _⦋m⦌) (i j k : Fin (m + 1))
    (hij : i ≤ j) (hjk : j ≤ k) (h) :
    cmp X (res X s i j hij) (res X s j k hjk) h = res X s i k (hij.trans hjk) := by
  have e1 := res_map X (mkOfLeComp i j k hij hjk) s 0 1 (by decide)
  have e2 := res_map X (mkOfLeComp i j k hij hjk) s 1 2 (by decide)
  have e3 := res_map X (mkOfLeComp i j k hij hjk) s 0 2 (by decide)
  have := cmp_two X (X.map (mkOfLeComp i j k hij hjk).op s)
    (by rw [vtx_res0, vtx_res1])
  rw [e3] at this
  refine Eq.trans ?_ this
  congr 1
  · exact e1.symm
  · exact e2.symm

/-- the category -/
structure Ob (X : SSet.{u}) : Type u where
  v : X _⦋0⦌

structure Mor (X : SSet.{u}) (x y : Ob X) : Type u where
  e : X _⦋1⦌
  h0 : vtx X e 0 = x.v
  h1 : vtx X e 1 = y.v

lemma Mor.ext' {X : SSet.{u}} {x y : Ob X} {f g : Mor X x y} (h : f.e = g.e) : f = g := by
  cases f; cases g; cases h; rfl

lemma vtx_zero (X : SSet.{u}) (x : X _⦋0⦌) : vtx X x 0 = x := by
  unfold vtx
  rw [const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl

lemma cmp_id (X : SSet.{u}) [X.IsStrictSegal] (f : X _⦋1⦌) (h) :
    cmp X (res X f 0 0 le_rfl) f h = f := by
  have := cmp_res X f 0 0 1 le_rfl (by decide) (by rw [vtx_res0, vtx_res1])
  simpa only [res_self] using this

lemma cmp_id' (X : SSet.{u}) [X.IsStrictSegal] (f : X _⦋1⦌) (h) :
    cmp X f (res X f 1 1 le_rfl) h = f := by
  have := cmp_res X f 0 1 1 (by decide) le_rfl (by rw [vtx_res0, vtx_res1])
  simpa only [res_self] using this

lemma res_vtx (X : SSet.{u}) {m : ℕ} (s : X _⦋m⦌) (i : Fin (m + 1)) :
    res X (vtx X s i) 0 0 le_rfl = res X s i i le_rfl := res_map X _ s 0 0 le_rfl

lemma cmp_v0 (X : SSet.{u}) [X.IsStrictSegal] (f g : X _⦋1⦌) (h) :
    vtx X (cmp X f g h) 0 = vtx X f 0 := by
  obtain ⟨s, rfl, rfl⟩ := ex2 X f g h
  rw [cmp_two, vtx_res0, vtx_res0]

lemma cmp_v1 (X : SSet.{u}) [X.IsStrictSegal] (f g : X _⦋1⦌) (h) :
    vtx X (cmp X f g h) 1 = vtx X g 1 := by
  obtain ⟨s, rfl, rfl⟩ := ex2 X f g h
  rw [cmp_two, vtx_res1, vtx_res1]

noncomputable instance (X : SSet.{u}) [X.IsStrictSegal] : Category.{u} (Ob X) where
  Hom := Mor X
  id x := ⟨res X x.v 0 0 le_rfl, by rw [vtx_res0, vtx_zero], by rw [vtx_res1, vtx_zero]⟩
  comp f g := ⟨cmp X f.e g.e (f.h1.trans g.h0.symm), by rw [cmp_v0, f.h0], by rw [cmp_v1, g.h1]⟩
  id_comp := by
    rintro ⟨x⟩ ⟨y⟩ ⟨f, h0, h1⟩
    dsimp only at h0 h1
    subst h0 h1
    apply Mor.ext'
    simp only [res_vtx, cmp_id]
  comp_id := by
    rintro ⟨x⟩ ⟨y⟩ ⟨f, h0, h1⟩
    dsimp only at h0 h1
    subst h0 h1
    apply Mor.ext'
    simp only [res_vtx, cmp_id']
  assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨w⟩ ⟨f, h0, h1⟩ ⟨g, h2, h3⟩ ⟨k, h4, h5⟩
    apply Mor.ext'
    dsimp only at h0 h1 h2 h3 h4 h5 ⊢
    obtain ⟨s, rfl, rfl, rfl⟩ := ex3 X f g k (h1.trans h2.symm) (h3.trans h4.symm)
    simp only [cmp_res]

lemma eqTo_e (X : SSet.{u}) [X.IsStrictSegal] {a b c d : Ob X} (h : a = b) (h' : c = d)
    (f : b ⟶ c) : Mor.e (eqToHom h ≫ f ≫ eqToHom h') = Mor.e f := by
  subst h h'; simp

noncomputable def toFun (X : SSet.{u}) [X.IsStrictSegal] {m : ℕ} (s : X _⦋m⦌) :
    ComposableArrows (Ob X) m where
  obj i := ⟨vtx X s i⟩
  map {i j} f := ⟨res X s i j (leOfHom f), vtx_res0 .., vtx_res1 ..⟩
  map_id i := Mor.ext' (res_vtx X s i).symm
  map_comp {i j k} f g := Mor.ext' (cmp_res X s i j k (leOfHom f) (leOfHom g)
    (by rw [vtx_res0, vtx_res1])).symm

noncomputable def toNerve (X : SSet.{u}) [X.IsStrictSegal] : X ⟶ nerve (Ob X) where
  app n := TypeCat.ofHom fun s => toFun X (m := n.unop.len) s
  naturality m n f := by
    ext s
    refine CategoryTheory.Functor.ext (fun i => ?_) (fun i j g => ?_)
    · exact congrArg Ob.mk (vtx_map X (a := n.unop.len) (c := m.unop.len) f.unop s i)
    · apply Mor.ext'
      refine Eq.trans ?_ (eqTo_e X _ _ _).symm
      exact (res_map X (a := n.unop.len) (c := m.unop.len) f.unop s i j (leOfHom g))

lemma toFun_bij (X : SSet.{u}) [X.IsStrictSegal] (m : ℕ) :
    Function.Bijective (toFun X (m := m)) := by
  constructor
  · intro s t h
    have key : ∀ F G : ComposableArrows (Ob X) m, F = G →
      (∀ i, (F.obj i).v = (G.obj i).v) ∧ ∀ i j (f : i ⟶ j), Mor.e (F.map f) = Mor.e (G.map f) := by
      rintro F _ rfl; exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    have := key _ _ h
    exact segal_inj X s t this.1 fun i => this.2 _ _ (homOfLE (Fin.castSucc_le_succ i))
  · intro F
    obtain ⟨s, h1, h2⟩ := segal_ex X (m := m) (fun i => (F.obj i).v)
      (fun i => Mor.e (F.map (homOfLE (Fin.castSucc_le_succ i))))
      (fun i => Mor.h0 _) (fun i => Mor.h1 _)
    refine ⟨s, ComposableArrows.ext (fun i => ?_) fun i hi => ?_⟩
    · exact congrArg Ob.mk (h1 i)
    · apply Mor.ext'
      refine Eq.trans ?_ (eqTo_e X _ _ _).symm
      exact h2 ⟨i, hi⟩

lemma essSurj (X : SSet.{u}) (hX : X.IsStrictSegal) :
    ∃ C : Cat.{u, u}, Nonempty (nerveFunctor.obj C ≅ X) := by
  refine ⟨Cat.of (Ob X), ⟨?_⟩⟩
  have : ∀ n, IsIso ((toNerve X).app n) := fun n =>
    (isIso_iff_bijective _).2 (toFun_bij X n.unop.len)
  have : IsIso (toNerve X) := NatIso.isIso_of_isIso_app _
  exact (asIso (toNerve X)).symm

lemma part1 : Function.Bijective pathToSimplex.obj ∧ pathToSimplex.Faithful := by
  refine ⟨⟨?_, ?_⟩, ⟨?_⟩⟩
  · rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg PathCat.mk (congrArg SimplexCategory.len h)
  · intro n
    exact ⟨⟨n.len⟩, rfl⟩
  · rintro ⟨a⟩ ⟨b⟩ ⟨f, hf⟩ ⟨g, hg⟩ h
    have := congrArg (fun k : ⦋a⦌ ⟶ ⦋b⦌ => (k.toOrderHom 0).val) h
    have h2 : f = g := this
    subst h2; rfl

def p0 (G : GraphCat.{u}) (v : G.V) : GraphPath G 0 :=
  ⟨fun _ => v, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

def p1 (G : GraphCat.{u}) (e : G.E) : GraphPath G 1 :=
  ⟨![G.src e, G.tgt e], fun _ => e, fun i => by fin_cases i; rfl, fun i => by fin_cases i; rfl⟩

lemma gp_ext {G : GraphCat.{u}} {n : ℕ} {p q : GraphPath G n} (h : ∀ i, p.vertex i = q.vertex i)
    (h' : ∀ i, p.arrow i = q.arrow i) : p = q := by
  cases p; cases q
  obtain rfl := funext h
  obtain rfl := funext h'
  rfl

def hv {n : ℕ} (i : Fin (n + 1)) : (⟨0⟩ : PathCat) ⟶ ⟨n⟩ := ⟨i.val, by have := i.isLt; dsimp; omega⟩
def he {n : ℕ} (i : Fin n) : (⟨1⟩ : PathCat) ⟶ ⟨n⟩ := ⟨i.val, by have := i.isLt; dsimp; omega⟩

lemma ghom_ext {G H : GraphCat.{u}} : ∀ {f g : GraphHom G H} (_ : ∀ v, f.mapV v = g.mapV v)
    (_ : ∀ v, f.mapE v = g.mapE v), f = g := by
  rintro ⟨a, b, _, _⟩ ⟨c, d, _, _⟩ h h'
  obtain rfl : a = c := funext h
  obtain rfl : b = d := funext h'
  rfl

lemma part2a : pathNerve.{u}.Faithful := by
  refine ⟨fun {G H} f g h => ghom_ext (fun v => ?_) (fun e => ?_)⟩
  · exact congrArg (fun k : pathNerve.obj G ⟶ pathNerve.obj H =>
      GraphPath.vertex (k.app (op ⟨0⟩) (p0 G v)) 0) h
  · exact congrArg (fun k : pathNerve.obj G ⟶ pathNerve.obj H =>
      GraphPath.arrow (k.app (op ⟨1⟩) (p1 G e)) 0) h

lemma nat' {F F' : PathCatᵒᵖ ⥤ Type u} (ψ : F ⟶ F') {m n : PathCat} (f : m ⟶ n)
    (p : F.obj (op n)) : ψ.app (op m) (F.map f.op p) = F'.map f.op (ψ.app (op n) p) :=
  NatTrans.naturality_apply ψ f.op p

lemma rv {G : GraphCat.{u}} {n : ℕ} (p : GraphPath G n) (i : Fin (n + 1)) :
    graphPathMap (hv i) p = p0 G (p.vertex i) :=
  gp_ext (fun j => by fin_cases j; rfl) (fun j => j.elim0)

lemma re {G : GraphCat.{u}} {n : ℕ} (p : GraphPath G n) (i : Fin n) :
    graphPathMap (he i) p = p1 G (p.arrow i) :=
  gp_ext (fun j => by
    fin_cases j
    · exact (p.arrow_src i).symm
    · exact (p.arrow_tgt i).symm) (fun j => by fin_cases j; rfl)

lemma part2b : pathNerve.{u}.Full := by
  refine ⟨fun {G H} ψ => ?_⟩
  have kv : ∀ {n : ℕ} (p : GraphPath G n) (i : Fin (n + 1)),
      GraphPath.vertex (ψ.app (op ⟨n⟩) p) i =
        GraphPath.vertex (ψ.app (op ⟨0⟩) (p0 G (p.vertex i))) 0 := by
    intro n p i
    have h := nat' ψ (hv i) p
    have h2 := congrArg (fun q : GraphPath H 0 => q.vertex 0) h
    rw [← rv p i]
    exact h2.symm
  have ke : ∀ {n : ℕ} (p : GraphPath G n) (i : Fin n),
      GraphPath.arrow (ψ.app (op ⟨n⟩) p) i =
        GraphPath.arrow (ψ.app (op ⟨1⟩) (p1 G (p.arrow i))) 0 := by
    intro n p i
    have h := nat' ψ (he i) p
    have h2 := congrArg (fun q : GraphPath H 1 => q.arrow 0) h
    rw [← re p i]
    exact h2.symm
  refine ⟨⟨fun v => GraphPath.vertex (ψ.app (op ⟨0⟩) (p0 G v)) 0,
    fun e => GraphPath.arrow (ψ.app (op ⟨1⟩) (p1 G e)) 0, fun e => ?_, fun e => ?_⟩, ?_⟩
  · exact (GraphPath.arrow_src (ψ.app (op ⟨1⟩) (p1 G e)) 0).trans (kv (p1 G e) 0)
  · exact (GraphPath.arrow_tgt (ψ.app (op ⟨1⟩) (p1 G e)) 0).trans (kv (p1 G e) 1)
  · apply NatTrans.ext; funext m; ext p
    exact gp_ext (fun i => (kv p i).symm) (fun i => (ke p i).symm)

lemma hv_simp {n : ℕ} (i : Fin (n + 1)) :
    pathToSimplex.map (hv i) = SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
  ext x; fin_cases x; rfl

lemma he_simp {n : ℕ} (i : Fin n) : pathToSimplex.map (he i) = mkOfSucc i := by
  ext x; fin_cases x <;> rfl

lemma part3b (X : SSet.{u}) (G : GraphCat.{u})
    (e : restrictPath.{u}.obj X ≅ pathNerve.{u}.obj G) : X.IsStrictSegal := by
  let E : ∀ n : ℕ, X _⦋n⦌ → GraphPath G n := fun n => e.hom.app (op ⟨n⟩)
  have Eb : ∀ n, Function.Bijective (E n) := fun n =>
    (isIso_iff_bijective (e.hom.app (op ⟨n⟩))).1 inferInstance
  have Ev : ∀ {n : ℕ} (s : X _⦋n⦌) (i : Fin (n + 1)),
      E 0 (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s) = p0 G ((E n s).vertex i) := by
    intro n s i
    rw [← hv_simp, ← rv]
    exact nat' e.hom (hv i) s
  have Ee : ∀ {n : ℕ} (s : X _⦋n⦌) (i : Fin n),
      E 1 (X.map (mkOfSucc i).op s) = p1 G ((E n s).arrow i) := by
    intro n s i
    rw [← he_simp, ← re]
    exact nat' e.hom (he i) s
  have hd1 : δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext x; fin_cases x; rfl
  have hd0 : δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext x; fin_cases x; rfl
  have p1E : ∀ a : X _⦋1⦌, p1 G ((E 1 a).arrow 0) = E 1 a := fun a =>
    gp_ext (fun j => by
      fin_cases j
      · exact ((E 1 a).arrow_src 0)
      · exact ((E 1 a).arrow_tgt 0)) (fun j => by fin_cases j; rfl)
  have p0E : ∀ a : X _⦋0⦌, p0 G ((E 0 a).vertex 0) = E 0 a := fun a =>
    gp_ext (fun j => by fin_cases j; rfl) (fun j => j.elim0)
  refine ⟨fun n => ⟨fun s t h => ?_, fun p => ?_⟩⟩
  · apply (Eb n).1
    refine gp_ext (fun i => ?_) (fun i => ?_)
    · have := congrArg (fun q : X.Path n => (E 0 (q.vertex i))) h
      have := (Ev s i).symm.trans (this.trans (Ev t i))
      exact congrArg (fun q : GraphPath G 0 => q.vertex 0) this
    · have := congrArg (fun q : X.Path n => (E 1 (q.arrow i))) h
      have := (Ee s i).symm.trans (this.trans (Ee t i))
      exact congrArg (fun q : GraphPath G 1 => q.arrow 0) this
  · obtain ⟨s, hs⟩ := (Eb n).2
      { vertex := fun i => (E 0 (p.vertex i)).vertex 0
        arrow := fun i => (E 1 (p.arrow i)).arrow 0
        arrow_src := fun i => by
          rw [(E 1 (p.arrow i)).arrow_src 0]
          have h : X.map (δ (1 : Fin 2)).op (p.arrow i) = p.vertex i.castSucc := p.arrow_src i
          rw [← h, hd1, Ev]; rfl
        arrow_tgt := fun i => by
          rw [(E 1 (p.arrow i)).arrow_tgt 0]
          have h : X.map (δ (0 : Fin 2)).op (p.arrow i) = p.vertex i.succ := p.arrow_tgt i
          rw [← h, hd0, Ev]; rfl }
    refine ⟨s, SSet.Path.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · apply (Eb 0).1
      refine (Ev s i).trans ?_
      rw [hs]; exact p0E _
    · apply (Eb 1).1
      refine (Ee s i).trans ?_
      rw [hs]; exact p1E _

lemma part3 (X : SSet.{u}) : X.IsStrictSegal ↔
      ∃ G : GraphCat.{u}, Nonempty (restrictPath.{u}.obj X ≅ pathNerve.{u}.obj G) := by
  constructor
  · intro h
    obtain ⟨C, ⟨i⟩⟩ := essSurj X h
    exact ⟨forgetToGraph.obj C, ⟨restrictPath.mapIso i.symm ≪≫ (pathNerveForgetIso.app C).symm⟩⟩
  · rintro ⟨G, ⟨e⟩⟩
    exact part3b X G e

lemma part4 : ∃ F : Cat.{u, u} ⥤ SegalSSet.{u},
      F ⋙ ObjectProperty.ι _ = nerveFunctor.{u, u} ∧ F.IsEquivalence := by
  let F : Cat.{u, u} ⥤ SegalSSet.{u} :=
    ObjectProperty.lift _ nerveFunctor.{u, u} (fun C => Nerve.isStrictSegal C)
  have hF : F ⋙ ObjectProperty.ι _ = nerveFunctor.{u, u} := rfl
  have h1 : (F ⋙ ObjectProperty.ι _).Faithful := by rw [hF]; infer_instance
  have h2 : (F ⋙ ObjectProperty.ι _).Full := by rw [hF]; infer_instance
  have f1 : F.Faithful := Functor.Faithful.of_comp F (ObjectProperty.ι _)
  have f2 : F.Full := Functor.Full.of_comp_faithful F (ObjectProperty.ι _)
  have f3 : F.EssSurj := ⟨fun X => by
    obtain ⟨C, ⟨i⟩⟩ := essSurj X.obj X.property
    exact ⟨C, ⟨(ObjectProperty.ι _).preimageIso i⟩⟩⟩
  exact ⟨F, hF, { }⟩

lemma sp_ext' {P Q : SegalPullback.{u}} : ∀ (f g : SegalPullbackHom P Q)
    (_ : f.mapG = g.mapG) (_ : f.mapX = g.mapX), f = g := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl; rfl

lemma sp_ext {P Q : SegalPullback.{u}} {f g : P ⟶ Q}
    (h : SegalPullbackHom.mapX f = SegalPullbackHom.mapX g) : f = g := by
  have := part2a.{u}
  have h2 : SegalPullbackHom.mapG f = SegalPullbackHom.mapG g := by
    apply pathNerve.map_injective
    rw [← cancel_mono Q.iso.hom, SegalPullbackHom.comm f, SegalPullbackHom.comm g, h]
  exact sp_ext' f g h2 h

lemma sp_lift {P Q : SegalPullback.{u}} (x : P.sset ⟶ Q.sset) :
    ∃ f : P ⟶ Q, SegalPullbackHom.mapX f = x := by
  have := part2b.{u}
  obtain ⟨g, hg⟩ := pathNerve.map_surjective (P.iso.hom ≫ restrictPath.map x ≫ Q.iso.inv)
  exact ⟨⟨g, x, by rw [hg]; simp⟩, rfl⟩

lemma part5 : catToPullback.{u}.IsEquivalence := by
  have f1 : catToPullback.{u}.Faithful := ⟨fun {C D} f g h =>
    nerveFunctor.map_injective (congrArg SegalPullbackHom.mapX h)⟩
  have f2 : catToPullback.{u}.Full := ⟨fun {C D} f => by
    obtain ⟨g, hg⟩ := nerveFunctor.map_surjective (SegalPullbackHom.mapX f)
    exact ⟨g, sp_ext hg⟩⟩
  have f3 : catToPullback.{u}.EssSurj := ⟨fun P => by
    obtain ⟨C, ⟨i⟩⟩ := essSurj P.sset (part3b _ _ P.iso.symm)
    obtain ⟨a, ha⟩ := sp_lift (P := catToPullback.obj C) (Q := P) i.hom
    obtain ⟨b, hb⟩ := sp_lift (P := P) (Q := catToPullback.obj C) i.inv
    refine ⟨C, ⟨⟨a, b, sp_ext ?_, sp_ext ?_⟩⟩⟩
    · change SegalPullbackHom.mapX a ≫ SegalPullbackHom.mapX b = 𝟙 _
      rw [ha, hb]; exact i.hom_inv_id
    · change SegalPullbackHom.mapX b ≫ SegalPullbackHom.mapX a = 𝟙 _
      rw [ha, hb]; exact i.inv_hom_id⟩
  exact { }

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_384759.main := by
  exact ⟨OMA_Helpers.part1, ⟨OMA_Helpers.part2b, OMA_Helpers.part2a⟩, OMA_Helpers.part3,
    OMA_Helpers.part4, OMA_Helpers.part5⟩
