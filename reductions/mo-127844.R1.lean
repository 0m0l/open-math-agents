import OMAStatements.S_mo_127844

-- Credit: @bigdegenenergy
namespace OMA.R_mo_127844_R1

open OMA.S_mo_127844 hiding main

/-- The classical group law, with the three prescribed convolution operations. -/
def H1 : Prop :=
  ∀ G : Groupoid, ∃ GG : GroupStruct (GroupoidBisection G),
    GG.mul = groupoidBisMul G ∧ GG.one = groupoidBisOne G ∧ GG.inv = groupoidBisInv G

/-- The fundamental groupoid on the vertices, at the level of bisections:
quotient projection, triangle compatibility, and naturality on vertices. -/
def H2 : Prop :=
  ∀ X : KanComplex, ∃ (G : Groupoid) (e : Bijection (X.obj 0) G.Obj)
      (q : KanBisection X.toSimplicialSet → GroupoidBisection G),
    Function.Surjective q ∧
    (∀ a b, BisHomotopic X.toSimplicialSet a b ↔ q a = q b) ∧
    q (kanBisOne X.toSimplicialSet) = groupoidBisOne G ∧
    (∀ a b c, IsComposite X.toSimplicialSet a b c →
      groupoidBisMul G (q a) (q b) = q c) ∧
    (∀ a x, (q a).tgtBijection.toFun (e.toFun x) = e.toFun (a.tgtBijection.toFun x))

/-- Nerve realization with a strict bisection comparison and unique long edges
for inner triangles. This does not assume a group on the nerve quotient. -/
def H3 : Prop :=
  ∀ G : Groupoid, ∃ (N : KanComplex)
      (e : Bijection (GroupoidBisection G) (KanBisection N.toSimplicialSet)),
    IsGroupoidNerve G N.toSimplicialSet ∧
    e.toFun (groupoidBisOne G) = kanBisOne N.toSimplicialSet ∧
    (∀ a b, IsComposite N.toSimplicialSet (e.toFun a) (e.toFun b)
      (e.toFun (groupoidBisMul G a b))) ∧
    (∀ u v : N.obj 2, N.face 1 0 u = N.face 1 0 v →
      N.face 1 2 u = N.face 1 2 v → N.face 1 1 u = N.face 1 1 v)

/-- A triangle in a one-vertex Kan complex with two identity short edges
and a nonidentity long edge. The intended model is a two-loop 1-coskeleton. -/
def H4 : Prop :=
  ∃ (K : KanComplex) (v : K.obj 0) (t : K.obj 2),
    (∀ x : K.obj 0, x = v) ∧
    K.face 1 0 t = K.degen 0 0 v ∧ K.face 1 2 t = K.degen 0 0 v ∧
    K.face 1 1 t ≠ K.degen 0 0 v

section

private theorem bij_ext {A B : Type} {p q : Bijection A B}
    (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  have hi (y : B) : p.invFun y = q.invFun y := calc
    p.invFun y = q.invFun (q.toFun (p.invFun y)) := (q.left_inv _).symm
    _ = q.invFun (p.toFun (p.invFun y)) := congrArg q.invFun (h _).symm
    _ = q.invFun y := congrArg q.invFun (p.right_inv y)
  cases p
  cases q
  exact (Bijection.mk.injEq ..).mpr ⟨funext h, funext hi⟩

private theorem kan_ext {S : SimplicialSet} {a b : KanBisection S}
    (h : a.sectionMap = b.sectionMap) : a = b := by
  have ht : a.tgtBijection = b.tgtBijection := by
    apply bij_ext
    intro x
    rw [← a.tgt_eq, ← b.tgt_eq, h]
  cases a
  cases b
  exact (KanBisection.mk.injEq ..).mpr ⟨h, ht⟩

private theorem degen_triangle (S : SimplicialSet) (u : S.obj 1) :
    S.face 1 0 (S.degen 1 0 u) = u ∧
    S.face 1 1 (S.degen 1 0 u) = u ∧
    S.face 1 2 (S.degen 1 0 u) = S.degen 0 0 (S.face 0 1 u) :=
  ⟨S.face_degen_eq_left 1 0 u, S.face_degen_eq_right 1 0 u,
    S.face_degen_gt 0 0 0 (by decide) u⟩

private theorem comp_exists (X : KanComplex) (a b : KanBisection X.toSimplicialSet) :
    ∃ c : KanBisection X.toSimplicialSet, IsComposite X.toSimplicialSet a b c := by
  let S := X.toSimplicialSet
  let horn (x : S.obj 0) : Horn S 1 1 :=
    { faceVal := fun i _ => if i = 0 then a.sectionMap (b.tgtBijection.toFun x)
        else b.sectionMap x
      compat := by
        intro i j _ hi hj
        have ei : i = 0 := by
          apply Fin.ext
          have h : i.val ≠ 1 := fun he => hi (Fin.ext he)
          have hl : i.val < 2 := i.isLt
          change i.val = 0
          omega
        have ej : j = 1 := by
          apply Fin.ext
          have h : j.val ≠ 0 := fun he => hj (Fin.ext (congrArg Nat.succ he))
          have hl : j.val < 2 := j.isLt
          change j.val = 1
          omega
        subst i
        subst j
        change S.face 0 0 (b.sectionMap x) =
          S.face 0 1 (a.sectionMap (b.tgtBijection.toFun x))
        exact (b.tgt_eq x).trans (a.src_eq _).symm }
  let t (x : S.obj 0) : S.obj 2 := (X.fill 1 1 (horn x)).simplex
  have d₀ (x : S.obj 0) : S.face 1 0 (t x) = a.sectionMap (b.tgtBijection.toFun x) :=
    (X.fill 1 1 (horn x)).fills 0 (by decide)
  have d₂ (x : S.obj 0) : S.face 1 2 (t x) = b.sectionMap x :=
    (X.fill 1 1 (horn x)).fills 2 (by decide)
  let c : KanBisection S :=
    { sectionMap := fun x => S.face 1 1 (t x)
      src_eq := by
        intro x
        have h := S.face_face 0 1 1 (by decide) (t x)
        change S.face 0 1 (S.face 1 2 (t x)) = S.face 0 1 (S.face 1 1 (t x)) at h
        change S.face 0 1 (S.face 1 1 (t x)) = x
        rw [← h, d₂]
        exact b.src_eq x
      tgtBijection := (autGroupStruct (S.obj 0)).mul a.tgtBijection b.tgtBijection
      tgt_eq := by
        intro x
        have h := S.face_face 0 0 0 (by decide) (t x)
        change S.face 0 0 (S.face 1 1 (t x)) = S.face 0 0 (S.face 1 0 (t x)) at h
        change S.face 0 0 (S.face 1 1 (t x)) = a.tgtBijection.toFun (b.tgtBijection.toFun x)
        rw [h, d₀]
        exact a.tgt_eq _ }
  exact ⟨c, fun x => ⟨t x, d₂ x, d₀ x, rfl⟩⟩

/-- Transport convolution from the classical group to the quotient of sections.
The representative-level preservation of vertex permutations descends as well. -/
private theorem kan_group (hcl : H1) (hfund : H2) (X : KanComplex) :
    (∀ a : KanBisection X.toSimplicialSet, BisHomotopic X.toSimplicialSet a a) ∧
    (∀ a b : KanBisection X.toSimplicialSet,
      BisHomotopic X.toSimplicialSet a b → BisHomotopic X.toSimplicialSet b a) ∧
    (∀ a b c : KanBisection X.toSimplicialSet,
      BisHomotopic X.toSimplicialSet a b → BisHomotopic X.toSimplicialSet b c →
      BisHomotopic X.toSimplicialSet a c) ∧
    (∀ a b : KanBisection X.toSimplicialSet,
      BisHomotopic X.toSimplicialSet a b → a.tgtBijection = b.tgtBijection) ∧
    (∀ a b : KanBisection X.toSimplicialSet,
      ∃ c : KanBisection X.toSimplicialSet, IsComposite X.toSimplicialSet a b c) ∧
    (∀ a a' b b' c c' : KanBisection X.toSimplicialSet,
      BisHomotopic X.toSimplicialSet a a' → BisHomotopic X.toSimplicialSet b b' →
      IsComposite X.toSimplicialSet a b c → IsComposite X.toSimplicialSet a' b' c' →
      BisHomotopic X.toSimplicialSet c c') ∧
    (∃ (GX : GroupStruct (BisGroup X)) (Φ : GroupHom GX (autGroupStruct (X.obj 0))),
      GX.one = Quot.mk _ (kanBisOne X.toSimplicialSet) ∧
      (∀ a b c : KanBisection X.toSimplicialSet, IsComposite X.toSimplicialSet a b c →
        GX.mul (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ c) ∧
      (∀ a : KanBisection X.toSimplicialSet, Φ.toFun (Quot.mk _ a) = a.tgtBijection)) := by
  obtain ⟨G, e, q, hsurj, heq, hu, hm, ht⟩ := hfund X
  obtain ⟨GG, hmul, hone, _⟩ := hcl G
  have ei : Function.Injective e.toFun := Function.LeftInverse.injective e.left_inv
  have hperm (a b : KanBisection X.toSimplicialSet) (h : BisHomotopic X.toSimplicialSet a b) :
      a.tgtBijection = b.tgtBijection := by
    apply bij_ext
    intro x
    apply ei
    rw [← ht a x, ← ht b x, (heq a b).mp h]
  refine ⟨fun a => (heq a a).mpr rfl, fun a b h => (heq b a).mpr ((heq a b).mp h).symm,
    fun a b c h k => (heq a c).mpr (((heq a b).mp h).trans ((heq b c).mp k)),
    hperm, comp_exists X, ?_, ?_⟩
  · intro a a' b b' c c' ha hb hc hc'
    apply (heq c c').mpr
    rw [← hm a b c hc, ← hm a' b' c' hc', (heq a a').mp ha, (heq b b').mp hb]
  · let F : BisGroup X → GroupoidBisection G := Quot.lift q (fun a b => (heq a b).mp)
    have hFi : Function.Injective F := by
      intro u v
      refine Quot.inductionOn u (fun a => ?_)
      refine Quot.inductionOn v (fun b => ?_)
      intro h
      exact Quot.sound ((heq a b).mpr h)
    have hFs : Function.Surjective F := by
      intro g
      obtain ⟨a, ha⟩ := hsurj g
      exact ⟨Quot.mk _ a, ha⟩
    let j (g : GroupoidBisection G) : BisGroup X := Classical.choose (hFs g)
    have hj (g : GroupoidBisection G) : F (j g) = g := Classical.choose_spec (hFs g)
    let GX : GroupStruct (BisGroup X) :=
      { mul := fun u v => j (GG.mul (F u) (F v))
        one := j GG.one
        inv := fun u => j (GG.inv (F u))
        mul_assoc := by intro a b c; apply hFi; simp only [hj, GG.mul_assoc]
        one_mul := by intro a; apply hFi; simp only [hj, GG.one_mul]
        mul_one := by intro a; apply hFi; simp only [hj, GG.mul_one]
        mul_left_inv := by intro a; apply hFi; simp only [hj, GG.mul_left_inv]
        mul_right_inv := by intro a; apply hFi; simp only [hj, GG.mul_right_inv] }
    have h₁ : GX.one = Quot.mk _ (kanBisOne X.toSimplicialSet) :=
      hFi ((hj _).trans (hone.trans hu.symm))
    have h₂ (a b c : KanBisection X.toSimplicialSet) (h : IsComposite X.toSimplicialSet a b c) :
        GX.mul (Quot.mk _ a) (Quot.mk _ b) = Quot.mk _ c := by
      apply hFi
      change F (j (GG.mul (q a) (q b))) = q c
      rw [hj, hmul]
      exact hm a b c h
    let P : BisGroup X → Bijection (X.obj 0) (X.obj 0) :=
      Quot.lift (fun a => a.tgtBijection) hperm
    let Φ : GroupHom GX (autGroupStruct (X.obj 0)) :=
      { toFun := P
        map_one := by rw [h₁]; rfl
        map_mul := by
          intro u v
          refine Quot.inductionOn u (fun a => ?_)
          refine Quot.inductionOn v (fun b => ?_)
          obtain ⟨c, hc⟩ := comp_exists X a b
          rw [h₂ a b c hc]
          apply bij_ext
          intro x
          apply ei
          change e.toFun (c.tgtBijection.toFun x) =
            e.toFun (a.tgtBijection.toFun (b.tgtBijection.toFun x))
          rw [← ht c x, ← ht a (b.tgtBijection.toFun x), ← ht b x]
          exact congrArg (fun g : GroupoidBisection G => g.tgtBijection.toFun (e.toFun x))
            (hm a b c hc).symm }
    exact ⟨GX, Φ, h₁, h₂, fun _ => rfl⟩

private theorem nerve_homotopy (N : KanComplex)
    (strict : ∀ u v : N.obj 2, N.face 1 0 u = N.face 1 0 v →
      N.face 1 2 u = N.face 1 2 v → N.face 1 1 u = N.face 1 1 v)
    (a b : KanBisection N.toSimplicialSet) :
    BisHomotopic N.toSimplicialSet a b ↔ a.sectionMap = b.sectionMap := by
  constructor
  · intro h
    funext x
    obtain ⟨t, d₂, d₁, d₀⟩ := h x
    obtain ⟨e₀, e₁, e₂⟩ := degen_triangle N.toSimplicialSet (b.sectionMap x)
    have e₂' := e₂.trans (congrArg (N.degen 0 0) (b.src_eq x))
    exact d₁.symm.trans ((strict t _ (d₀.trans e₀.symm) (d₂.trans e₂'.symm)).trans e₁)
  · intro h x
    obtain ⟨e₀, e₁, e₂⟩ := degen_triangle N.toSimplicialSet (b.sectionMap x)
    exact ⟨N.degen 1 0 (b.sectionMap x), e₂.trans (congrArg (N.degen 0 0) (b.src_eq x)),
      e₁.trans (congrFun h x).symm, e₀⟩

private theorem nerve_group (hc : H1) (hq : H2) (hn : H3) (G : Groupoid) :
    ∃ (NG : KanComplex) (GG : GroupStruct (GroupoidBisection G))
        (GNG : GroupStruct (BisGroup NG)),
      IsGroupoidNerve G NG.toSimplicialSet ∧
      GG.mul = groupoidBisMul G ∧ GG.one = groupoidBisOne G ∧ GG.inv = groupoidBisInv G ∧
      (∀ σ τ : KanBisection NG.toSimplicialSet,
        BisHomotopic NG.toSimplicialSet σ τ ↔ σ.sectionMap = τ.sectionMap) ∧
      (∀ σ₁ σ₂ τ : KanBisection NG.toSimplicialSet,
        IsComposite NG.toSimplicialSet σ₁ σ₂ τ →
        GNG.mul (Quot.mk _ σ₁) (Quot.mk _ σ₂) = Quot.mk _ τ) ∧
      Nonempty (GroupIso GG GNG) := by
  obtain ⟨N, e, hN, eone, emul, stric⟩ := hn G
  obtain ⟨GG, gm, go, gi⟩ := hc G
  obtain ⟨GX, _, u, m, _⟩ := (kan_group hc hq N).2.2.2.2.2.2
  have collapse := nerve_homotopy N stric
  refine ⟨N, GG, GX, hN, gm, go, gi, collapse, m, ?_⟩
  let f (a : GroupoidBisection G) : BisGroup N := Quot.mk _ (e.toFun a)
  let g : BisGroup N → GroupoidBisection G := Quot.lift e.invFun (fun a b h =>
    congrArg e.invFun (kan_ext ((collapse a b).mp h)))
  have gf (a : GroupoidBisection G) : g (f a) = a := e.left_inv a
  have fg (a : BisGroup N) : f (g a) = a := by
    refine Quot.inductionOn a (fun b => ?_)
    exact congrArg (Quot.mk _) (e.right_inv b)
  have fm (a b : GroupoidBisection G) : f (GG.mul a b) = GX.mul (f a) (f b) := by
    rw [gm]
    exact (m _ _ _ (emul a b)).symm
  have fo : f GG.one = GX.one := by
    rw [go, u]
    exact congrArg (Quot.mk _) eone
  refine ⟨⟨⟨f, fm, fo⟩, ⟨g, ?_, ?_⟩, gf, fg⟩⟩
  · intro a b
    apply Function.LeftInverse.injective gf
    simp only [fm, fg]
  · apply Function.LeftInverse.injective gf
    rw [fg, fo]

private theorem distinct_composites (h : H4) :
    ∃ (K : KanComplex) (a b c d : KanBisection K.toSimplicialSet),
      IsComposite K.toSimplicialSet a b c ∧ IsComposite K.toSimplicialSet a b d ∧
      c.sectionMap ≠ d.sectionMap := by
  obtain ⟨K, v, t, hv, d₀, d₂, ne⟩ := h
  let u := kanBisOne K.toSimplicialSet
  let c : KanBisection K.toSimplicialSet :=
    { sectionMap := fun _ => K.face 1 1 t
      src_eq := fun x => (hv _).trans (hv x).symm
      tgtBijection := (autGroupStruct (K.obj 0)).one
      tgt_eq := fun x => (hv _).trans (hv x).symm }
  refine ⟨K, u, u, u, c, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨e₀, e₁, e₂⟩ := degen_triangle K.toSimplicialSet (u.sectionMap x)
    exact ⟨K.degen 1 0 (u.sectionMap x), e₂.trans (congrArg (K.degen 0 0) (u.src_eq x)), e₀, e₁⟩
  · intro x
    rw [hv x]
    exact ⟨t, d₂, d₀, rfl⟩
  · intro he
    exact ne (congrFun he v).symm

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_127844.main := by
  intro hcl hfund hnerve hlocal
  exact ⟨hcl, kan_group hcl hfund, nerve_group hcl hfund hnerve, distinct_composites hlocal⟩

end OMA.R_mo_127844_R1
