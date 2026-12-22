import OMAStatements.S_mo_268968

open OMA.S_mo_268968

namespace OMA.P_mo_268968

lemma conn {G : PtGpd} {x y : G.Obj}
    (h : Quot.mk (GpdConn G) x = Quot.mk (GpdConn G) y) : Nonempty (G.Hom x y) := by
  let s : Setoid G.Obj := ⟨GpdConn G, fun a => ⟨G.id a⟩,
    fun ⟨f⟩ => ⟨G.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨G.comp g f⟩⟩
  exact @Quotient.exact _ s x y h

lemma cancelInv (G : PtGpd) {x y z : G.Obj} (a : G.Hom y z) (b : G.Hom x y) :
    G.comp (G.comp a b) (G.inv b) = a := by
  erw [G.comp_assoc, G.comp_inv, G.comp_id]

lemma cancelBack (G : PtGpd) {x y z : G.Obj} (a : G.Hom x z) (b : G.Hom x y) :
    G.comp (G.comp a (G.inv b)) b = a := by
  erw [G.comp_assoc, G.inv_comp, G.comp_id]

lemma conjEq {G H : PtGpd} (F : PtFunctor G H) (g : pi1 G) (k : pi1 H) :
    pi1Map F g = k ↔ H.comp F.map_pt (F.map g) = H.comp k F.map_pt := by
  constructor
  · intro h
    have e := congrArg (fun a : pi1 H => H.comp a F.map_pt) h
    change H.comp (H.comp (H.comp F.map_pt (F.map g)) (H.inv F.map_pt)) F.map_pt = _ at e
    erw [cancelBack] at e
    exact e
  · intro h
    change H.comp (H.comp F.map_pt (F.map g)) (H.inv F.map_pt) = k
    erw [h, cancelInv]

lemma proj1 {G H : PtGpd} (F : PtFunctor G H) (h : pi1 (hofib F)) :
    pi1Map (hofibProj F) h = h.val := by
  apply (conjEq (hofibProj F) h h.val).2
  change G.comp (G.id G.pt) h.val = G.comp h.val (G.id G.pt)
  erw [G.id_comp, G.comp_id]

lemma seq {G H : PtGpd} (F : PtFunctor G H) :
    Function.Injective (pi1Map (hofibProj F)) ∧
    (∀ g : pi1 G, (∃ h : pi1 (hofib F), pi1Map (hofibProj F) h = g) ↔ pi1Map F g = H.id H.pt) ∧
    (∀ γ : pi1 H, connectingMap F γ = pi0Pt (hofib F) ↔ ∃ g : pi1 G, pi1Map F g = γ) ∧
    (∀ z : pi0 (hofib F), pi0Map (hofibProj F) z = pi0Pt G ↔ ∃ γ : pi1 H, connectingMap F γ = z) ∧
    (∀ c : pi0 G, pi0Map F c = pi0Pt H ↔ ∃ z : pi0 (hofib F), pi0Map (hofibProj F) z = c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    erw [proj1, proj1] at h
    exact h
  · intro g
    erw [conjEq, H.id_comp]
    constructor
    · rintro ⟨h, e⟩
      erw [proj1] at e
      subst g
      exact h.property
    · intro hg
      exact ⟨⟨g, hg⟩, proj1 F ⟨g, hg⟩⟩
  · intro γ
    constructor
    · intro e
      obtain ⟨h⟩ := conn e
      exact ⟨h.val, (conjEq F h.val γ).2 h.property⟩
    · rintro ⟨g, e⟩
      exact Quot.sound ⟨⟨g, (conjEq F g γ).1 e⟩⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro a
    constructor
    · intro e
      obtain ⟨u⟩ : Nonempty (G.Hom G.pt a.1) := conn e.symm
      let γ := H.comp (H.comp a.2 (F.map u)) (H.inv F.map_pt)
      refine ⟨γ, Quot.sound ⟨⟨u, ?_⟩⟩⟩
      change H.comp a.2 (F.map u) = H.comp γ F.map_pt
      exact (cancelBack H _ _).symm
    · rintro ⟨γ, e⟩
      erw [← e]
      rfl
  · intro c
    refine Quot.inductionOn c ?_
    intro x
    constructor
    · intro e
      obtain ⟨a⟩ : Nonempty (H.Hom (F.obj x) H.pt) := conn e
      exact ⟨Quot.mk _ ⟨x, a⟩, rfl⟩
    · rintro ⟨z, e⟩
      revert e
      refine Quot.inductionOn z ?_
      intro a e
      change Quot.mk (GpdConn G) a.1 = Quot.mk (GpdConn G) x at e
      erw [← e]
      exact Quot.sound ⟨a.2⟩

def canObj {G H : PtGpd} (F : PtFunctor G H) (γ : pi1 H) :
    (hofib (hofibProj F)).Obj := ⟨⟨G.pt, H.comp γ F.map_pt⟩, G.id G.pt⟩

lemma iter {G H : PtGpd} (F : PtFunctor G H) :
    Nonempty (pi0 (hofib (hofibProj F)) ≃ pi1 H) ∧
    Nonempty (pi1 (hofib (hofibProj F)) ≃ Unit) := by
  constructor
  · let k : pi1 H → pi0 (hofib (hofibProj F)) := fun γ => Quot.mk _ (canObj F γ)
    refine ⟨(Equiv.ofBijective k ⟨?_, ?_⟩).symm⟩
    · intro γ δ e
      obtain ⟨h⟩ := conn e
      let u : G.Hom G.pt G.pt := h.val.val
      have hu : u = G.id G.pt := by
        have q : G.comp (G.id G.pt) u = G.id G.pt := h.property
        erw [G.id_comp] at q
        exact q
      have q : H.comp (H.comp δ F.map_pt) (F.map u) = H.comp γ F.map_pt := h.val.property
      erw [hu, F.map_id, H.comp_id] at q
      have r := congrArg (fun a => H.comp a (H.inv F.map_pt)) q
      erw [cancelInv, cancelInv] at r
      exact r.symm
    · intro z
      refine Quot.inductionOn z ?_
      rintro ⟨⟨x, a⟩, b⟩
      change G.Hom x G.pt at b
      let γ := H.comp (H.comp a (H.inv (F.map b))) (H.inv F.map_pt)
      refine ⟨γ, (Quot.sound ⟨⟨⟨b, ?_⟩, ?_⟩⟩).symm⟩
      · change H.comp (H.comp γ F.map_pt) (F.map b) = a
        dsimp [γ]
        erw [cancelBack, cancelBack]
      · exact G.id_comp b
  · refine ⟨⟨fun _ => (), fun _ => (hofib (hofibProj F)).id _, ?_, fun u => by cases u; rfl⟩⟩
    intro h
    apply Subtype.ext
    apply Subtype.ext
    let u : G.Hom G.pt G.pt := h.val.val
    have q : G.comp (G.id G.pt) u = G.id G.pt := h.property
    erw [G.id_comp] at q
    exact q.symm

lemma concrete : Nonempty (pi0 (hofib zeroToBZ2) ≃ Bool) ∧
    Nonempty (pi1 (hofib zeroToBZ2) ≃ Unit) := by
  constructor
  · let k : Bool → pi0 (hofib zeroToBZ2) := fun b => Quot.mk _ ⟨(), b⟩
    refine ⟨(Equiv.ofBijective k ⟨?_, ?_⟩).symm⟩
    · intro a b e
      obtain ⟨h⟩ := conn e
      have q := h.property
      change xor b false = a at q
      cases b <;> cases a <;> simp_all
    · intro z
      refine Quot.inductionOn z ?_
      rintro ⟨⟨⟩, b⟩
      exact ⟨b, rfl⟩
  · refine ⟨⟨fun _ => (), fun _ => (hofib zeroToBZ2).id _, ?_, fun u => by cases u; rfl⟩⟩
    intro h
    apply Subtype.ext
    exact @Subsingleton.elim Unit inferInstance _ _

lemma obstruction : IsEmpty HypotheticalOmega2Fiber := by
  refine ⟨fun S => ?_⟩
  obtain ⟨γ, hγ⟩ := S.bz2_pi1_nontriv
  let f := S.starToBZ2
  have hn : S.boundary f γ ≠ S.pt0 (S.fib f) := by
    intro h
    obtain ⟨g, hg⟩ := (S.exact_pi1Y f γ).1 h
    erw [S.star_pi1_sub g (S.pt1 S.star), S.pi1Map_pt] at hg
    exact hγ hg.symm
  obtain ⟨a, ha⟩ := (S.exact_pi0X (S.fibProj f) (S.boundary f γ)).1 (S.star_pi0_sub _ _)
  obtain ⟨b, hb⟩ := (S.exact_pi0X (S.fibProj f) (S.pt0 (S.fib f))).1 (S.star_pi0_sub _ _)
  obtain ⟨e⟩ := S.omega2_shift f
  have hab := e.injective (S.bz2_pi2_sub (e a) (e b))
  exact hn (ha.symm.trans (hab ▸ hb))

end OMA.P_mo_268968

open OMA.P_mo_268968

theorem OMA.solution : type_of% @OMA.S_mo_268968.main := by
  exact ⟨seq, iter, ⟨concrete.1, concrete.2, (iter zeroToBZ2).1⟩, obstruction⟩
