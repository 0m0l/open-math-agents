import OMAReductions.R_mo_417403_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

open OMA.R_mo_417403_R1 OMA.S_mo_417403

private theorem hom_ext {A B : SSet} {f g : SSetHom A B}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have hh : f.app = g.app := funext fun n => funext (h n)
  cases f
  cases g
  cases hh
  rfl

private theorem at_app {A B : SSet} {f g : SSetHom A B} (h : f = g)
    (n : Nat) (x : A.obj n) : f.app n x = g.app n x :=
  congrFun (congrArg (fun k => k.app n) h) x

private theorem assoc {A B C D : SSet} (h : SSetHom C D) (g : SSetHom B C)
    (f : SSetHom A B) : sComp h (sComp g f) = sComp (sComp h g) f := rfl

private theorem id_comp {A B : SSet} (f : SSetHom A B) : sComp (sId B) f = f := by
  apply hom_ext
  intros
  rfl

private theorem comp_id {A B : SSet} (f : SSetHom A B) : sComp f (sId A) = f := by
  apply hom_ext
  intros
  rfl

private theorem pb_pair {D X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    (a : SSetHom D X) (b : SSetHom D T) (h : sComp p a = sComp f b) :
    ∃ k : SSetHom D (sPullback p f),
      sComp (sPullbackFst p f) k = a ∧ sComp (sPullbackSnd p f) k = b := by
  refine ⟨{ app := fun n x => ⟨⟨a.app n x, b.app n x⟩, at_app h n x⟩
            naturality := fun φ x => Subtype.ext (Prod.ext (a.naturality φ x)
              (b.naturality φ x)) }, ?_, ?_⟩ <;> apply hom_ext <;> intros <;> rfl

private theorem pb_ext {D X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    {a b : SSetHom D (sPullback p f)}
    (h₁ : sComp (sPullbackFst p f) a = sComp (sPullbackFst p f) b)
    (h₂ : sComp (sPullbackSnd p f) a = sComp (sPullbackSnd p f) b) : a = b := by
  apply hom_ext
  intro n x
  exact Subtype.ext (Prod.ext (at_app h₁ n x) (at_app h₂ n x))

private theorem pb_comm {X T S : SSet} (p : SSetHom X S) (f : SSetHom T S) :
    sComp p (sPullbackFst p f) = sComp f (sPullbackSnd p f) :=
  hom_ext fun _ z => z.property

private theorem pull_lifting {A B X S T : SSet} (j : SSetHom A B)
    (p : SSetHom X S) (g : SSetHom T S)
    (u : SSetHom A (sPullback p g)) (v : SSetHom B T)
    (c : sComp (sPullbackSnd p g) u = sComp v j)
    (fill : sComp p (sComp (sPullbackFst p g) u) = sComp (sComp g v) j →
      ∃ l : SSetHom B X, sComp l j = sComp (sPullbackFst p g) u ∧
        sComp p l = sComp g v) :
    ∃ l : SSetHom B (sPullback p g), sComp l j = u ∧
      sComp (sPullbackSnd p g) l = v := by
  obtain ⟨l, hl₁, hl₂⟩ := fill (by rw [assoc, pb_comm, ← assoc, c, assoc])
  obtain ⟨k, hk₁, hk₂⟩ := pb_pair l v hl₂
  refine ⟨k, pb_ext ?_ ?_, hk₂⟩
  · rw [assoc, hk₁, hl₁]
  · rw [assoc, hk₂, c]

private theorem cart_edge_pull {X S T : SSet} (p : SSetHom X S) (g : SSetHom T S)
    (e : (sPullback p g).obj 1) (he : IsCartesianEdge p e.val.1) :
    IsCartesianEdge (sPullbackSnd p g) e := by
  intro n hn u v c h
  apply pull_lifting _ p g u v c
  intro hc
  apply he n hn (sComp (sPullbackFst p g) u) (sComp g v) hc
  exact congrArg (fun z : (sPullback p g).obj 1 => z.val.1) h

private theorem cart_stability : H2 := by
  intro X S T p g hp
  refine ⟨?_, ?_⟩
  · intro n i hi hn u v c
    exact pull_lifting _ p g u v c (hp.1 n i hi hn _ _)
  · intro e x h
    change x.val.2 = T.map targetVertexMap e at h
    have hc : p.app 0 x.val.1 = S.map targetVertexMap (g.app 1 e) := by
      rw [← g.naturality, ← h]
      exact x.property
    obtain ⟨e', he', ht, hg⟩ := hp.2 (g.app 1 e) x.val.1 hc
    let z : (sPullback p g).obj 1 := ⟨⟨e', e⟩, hg⟩
    exact ⟨z, cart_edge_pull p g z he', Subtype.ext (Prod.ext ht h.symm), rfl⟩


theorem OMA.solution : OMA.R_mo_417403_R1.H2 := cart_stability
