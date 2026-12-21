import OMAStatements.S_mo_351720

/-!
Crux: the two maps from predicates into predicates on the double dual
both split along evaluation. They agree precisely at the coordinates.
Apply the algebra law to a functional which uses one proposed input on
the first image and the other off it.
-/

open Function OMA.S_mo_351720
namespace Answers
universe v

variable {R A X Y : Type v}

def point (a : D R A → A) (p : A → R) : Prop := ∀ w, p (a w) = w p

lemma depends (a : D R A → A) (ha : Laws a) (x y : D R A)
    (h : ∀ p, point a p → x p = y p) : a x = a y := by
  classical
  let L (p : A → R) (w : D R A) := p (a w)
  let J (p : A → R) (w : D R A) := w p
  let recover (d : D R A → R) (z : A) := d (fun p => p z)
  have hl (p : A → R) : recover (L p) = p := by
    funext z
    exact congrArg p (ha.1 z)
  let W : D R (D R A) := fun d =>
    if L (recover d) = d then x (recover d) else y (recover d)
  have l : (fun p => W (L p)) = x := by
    funext p
    simp [W,hl]
  have r : (fun p => W (J p)) = y := by
    funext p
    change (if L p = J p then x p else y p) = y p
    split
    · exact h p (fun w => congrFun ‹L p = J p› w)
    · rfl
  exact (congrArg a l).symm.trans ((ha.2 W).trans (congrArg a r))

lemma reconstruct [Nontrivial R] (a : D R A → A) (ha : Laws a) :
    ∃ (X : Type v) (e : A ≃ (X → R)), Hom a (power R X) e ∧ Hom (power R X) a e.symm := by
  classical
  let P := {p : A → R // point a p}
  let toP (x : A) (p : P) := p.val x
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  let extend (z : P → R) : D R A := fun p => if h : point a p then z ⟨p,h⟩ else r
  let e : A ≃ (P → R) := {
    toFun := toP
    invFun := fun z => a (extend z)
    left_inv := by
      intro x
      exact (depends a ha (extend (toP x)) (fun p => p x)
        (fun p hp => by simp [extend,hp,toP])).trans (ha.1 x)
    right_inv := by
      intro z
      funext p
      exact (p.property _).trans (dif_pos p.property) }
  have m : Hom a (power R P) e := fun w => funext fun p => p.property w
  refine ⟨P,e,m,?_⟩
  intro w
  apply e.injective
  rw [e.apply_symm_apply,m]
  funext p
  change w (fun z => z p) = w (fun z => e (e.symm z) p)
  simp

lemma separate [Nontrivial R] {x y : X} (h : ∀ t : X → R, t x = t y) : x = y := by
  classical
  obtain ⟨a,b,hn⟩ := exists_pair_ne R
  by_contra he
  exact hn (by simpa [he] using h (fun z => if x = z then a else b))

lemma coordinates [Nontrivial R] (f : (X → R) → Y → R) :
    PMap f ↔ ∃! g : Y → X, ∀ t, f t = t ∘ g := by
  classical
  constructor
  · intro h
    obtain ⟨a,b,hn⟩ := exists_pair_ne R
    have H (y : Y) : ∃ x : X, (fun t : X → R => f t y) = (fun t => t x) := by
      by_contra! no
      let p (t : X → R) := f t y
      let w : D R (X → R) := fun q => if p = q then a else b
      have e : power R X w = power R X (fun _ => b) := by
        funext x
        exact if_neg (no x)
      have d := congrFun (h w) y
      rw [e,h] at d
      change b = w p at d
      exact hn (by simpa [w] using d.symm)
    choose g hg using H
    have eg (t : X → R) : f t = t ∘ g := funext fun y => congrFun (hg y) t
    refine ⟨g,eg,fun g' hg' => ?_⟩
    funext y
    exact separate (R := R) (fun t => congrFun ((hg' t).symm.trans (eg t)) y)
  · rintro ⟨g,hg,_⟩ w
    have e : f = fun t => t ∘ g := funext hg
    rw [e]
    rfl

lemma glue (R : Type v) [Nontrivial R] : Gluing R := by
  intro I U V l r Y b hb he
  choose g hg using (fun i => ((coordinates (b i)).mp (hb i)).exists)
  have matchAt (y : Y) (i j : I) : l i j (g i y) = r i j (g j y) := by
    apply separate (R := R)
    intro t
    have d := he i j t
    rw [hg i,hg j] at d
    exact congrFun d y
  let G (y : Y) : Matching U V l r := ⟨fun i => g i y, matchAt y⟩
  refine ⟨fun t => t ∘ G,⟨fun _ => rfl,fun i t => (hg i t).symm⟩,?_⟩
  rintro c ⟨hc,eq⟩
  obtain ⟨k,hk,_⟩ := (coordinates c).mp hc
  have E : k = G := by
    funext y
    apply Subtype.ext
    funext i
    apply separate (R := R)
    intro t
    have e := eq i t
    rw [hk,hg] at e
    exact congrFun e y
  subst k
  exact funext hk

lemma extra : ExtraArrow := by
  classical
  let U := Filter.hyperfilter ℕ
  refine ⟨fun S => S ∈ U, Filter.univ_mem, (Filter.empty_notMem U.toFilter), ?_, ?_⟩
  · intro S T
    exact ⟨Filter.inter_mem_iff, Ultrafilter.union_mem_iff,
      by dsimp only; rw [Ultrafilter.union_mem_iff, Ultrafilter.compl_mem_iff_notMem, imp_iff_not_or]⟩
  · rintro ⟨n,h⟩
    exact (Set.finite_singleton n).notMem_hyperfilter ((h {n}).mpr rfl)

end Answers

theorem OMA.solution : type_of% @OMA.S_mo_351720.main :=
  ⟨fun R _ => ⟨fun _ => ⟨fun _ => rfl,fun _ => rfl⟩,fun _ => Answers.reconstruct,
    fun _ _ => Answers.coordinates,Answers.glue R⟩,Answers.extra⟩
