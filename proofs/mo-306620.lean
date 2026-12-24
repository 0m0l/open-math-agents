import OMAStatements.S_mo_306620

/- Crux: pull translation vectors back along the variable injection.
Taking the group component contravariantly gives exactly the identity
needed to transport the algebraic model, and gives strict composition. -/

open OMA.S_mo_306620 MvPolynomial Function
noncomputable section
namespace Transport
universe v

def identity (S : Frame.{v}) : Arrow S S where
  M := LinearMap.id
  s := MonoidHom.id _
  upper := fun _ b => ⟨b,fun _ h => h⟩
  equiv := fun _ _ => rfl

def chain {S T U : Frame.{v}} (f : Arrow S T) (g : Arrow T U) : Arrow S U where
  M := g.M.comp f.M
  s := f.s.comp g.s
  upper a b := by
    obtain ⟨c,hc⟩ := f.upper a b
    obtain ⟨d,hd⟩ := g.upper a c
    exact ⟨d,fun x hx => hd _ (hc x hx)⟩
  equiv y x := by simp only [LinearMap.comp_apply,MonoidHom.comp_apply,g.equiv,f.equiv]

lemma laws : Laws :=
  ⟨identity,@chain,fun _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,
    fun _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩

lemma extension : Extension := by
  intro S D L s hD hL he
  refine ⟨⟨D.toLinearMap.comp (LinearMap.id + L),s,?_,he⟩,fun _ => rfl,rfl⟩
  intro a b
  obtain ⟨d,hd⟩ := hL a b
  refine ⟨max b d,?_⟩
  intro x hx r hr
  change S.P r (D (x + L x)) ≠ 0 at hr
  by_cases h : S.P r x = 0
  · have hn : S.P r (L x) ≠ 0 := by
      intro hz
      exact hr (by rw [hD,map_add,h,hz,add_zero,map_zero])
    obtain ⟨h₁,h₂⟩ := hd x hx r hn
    exact ⟨h₁.le,h₂.trans (le_max_right _ _)⟩
  · exact ⟨(hx r h).1,(hx r h).2.trans (le_max_left _ _)⟩

lemma pull : Pull := by
  intro S T f
  constructor
  · intro hm ha g e
    have hs : f.s = g.s := by
      apply MonoidHom.ext
      intro y
      apply ha
      apply LinearMap.ext
      intro x
      apply hm
      rw [← f.equiv,e,g.equiv]
    cases f
    cases g
    congr
  · intro X W π γ hc he
    exact ⟨fun x y z => by rw [← map_mul,hc],fun x y v => by rw [← f.equiv,he]⟩

lemma shifts (n : ℕ) : shift (1 : Trans n) = AlgHom.id ℝ _ ∧
    ∀ g h : Trans n, shift (g*h) = (shift g).comp (shift h) := by
  constructor
  · apply MvPolynomial.algHom_ext
    intro i
    simp [shift]
  · intro g h
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift,add_assoc]

def restrict {m n : ℕ} (i : Fin m ↪ Fin n) : Trans n →* Trans m where
  toFun g := Multiplicative.ofAdd (g.toAdd ∘ i)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma natural {m n : ℕ} (i : Fin m ↪ Fin n) (g : Trans n) :
    (shift g).comp (rename i) = (rename i).comp (shift (restrict i g)) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [shift,restrict]

def embed {m n : ℕ} (i : Fin m ↪ Fin n) : Arrow (poly m) (poly n) where
  M := (rename i).toLinearMap
  s := restrict i
  upper a b := by
    refine ⟨b,?_⟩
    intro x h r hr
    apply h r
    intro hz
    apply hr
    have H : (poly n).P r (rename i x) = rename i ((poly m).P r x) := by
      simp only [poly]
      split
      · exact (rename_homogeneousComponent _ _).symm
      · exact (map_zero (rename i)).symm
    exact H.trans ((congrArg (rename i) hz).trans (map_zero _))
  equiv g x := DFunLike.congr_fun (natural i g) x

lemma examples : Example := by
  refine ⟨shifts,?_⟩
  intro m n i
  refine ⟨embed i,rename_injective i i.injective,?_,fun _ => rfl,fun _ => rfl⟩
  intro g
  obtain ⟨h,hh⟩ := i.injective.surjective_comp_right (Multiplicative.toAdd (show Trans m from g))
  exact ⟨Multiplicative.ofAdd h,congrArg Multiplicative.ofAdd hh⟩

end Transport

theorem OMA.solution : type_of% @OMA.S_mo_306620.main :=
  ⟨Transport.laws,Transport.extension,Transport.pull,Transport.examples⟩
