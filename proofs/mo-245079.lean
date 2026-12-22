import OMAStatements.S_mo_245079

open OMA.S_mo_245079 AlgebraicGeometry
namespace OMA.P_mo_245079

variable {R : Type} [CommRing R] [Algebra ℂ R]

noncomputable def half (R : Type) [CommRing R] [Algebra ℂ R] : R := algebraMap ℂ R (1 / 2)

lemma two_half : half R + half R = 1 := by
  unfold half
  rw [← map_add, ← map_one (algebraMap ℂ R)]
  congr 1
  norm_num

noncomputable def weight (u : rootsTwo R) : R := half R * (1 + (u.val : R))

lemma root_sq (u : rootsTwo R) : (u.val : R)^2 = 1 :=
  congrArg (fun v : Rˣ => (v : R)) (show u.val ^ 2 = 1 from u.property)

lemma weight_one : weight (1 : rootsTwo R) = 1 := by
  change half R * (1 + 1) = 1
  linear_combination two_half (R := R)

lemma weight_mul (u v : rootsTwo R) :
    weight (u*v) = weight u * weight v + (1-weight u)*(1-weight v) := by
  change half R * (1 + (u.val : R)*(v.val : R)) = _
  unfold weight
  linear_combination -(half R * (1 + (u.val : R)) * (1 + (v.val : R)) - 1) * two_half (R := R)

lemma weight_idem (u : rootsTwo R) : weight u * weight u = weight u := by
  unfold weight
  linear_combination (half R)^2 * root_sq u + half R * (1 + (u.val : R)) * two_half (R := R)

def blend (c a b : R) : R := c*a+(1-c)*b

lemma blend_mul (c a b x y : R) (h : c*c=c) :
    blend c (a*x) (b*y) = blend c a b * blend c x y := by
  unfold blend
  linear_combination -(a-b)*(x-y)*h

def mix (c : R) (a b : Heis R) : Heis R :=
  ⟨blend c a.x b.x, blend c a.y b.y, blend c a.z b.z⟩

def act (c : R) (q : U R) : U R := (mix c q.1 q.2, mix c q.2 q.1)

lemma act_one (q : U R) : act (1:R) q = q := by
  rcases q with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  simp [act,mix,blend]

lemma act_comp (c d : R) (q : U R) :
    act c (act d q) = act (c*d+(1-c)*(1-d)) q := by
  rcases q with ⟨⟨a,b,e⟩,⟨f,g,h⟩⟩
  simp only [act,mix,blend,Prod.mk.injEq,Heis.mk.injEq]
  repeat' constructor <;> ring <;> simp

lemma mix_mul (c : R) (hc : c*c=c) (a b x y : Heis R) :
    mix c (a*x) (b*y) = mix c a b * mix c x y := by
  change Heis.mk (blend c (a.x+x.x) (b.x+y.x)) (blend c (a.y+x.y) (b.y+y.y))
    (blend c (a.z+x.z+a.x*x.y) (b.z+y.z+b.x*y.y)) =
    Heis.mk (blend c a.x b.x + blend c x.x y.x) (blend c a.y b.y + blend c x.y y.y)
    (blend c a.z b.z + blend c x.z y.z + blend c a.x b.x * blend c x.y y.y)
  rw [← blend_mul _ _ _ _ _ hc]
  congr 1 <;> unfold blend <;> ring

noncomputable def equiv (u : rootsTwo R) : U R ≃* U R where
  toFun := act (weight u)
  invFun := act (weight u)
  left_inv q := by
    rw [act_comp, ← weight_mul, show u*u=1 from Subtype.ext (by change u.val*u.val=1; rw [← pow_two]; exact u.property),
      weight_one,act_one]
  right_inv q := by
    rw [act_comp, ← weight_mul, show u*u=1 from Subtype.ext (by change u.val*u.val=1; rw [← pow_two]; exact u.property),
      weight_one,act_one]
  map_mul' q p := Prod.ext (mix_mul _ (weight_idem u) _ _ _ _) (mix_mul _ (weight_idem u) _ _ _ _)

noncomputable def diagonal : DiagonalAction where
  points R := {
    toFun := equiv
    map_one' := by
      apply MulEquiv.ext
      intro q
      change act (weight (1:rootsTwo R)) q = q
      rw [weight_one,act_one]
    map_mul' u v := by
      apply MulEquiv.ext
      intro q
      change act (weight (u*v)) q = act (weight u) (act (weight v) q)
      rw [weight_mul,act_comp] }
  naturality f u q := by
    rcases q with ⟨⟨a,b,c⟩,⟨d,e,g⟩⟩
    have hh : f (half _) = half _ := f.commutes _
    change (Heis.mk (f (blend (weight u) a d)) (f (blend (weight u) b e)) (f (blend (weight u) c g)),
      Heis.mk (f (blend (weight u) d a)) (f (blend (weight u) e b)) (f (blend (weight u) g c))) = _
    simp [equiv,act,mix,blend,weight,rootsMap,mapU,Heis.map,hh]

def negRoot : rootsTwo ℂ := ⟨-1, by change (-1 : ℂˣ)^2 = 1; simp⟩

lemma swap_eq (q : U ℂ) : diagonal.points ℂ negRoot q = q.swap := by
  have h : weight negRoot = 0 := by change half ℂ * (1 + (-1)) = 0; ring
  rcases q with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  change act (weight negRoot) _ = _
  simp [h,act,mix,blend,Prod.swap]

def central (a : Heis ℂ) : Prop := a.x=0 ∧ a.y=0

lemma commute_iff (a b : Heis ℂ) : a*b=b*a ↔ a.x*b.y=b.x*a.y := by
  change Heis.mk _ _ (a.z+b.z+a.x*b.y) = Heis.mk _ _ (b.z+a.z+b.x*a.y) ↔ _
  constructor
  · intro h
    have := congrArg Heis.z h
    dsimp at this
    linear_combination this
  · intro h
    congr 1 <;> try ring
    linear_combination h

lemma central_iff (a : Heis ℂ) : central a ↔ ∀ b : Heis ℂ, a*b=b*a := by
  simp only [commute_iff]
  constructor
  · rintro ⟨hx,hy⟩ b
    simp [hx,hy]
  · intro h
    exact ⟨by simpa using h ⟨0,1,0⟩, by simpa using (h ⟨1,0,0⟩).symm⟩

lemma central_mul {a b : Heis ℂ} (ha : central a) (hb : central b) : central (a*b) := by
  change a.x+b.x=0 ∧ a.y+b.y=0
  simp [ha.1,ha.2,hb.1,hb.2]

lemma central_of_two {a b c : Heis ℂ} (hab : a*b≠b*a)
    (ha : a*c=c*a) (hb : b*c=c*b) : central c := by
  rw [commute_iff] at ha hb
  have hn : a.x*b.y-b.x*a.y ≠ 0 := sub_ne_zero.mpr (fun h => hab ((commute_iff a b).mpr h))
  constructor
  · apply (mul_eq_zero.mp (show (a.x*b.y-b.x*a.y)*c.x=0 by
      linear_combination b.x*ha-a.x*hb)).resolve_left hn
  · apply (mul_eq_zero.mp (show (a.x*b.y-b.x*a.y)*c.y=0 by
      linear_combination b.y*ha-a.y*hb)).resolve_left hn

lemma maps_center (g : U ℂ ≃* U ℂ) (a b : Heis ℂ) (ha : central a) (hb : central b) :
    central (g (a,b)).1 ∧ central (g (a,b)).2 := by
  have h (q : U ℂ) : g (a,b)*q=q*g (a,b) := by
    obtain ⟨p,rfl⟩ := g.surjective q
    rw [← map_mul, ← map_mul]
    exact congrArg g (Prod.ext ((central_iff a).mp ha p.1) ((central_iff b).mp hb p.2))
  exact ⟨(central_iff _).mpr (fun x => congrArg Prod.fst (h (x,1))),
    (central_iff _).mpr (fun x => congrArg Prod.snd (h (1,x)))⟩

lemma no_square (g : U ℂ ≃* U ℂ) (hg : ∀ q, g (g q) = q.swap) : False := by
  have comm (q : U ℂ) : g q.swap = (g q).swap := by rw [← hg q, hg]
  let x : Heis ℂ := ⟨1,0,0⟩
  let y : Heis ℂ := ⟨0,1,0⟩
  have hxy : x*y ≠ y*x := by rw [ne_eq,commute_iff]; norm_num [x,y]
  have hx : ¬central x := by simp [central,x]
  have h1 : central (1 : Heis ℂ) := ⟨rfl,rfl⟩
  let F (a : Heis ℂ) := g (a,1)
  have hF (a b : Heis ℂ) : F a * F b ≠ F b * F a ∨ a*b=b*a := by
    by_cases h : a*b=b*a
    · exact Or.inr h
    left
    intro hh
    apply h
    have eq : ((a,1) : U ℂ)*(b,1)=(b,1)*(a,1) := g.injective (by rw [map_mul,map_mul]; exact hh)
    exact congrArg Prod.fst eq
  have cross (a b : Heis ℂ) : F a * (F b).swap = (F b).swap * F a := by
    change g (a,1) * (g (b,1)).swap = _
    rw [← comm, ← map_mul, ← map_mul]
    congr 1
    simp [Prod.swap]
  have casesF : (∀ a, central (F a).2) ∨ (∀ a, central (F a).1) := by
    have h := (hF x y).resolve_right hxy
    by_cases hfirst : (F x).1*(F y).1=(F y).1*(F x).1
    · right
      have hsecond : (F x).2*(F y).2≠(F y).2*(F x).2 := fun hs => h (Prod.ext hfirst hs)
      intro a
      exact central_of_two hsecond (congrArg Prod.snd (cross x a)) (congrArg Prod.snd (cross y a))
    · left
      intro a
      exact central_of_two hfirst (congrArg Prod.fst (cross x a)) (congrArg Prod.fst (cross y a))
  have split (a b : Heis ℂ) : g (a,b) = F a * (F b).swap := by
    change g (a,b) = g (a,1)* (g (b,1)).swap
    rw [← comm,← map_mul]
    simp [Prod.swap]
  have bad : central (g (g (x,1))).2 := by
    rcases casesF with h|h
    · rw [show g (x,1) = F x from rfl, split]
      exact central_mul (h _) (maps_center g _ _ (h _) h1).1
    · rw [show g (x,1) = F x from rfl, split]
      exact central_mul (maps_center g _ _ (h _) h1).2 (h _)
  rw [hg] at bad
  exact hx bad

end OMA.P_mo_245079
open OMA.P_mo_245079
open AffineModel

theorem OMA.solution : type_of% @OMA.S_mo_245079.main := by
  refine ⟨?_,?_,?_,?_,diagonal,?_⟩
  · change ConnectedSpace (PrimeSpectrum (Coord ℂ))
    infer_instance
  · rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    change (algebraMap ℂ (Coord ℂ)).Smooth
    rw [RingHom.smooth_algebraMap]
    constructor <;> infer_instance
  · apply IsClosedImmersion.spec_of_surjective
    let f : Coord ℂ →ₐ[ℂ] MvPolynomial (Fin 6 × Fin 6) ℂ := MvPolynomial.aeval (fun i => MvPolynomial.X (coordPositions i))
    have h : matrixPullback.comp f = AlgHom.id ℂ (Coord ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp only [AlgHom.comp_apply, f, MvPolynomial.aeval_X, AlgHom.id_apply, matrixPullback] <;> rfl
    intro p
    exact ⟨f p, congrArg (fun g : Coord ℂ →ₐ[ℂ] Coord ℂ => g p) h⟩
  · intro R _ _ p
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;> rw [matrixPullback, MvPolynomial.aeval_X] <;> change p 0 = 0 <;> exact map_zero p
    · intro i
      fin_cases i <;> rw [matrixPullback, MvPolynomial.aeval_X] <;> change p 1 = 1 <;> exact map_one p
  · rintro ⟨n,A,f,h⟩
    let t := f.points ℂ negRoot
    have hr (i : Fin n) : ∃ v : ℂˣ, v*v=t i := by
      obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (t i : ℂ) zero_lt_two
      have hn : v ≠ 0 := by intro e; simp [e] at hv; exact (Units.ne_zero (t i)) hv.symm
      exact ⟨Units.mk0 v hn, Units.ext (by simpa [pow_two] using hv)⟩
    choose s hs using hr
    have he : s*s=t := funext hs
    apply no_square (A.action ℂ s)
    intro q
    have hh := congrArg (fun g : U ℂ ≃* U ℂ => g q) (h ℂ negRoot)
    rw [← swap_eq q, ← hh]
    change _ = A.action ℂ t q
    rw [← he,map_mul]
    rfl
