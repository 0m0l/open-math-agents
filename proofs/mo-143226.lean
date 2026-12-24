import OMAStatements.S_mo_143226
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_143226

namespace OMA.P_mo_143226

instance (G : AbGrp) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero a := (G.add_comm a G.zero).trans (G.zero_add a)
  neg_add_cancel := G.add_left_neg
  nsmul := @nsmulRec G.carrier ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec G.carrier ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩
    (@nsmulRec G.carrier ⟨G.zero⟩ ⟨G.add⟩)

theorem addG (G : AbGrp) (a b : G.carrier) : G.add a b = a + b := rfl
theorem negG (G : AbGrp) (a : G.carrier) : G.neg a = -a := rfl
theorem zeroG (G : AbGrp) : G.zero = (0 : G.carrier) := rfl

theorem mapZero {G H : AbGrp} (f : G.carrier → H.carrier)
    (h : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f G.zero = H.zero := by
  have e := h G.zero G.zero
  rw [G.zero_add] at e
  rw [zeroG, zeroG]
  rw [addG, zeroG] at e
  exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [add_zero, ← e])

theorem mapNeg {G H : AbGrp} (f : G.carrier → H.carrier)
    (h : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (a : G.carrier) :
    f (G.neg a) = H.neg (f a) := by
  have e := h (G.neg a) a
  rw [G.add_left_neg, mapZero f h, addG, zeroG] at e
  rw [negG]
  exact eq_neg_of_add_eq_zero_left e.symm

theorem zeroL {G H K : AbGrp} (m : G.carrier → H.carrier → K.carrier)
    (h : ∀ a b c, m (G.add a b) c = K.add (m a c) (m b c)) (c : H.carrier) :
    m G.zero c = K.zero := mapZero (fun a => m a c) (fun a b => h a b c)

theorem zeroR {G H K : AbGrp} (m : G.carrier → H.carrier → K.carrier)
    (h : ∀ a b c, m a (H.add b c) = K.add (m a b) (m a c)) (a : G.carrier) :
    m a H.zero = K.zero := mapZero (m a) (h a)

theorem negL {G H K : AbGrp} (m : G.carrier → H.carrier → K.carrier)
    (h : ∀ a b c, m (G.add a b) c = K.add (m a c) (m b c)) (a : G.carrier) (c : H.carrier) :
    m (G.neg a) c = K.neg (m a c) := mapNeg (fun b => m b c) (fun b d => h b d c) a

theorem negR {G H K : AbGrp} (m : G.carrier → H.carrier → K.carrier)
    (h : ∀ a b c, m a (H.add b c) = K.add (m a b) (m a c)) (a : G.carrier) (b : H.carrier) :
    m a (H.neg b) = K.neg (m a b) := mapNeg (m a) (h a) b

theorem morEq {A B : CurvedDGA} {f g : CurvedMor A B}
    (h₀ : f.f₀ = g.f₀) (h₁ : f.f₁ = g.f₁) (hc : f.c = g.c) : f = g := by
  cases f
  cases g
  cases h₀
  cases h₁
  cases hc
  rfl

def ident (A : CurvedDGA) : CurvedMor A A := by
  refine ⟨id, id, A.A₁.zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try intros <;> try rfl
  all_goals
    simp only [id, AbGrp.sub, zeroL _ A.mul₁₀_add_l, zeroR _ A.mul₀₁_add_r,
      zeroL _ A.mul₁₁_add_l, zeroR _ A.mul₁₁_add_r, mapZero _ A.d₁_add] <;>
    simp only [addG, negG, zeroG, add_zero, zero_add, neg_zero]

def comp {A B C : CurvedDGA} (g : CurvedMor B C) (f : CurvedMor A B) : CurvedMor A C := by
  refine ⟨g.f₀ ∘ f.f₀, g.f₁ ∘ f.f₁, C.A₁.add g.c (g.f₁ f.c), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    simp only [Function.comp_apply, f.f₀_add, f.f₁_add, f.map_mul₀₀, f.map_mul₀₁,
      f.map_mul₁₀, f.map_mul₁₁, f.compat_d₀, f.compat_d₁, f.compat_m₀,
      AbGrp.sub, g.f₀_add, g.f₁_add, mapNeg _ g.f₁_add, g.map_mul₀₀, g.map_mul₀₁,
      g.map_mul₁₀, g.map_mul₁₁, g.compat_d₀, g.compat_d₁, g.compat_m₀,
      C.d₁_add, C.mul₀₁_add_r, C.mul₁₀_add_l, C.mul₁₁_add_l, C.mul₁₁_add_r] <;>
      simp only [addG, negG, zeroG] <;> abel

theorem iso {A B : CurvedDGA} (f : CurvedMor A B) :
    IsCurvedIso f (ident A) (ident B) comp comp ↔
      (∃ g₀ : B.A₀.carrier → A.A₀.carrier, (∀ a, g₀ (f.f₀ a) = a) ∧ (∀ b, f.f₀ (g₀ b) = b)) ∧
      (∃ g₁ : B.A₁.carrier → A.A₁.carrier, (∀ x, g₁ (f.f₁ x) = x) ∧ (∀ y, f.f₁ (g₁ y) = y)) := by
  constructor
  · rintro ⟨g, l, r⟩
    exact ⟨⟨g.f₀, fun a => congrArg (fun k => k.f₀ a) l, fun b => congrArg (fun k => k.f₀ b) r⟩,
      ⟨g.f₁, fun a => congrArg (fun k => k.f₁ a) l, fun b => congrArg (fun k => k.f₁ b) r⟩⟩
  · rintro ⟨⟨g₀, l₀, r₀⟩, ⟨g₁, l₁, r₁⟩⟩
    have inj₀ : Function.Injective f.f₀ := Function.LeftInverse.injective l₀
    have inj₁ : Function.Injective f.f₁ := Function.LeftInverse.injective l₁
    have ime : f.f₁ (A.A₁.neg (g₁ f.c)) = B.A₁.neg f.c := by rw [mapNeg _ f.f₁_add, r₁]
    let g : CurvedMor B A := by
      refine ⟨g₀, g₁, A.A₁.neg (g₁ f.c), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intros
        first | apply inj₀ | apply inj₁
        simp only [r₀, r₁, f.f₀_add, f.f₁_add, f.map_mul₀₀, f.map_mul₀₁,
          f.map_mul₁₀, f.map_mul₁₁, f.compat_d₀, f.compat_d₁, f.compat_m₀, ime,
          AbGrp.sub, mapNeg _ f.f₁_add, mapNeg _ B.d₁_add,
          negL _ B.mul₁₀_add_l, negR _ B.mul₀₁_add_r,
          negL _ B.mul₁₁_add_l, negR _ B.mul₁₁_add_r] <;>
          simp only [addG, negG, zeroG] <;> abel
    refine ⟨g, morEq (funext l₀) (funext l₁) ?_, morEq (funext r₀) (funext r₁) ?_⟩
    · exact A.A₁.add_left_neg _
    · change B.A₁.add f.c (f.f₁ (A.A₁.neg (g₁ f.c))) = B.A₁.zero
      rw [ime, B.A₁.add_comm, B.A₁.add_left_neg]

def twist (A : CurvedDGA) (c : A.A₁.carrier) : CurvedDGA := by
  refine { A with
    m₀ := A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)
    d₀ := fun a => A.A₁.add (A.d₀ a) (A.A₁.sub (A.mul₁₀ c a) (A.mul₀₁ a c))
    d₁ := fun x => A.A₀.add (A.d₁ x) (A.A₀.add (A.mul₁₁ c x) (A.mul₁₁ x c))
    d₀_add := ?_, d₁_add := ?_, bianchi := ?_, sq₀ := ?_, sq₁ := ?_
    leib₀₀ := ?_, leib₀₁ := ?_, leib₁₀ := ?_, leib₁₁ := ?_ }
  all_goals
    intros
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, A.bianchi, A.sq₀, A.sq₁,
      A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁, A.mul₀₀_add_l, A.mul₀₀_add_r,
      A.mul₀₁_add_l, A.mul₀₁_add_r, A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      mapNeg _ A.d₀_add, mapNeg _ A.d₁_add, zeroR _ A.mul₀₁_add_r,
      negR _ A.mul₁₁_add_r, negL _ A.mul₁₁_add_l, negR _ A.mul₁₀_add_r, negL _ A.mul₀₁_add_l,
      negL _ A.mul₁₀_add_l, negR _ A.mul₀₁_add_r] <;>
    simp only [A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁,
      A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀, A.assoc₁₁₁, addG, negG, zeroG] <;> abel

def twistMor (A : CurvedDGA) (c : A.A₁.carrier) : CurvedMor (twist A c) A :=
  ⟨id, id, c, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

def onHH {A B : CurvedDGA} (f : CurvedMor A B) (g : CurvedMor B A) (r : comp f g = ident B)
    (x : CurvedHH0 A) : CurvedHH0 B := by
  have r₀ (b) : f.f₀ (g.f₀ b) = b := congrArg (fun k => k.f₀ b) r
  have r₁ (y) : f.f₁ (g.f₁ y) = y := congrArg (fun k => k.f₁ y) r
  refine ⟨f.f₀ x.val, ?_, fun b => ?_, fun y => ?_⟩
  · have e := f.compat_d₀ x.val
    rw [x.property.1, mapZero _ f.f₁_add, ← r₁ f.c, ← f.map_mul₁₀, ← f.map_mul₀₁,
      x.property.2.2] at e
    simpa only [AbGrp.sub, addG, negG, zeroG, add_neg_cancel, add_zero] using e.symm
  · rw [← r₀ b, ← f.map_mul₀₀, ← f.map_mul₀₀, x.property.2.1]
  · rw [← r₁ y, ← f.map_mul₀₁, ← f.map_mul₁₀, x.property.2.2]

abbrev ints : AbGrp := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩

def cliff : CurvedDGA := by
  refine ⟨ints, ints, (0 : ℤ), fun _ => (0 : ℤ), fun _ => (0 : ℤ),
    Int.mul, Int.mul, Int.mul, Int.mul,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    simp [ints, AbGrp.sub, add_mul, mul_add, mul_assoc]

end OMA.P_mo_143226

open OMA.P_mo_143226

theorem OMA.solution : type_of% @OMA.S_mo_143226.main := by
  refine ⟨ident, @comp, ?_, ?_, fun _ _ f => iso f, ?_, ?_, ?_⟩
  · intro A B f
    constructor <;> refine morEq rfl rfl ?_
    · exact B.A₁.zero_add f.c
    · change B.A₁.add f.c (f.f₁ A.A₁.zero) = f.c
      rw [mapZero _ f.f₁_add, addG, zeroG, add_zero]
  · intro A B C D h g f
    refine morEq rfl rfl ?_
    change D.A₁.add (D.A₁.add h.c (h.f₁ g.c)) (h.f₁ (g.f₁ f.c)) =
      D.A₁.add h.c (h.f₁ (C.A₁.add g.c (g.f₁ f.c)))
    rw [h.f₁_add, D.A₁.add_assoc]
  · intro A c
    exact ⟨twist A c, twistMor A c, (iso _).2 ⟨⟨id, fun _ => rfl, fun _ => rfl⟩,
      ⟨id, fun _ => rfl, fun _ => rfl⟩⟩, rfl, rfl⟩
  · rintro A B f ⟨g, l, r⟩
    exact ⟨onHH f g r, onHH g f l, fun x => Subtype.ext (congrArg (fun k => k.f₀ x.val) l),
      fun y => Subtype.ext (congrArg (fun k => k.f₀ y.val) r)⟩
  · let f := twistMor cliff (1 : ℤ)
    have h := (iso f).2 ⟨⟨id, fun _ => rfl, fun _ => rfl⟩,
      ⟨id, fun _ => rfl, fun _ => rfl⟩⟩
    obtain ⟨g, l, r⟩ := h
    refine ⟨cliff, twist cliff (1 : ℤ), g, ⟨f, r, l⟩, rfl, ?_⟩
    change (0 + 0 + 1 * 1 : ℤ) ≠ 0
    decide
