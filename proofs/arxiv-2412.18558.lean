import OMAStatements.S_arxiv_2412_18558

-- Problem: arxiv-2412.18558
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2412_18558
noncomputable section
namespace Ribbon

variable {K : Type} [Field K] [CharP K 2]
variable {V E : Type} (r : V × Fin 3 ≃ E × Bool)

variable {a : E → Bool}

def flag (a : E → Bool) (h : E × Bool) (s : Bool) : Face r a := Quot.mk _ (h,s)

lemma turn (h : E × Bool) :
    flag r a h false = flag r a (next r h) true :=
  Quot.sound (Or.inl rfl)

lemma cross (e : E) (s : Bool) :
    flag r a (e,false) s = flag r a (e,true) (if a e then s else !s) :=
  Quot.sound (Or.inr rfl)

def diff (f : Face r a → K) (e : E) :=
  f (flag r a (e,false) false) + f (flag r a (e,false) true)

lemma both (f : Face r a → K) (h : E × Bool) :
    diff r f h.1 = f (flag r a h false) + f (flag r a h true) := by
  rcases h with ⟨e, _|_⟩
  · rfl
  · change diff r f e = _
    unfold diff
    rw [cross, cross r e true]
    cases he : a e <;> simp [he, add_comm]

lemma next_rot (v : V) (i : Fin 3) :
    next r (r (v,i)) = r (v, i + 1) := by simp [next]

lemma prev_rot (v : V) (i : Fin 3) :
    prev r (r (v,i)) = r (v, i - 1) := by simp [prev]

def Balanced (x : E → K) : Prop := ∀ v : V, ∑ i : Fin 3, x (r (v,i)).1 = 0

lemma balance (f : Face r a → K) : Balanced r (diff r f) := by
  intro v
  let g := fun i : Fin 3 => f (flag r a (r (v,i)) true)
  have d (i : Fin 3) : diff r f (r (v,i)).1 = g (i+1) + g i := by
    rw [both, turn, next_rot]
  simp only [Fin.sum_univ_three, d]
  change g 1 + g 0 + (g 2 + g 1) + (g 0 + g 2) = 0
  rw [show ∀ x y z : K, y + x + (z + y) + (x + z) = (x + y + z) + (x + y + z)
    from fun _ _ _ => by ac_rfl, CharTwo.add_self_eq_zero]

lemma constant (hc : IsConnected r) {A : Type} (f : V → A)
    (hf : ∀ e, f (src r (e,false)) = f (src r (e,true))) (u v : V) :
    f u = f v := by
  induction hc u v with
  | refl => rfl
  | tail _ h ih =>
    apply ih.trans
    obtain ⟨e, (⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := h
    · exact hf e
    · exact (hf e).symm

lemma kerBound {I J : Type} [Nonempty I] (L : (I → K) →ₗ[K] (J → K))
    (h : ∀ f, L f = 0 → ∀ i j, f i = f j) :
    Module.finrank K (LinearMap.ker L) ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let ev : LinearMap.ker L →ₗ[K] K := (LinearMap.proj i).comp (LinearMap.ker L).subtype
  have inj : Function.Injective ev := by
    intro f g he
    change f.val i = g.val i at he
    apply Subtype.ext
    funext j
    exact (h f.val f.property j i).trans (he.trans (h g.val g.property i j))
  simpa using LinearMap.finrank_le_finrank_of_injective inj

lemma flat (hc : IsConnected r) (f : Face r a → K) (hf : diff r f = 0) :
    ∀ p q, f p = f q := by
  let g (v : V) := f (flag r a (r (v,0)) true)
  have side (h : E × Bool) : f (flag r a h false) = f (flag r a h true) :=
    CharTwo.add_eq_zero.mp ((both r f h).symm.trans (congrFun hf _))
  have loc (h : E × Bool) (s : Bool) : f (flag r a h s) = g (src r h) := by
    obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
    simp only [src, Equiv.symm_apply_apply]
    have mv (j : Fin 3) :
        f (flag r a (r (v,j+1)) true) = f (flag r a (r (v,j)) true) := by
      rw [← next_rot, ← turn, side]
    have t : f (flag r a (r (v,i)) true) = g v := by
      fin_cases i
      · rfl
      · exact mv 0
      · exact (mv 1).trans (mv 0)
    cases s
    · exact (side _).trans t
    · exact t
  have edge (e : E) : g (src r (e,false)) = g (src r (e,true)) := by
    rw [← loc (e,false) false, cross, loc]
  intro p q
  refine Quot.inductionOn p ?_
  rintro ⟨h,s⟩
  refine Quot.inductionOn q ?_
  rintro ⟨k,t⟩
  exact (loc h s).trans ((constant r hc g edge _ _).trans (loc k t).symm)

def delta (a : E → Bool) : (Face r a → K) →ₗ[K] (E → K) where
  toFun := diff r
  map_add' f g := by ext; simp only [diff, Pi.add_apply]; ac_rfl
  map_smul' c f := by ext; simp [diff, mul_add]

instance [Finite E] (a : E → Bool) : Finite (Face r a) := by
  unfold Face
  infer_instance

instance [Nonempty V] (a : E → Bool) : Nonempty (Face r a) :=
  ⟨flag r a (r (Classical.arbitrary V,0)) false⟩

section Incidence
variable [Fintype V] [Fintype E] [DecidableEq V]
def inc (K : Type) [Field K] : Matrix E V K :=
  Matrix.of fun e v => (if src r (e,false) = v then 1 else 0) +
    (if src r (e,true) = v then 1 else 0)

lemma endpoints (f : V → K) (e : E) : (inc r K).mulVecLin f e =
    f (src r (e,false)) + f (src r (e,true)) := by
  simp [inc, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

lemma stars (x : E → K) (v : V) : (inc r K).transpose.mulVecLin x v =
    ∑ i : Fin 3, x (r (v,i)).1 := by
  let g := fun h : E × Bool => if src r h = v then x h.1 else 0
  calc
    _ = ∑ h, g h := by
      simp [inc, Matrix.mulVec, dotProduct, add_mul, Matrix.vecMul, mul_add, Fintype.sum_prod_type,
        Fintype.sum_bool, g, add_comm]
    _ = _ := by
      rw [← r.sum_comp g, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp [g, src]

-- Euler gives the reverse dimension bound for the inclusion of differences in flows.
lemma integrate [Nonempty V] (hc : IsConnected r) (hp : IsPlanar r)
    (x : E → K) (hx : Balanced r x) :
    ∃ f : Face r (fun _ => false) → K, diff r f = x := by
  classical
  let a : E → Bool := fun _ => false
  letI := Fintype.ofFinite (Face r a)
  let D : (Face r a → K) →ₗ[K] (E → K) := delta r a
  let A := inc r K
  have sub : LinearMap.range D ≤ LinearMap.ker A.transpose.mulVecLin := by
    rintro _ ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext v
    rw [show A = inc r K from rfl, stars]
    exact balance r f v
  have vd := kerBound A.mulVecLin (by
    intro f hf
    apply constant r hc
    intro e
    exact CharTwo.add_eq_zero.mp ((endpoints r f e).symm.trans (congrFun hf e)))
  have fd := kerBound D (flat r hc)
  have vr := A.mulVecLin.finrank_range_add_finrank_ker
  have er := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  have fr := D.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at vr er fr
  have tr := A.rank_transpose
  unfold Matrix.rank at tr
  change Fintype.card V + Nat.card (Face r a) = Fintype.card E + 2 at hp
  rw [Nat.card_eq_fintype_card] at hp
  have exactness := Submodule.eq_of_le_of_finrank_le sub (by omega)
  change x ∈ LinearMap.range D
  rw [exactness, LinearMap.mem_ker]
  funext v
  rw [show A = inc r K from rfl, stars]
  exact hx v

end Incidence

def Flow (K : Type) [Field K] := {x : E → K // Balanced r x ∧ ∀ e, x e ≠ 0}

def toFlow {n : ℕ} (col : Fin n → K) (inj : Function.Injective col)
    (c : FaceColor r a n) : Flow r K :=
  ⟨diff r (col ∘ c.val), balance r _, fun e h =>
    c.property e (inj (CharTwo.add_eq_zero.mp h))⟩

abbrev Plane := FaceColor r (fun _ => false) 4
abbrev States := Σ a : E → Bool, FaceColor r a 3

def planeMap (b : Fin 4 ≃ K) (p : Face r (fun _ => false)) (c : Plane r) :
    K × Flow r K := (b (c.val p), toFlow r b b.injective c)

lemma planeInj (hc : IsConnected r) (b : Fin 4 ≃ K) (p : Face r (fun _ => false)) :
    Function.Injective (planeMap r b p) := by
  intro c d he
  let f := b ∘ c.val
  let g := b ∘ d.val
  have h : f p = g p := congrArg Prod.fst he
  have eq : diff r f = diff r g := congrArg (fun z => z.2.val) he
  have hfg : diff r (f - g) = 0 := by
    change delta r _ (f - g) = 0
    rw [map_sub, sub_eq_zero]
    exact eq
  apply Subtype.ext
  funext q
  apply b.injective
  have t := flat r hc _ hfg q p
  change f q = g q
  simpa [h, sub_eq_zero] using t

lemma planeSurj [Fintype V] [Fintype E] [Nonempty V] (hc : IsConnected r)
    (hp : IsPlanar r) (b : Fin 4 ≃ K) (p : Face r (fun _ => false)) :
    Function.Surjective (planeMap r b p) := by
  classical
  rintro ⟨k,x⟩
  obtain ⟨f,hf⟩ := integrate r hc hp x.val x.property.1
  let g := fun q => f q + (k - f p)
  have dg : diff r g = x.val := by
    rw [← hf]
    funext e
    simp only [diff, g, add_add_add_comm (f _) (k - f p) (f _) (k - f p),
      CharTwo.add_self_eq_zero, add_zero]
  let c : Plane r := ⟨b.symm ∘ g, by
    intro e h
    have t := b.symm.injective h
    apply x.property.2 e
    rw [← dg]
    exact CharTwo.add_eq_zero.mpr t⟩
  refine ⟨c, Prod.ext ?_ (Subtype.ext ?_)⟩
  · change b (b.symm (g p)) = k
    simp [g]
  · change diff r (b ∘ b.symm ∘ g) = x.val
    simpa [Function.comp_def] using dg

variable [Finite K] (size : Nat.card K = 4)
def four : Fin 4 ≃ K := (Finite.equivFinOfCardEq size).symm

def three : Fin 3 ≃ { x : K // x ≠ 0 } := by
  classical
  letI := Fintype.ofFinite K
  apply Equiv.symm
  apply Fintype.equivFinOfCardEq
  have h := size
  rw [Nat.card_eq_fintype_card] at h
  rw [Fintype.card_subtype_compl (fun x : K => x = 0)]
  simp [h]

include size in
lemma cover (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : a + b = c := by
  obtain ⟨i, hi⟩ := (three size).surjective ⟨a, ha⟩
  obtain ⟨j, hj⟩ := (three size).surjective ⟨b, hb⟩
  obtain ⟨k, hk⟩ := (three size).surjective ⟨c, hc⟩
  obtain ⟨l, hl⟩ := (three size).surjective ⟨a + b, mt CharTwo.add_eq_zero.mp hab⟩
  have t : ∀ i j k l : Fin 3, i = j ∨ j = k ∨ k = i ∨ l = i ∨ l = j ∨ l = k := by decide
  have t1 : a + b ≠ a := by simpa
  have t2 : a + b ≠ b := by simpa
  have eq {x y : {z : K // z ≠ 0}} {u v : Fin 3}
      (h : u = v) (hx : three size u = x) (hy : three size v = y) : x.val = y.val :=
    congrArg Subtype.val (hx.symm.trans ((congrArg (three size) h).trans hy))
  rcases t i j k l with h|h|h|h|h|h
  · exact (hab (eq h hi hj)).elim
  · exact (hbc (eq h hj hk)).elim
  · exact (hca (eq h hk hi)).elim
  · exact (t1 (eq h hl hi)).elim
  · exact (t2 (eq h hl hj)).elim
  · exact eq h hl hk

lemma nxnx (h : E × Bool) : next r (next r h) = prev r h := by
  obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
  rw [next_rot, next_rot, prev_rot, show i+1+1 = i-1 by fin_cases i <;> rfl]

lemma pnx (h : E × Bool) : prev r (next r h) = h := by
  obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
  rw [next_rot, prev_rot, add_sub_cancel_right]

lemma nxp (h : E × Bool) : next r (prev r h) = h := by
  obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
  rw [prev_rot, next_rot, sub_add_cancel]

-- At a corner use the flow on the third edge of the vertex.
def tag (x : Flow r K) (h : E × Bool) (s : Bool) : K :=
  x.val (if s then next r h else prev r h).1

lemma tag_ne (x : Flow r K) (h : E × Bool) (s : Bool) : tag r x h s ≠ 0 :=
  x.property.2 _

lemma tag_sum (x : Flow r K) (h : E × Bool) :
    tag r x h false + tag r x h true = x.val h.1 := by
  obtain ⟨⟨v,i⟩,rfl⟩ := r.surjective h
  apply CharTwo.add_eq_zero.mp
  have t := x.property.1 v
  rw [Fin.sum_univ_three] at t
  simp only [tag, Bool.false_eq_true, ↓reduceIte, prev_rot, next_rot]
  refine Eq.trans ?_ t
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceSub] <;> ac_rfl

lemma tag_sep (x : Flow r K) (h : E × Bool) : tag r x h false ≠ tag r x h true :=
  fun e => x.property.2 h.1 ((tag_sum r x h).symm.trans (CharTwo.add_eq_zero.mpr e))

def ink (i : Fin 3) : K := (three size i).val

def stateMap (c : States r) : Flow r K :=
  toFlow r (ink size) (fun _ _ h => (three size).injective (Subtype.ext h)) c.2

lemma recover (c : FaceColor r a 3) (h : E × Bool) (s : Bool) :
    tag r (stateMap r size ⟨a,c⟩) h s = ink size (c.val (flag r a h s)) := by
  let f := ink size ∘ c.val
  have nz (q) : f q ≠ 0 := (three size (c.val q)).property
  have sep (k : E × Bool) : f (flag r a k false) ≠ f (flag r a k true) := by
    intro he
    apply (stateMap r size ⟨a,c⟩).property.2 k.1
    change diff r f k.1 = 0
    rw [both, CharTwo.add_eq_zero]
    exact he
  have aux (k : E × Bool) :
      diff r f (next r k).1 = f (flag r a k true) := by
    rw [both]
    apply cover size _ _ _ (nz _) (nz _) (nz _) (sep _)
    · rw [← turn]
      exact sep k
    · rw [turn r (next r k), nxnx, ← show flag r a (prev r k) false =
          flag r a k true from (turn r (prev r k)).trans (by rw [nxp])]
      exact sep _
  cases s
  · change diff r f (prev r h).1 = f (flag r a h false)
    rw [turn, ← nxnx, aux]
  · exact aux h

def Aligned (x : Flow r K) (a : E → Bool) : Prop :=
  ∀ e s, tag r x (e,false) s = tag r x (e,true) (if a e then s else !s)

lemma aligned_state (c : FaceColor r a 3) :
    Aligned r (stateMap r size ⟨a,c⟩) a := by
  intro e s
  rw [recover, recover, cross]

lemma unique_state (x : Flow r K) {b : E → Bool} (ha : Aligned r x a)
    (hb : Aligned r x b) : a = b := by
  funext e
  have t := (ha e false).symm.trans (hb e false)
  cases h : a e <;> cases k : b e <;> simp [h,k] at t ⊢
  · exact tag_sep r x (e,true) t.symm
  · exact tag_sep r x (e,true) t

lemma stateInj : Function.Injective (stateMap r size) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ he
  have hb := aligned_state r size d
  rw [← he] at hb
  have e := unique_state r _ (aligned_state r size c) hb
  subst b
  have ecd : c = d := by
    apply Subtype.ext
    funext q
    refine Quot.inductionOn q ?_
    rintro ⟨h,s⟩
    apply (three size).injective
    apply Subtype.ext
    change ink size (c.val (flag r a h s)) = ink size (d.val (flag r a h s))
    rw [← recover, ← recover, he]
  rw [ecd]

include size in
lemma matchPairs {u v w z : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hne : w ≠ z) (he : u + v = w + z) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  by_cases huw : u = w
  · exact Or.inl ⟨huw, add_left_cancel (huw ▸ he : w + v = w + z)⟩
  by_cases huz : u = z
  · rw [huz, add_comm w z] at he
    exact Or.inr ⟨huz, add_left_cancel he⟩
  have h := cover size w z u hw hz hu hne (Ne.symm huz) huw
  rw [h, add_eq_left] at he
  exact (hv he).elim

include size in
lemma choose_state (x : Flow r K) : ∃ a, Aligned r x a := by
  have ex (e : E) : ∃ b : Bool, ∀ s : Bool,
      tag r x (e,false) s = tag r x (e,true) (if b then s else !s) := by
    have t := (tag_sum r x (e,false)).trans (tag_sum r x (e,true)).symm
    rcases matchPairs size (tag_ne r x _ _) (tag_ne r x _ _) (tag_ne r x _ _)
        (tag_ne r x _ _) (tag_sep r x _) t with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨true, fun s => by cases s <;> assumption⟩
    · exact ⟨false, fun s => by cases s <;> assumption⟩
  choose a ha using ex
  exact ⟨a,ha⟩

lemma respects (x : Flow r K) (ha : Aligned r x a) (p q)
    (h : faceRel r a p q) : tag r x p.1 p.2 = tag r x q.1 q.2 := by
  rcases h with rfl|rfl
  · rcases p with ⟨k,_|_⟩
    · simp [corner, tag, nxnx]
    · have t : prev r (prev r k) = next r k := (nxnx r (prev r k)).symm.trans (by rw [nxp])
      simp [corner, tag, t]
  · rcases p with ⟨⟨e,_|_⟩,s⟩
    · exact ha e s
    · have t := ha e (if a e then s else !s)
      cases h : a e <;> simp [edgeStep,h] at t ⊢ <;> exact t.symm

lemma stateSurj : Function.Surjective (stateMap r size) := by
  intro x
  obtain ⟨a,ha⟩ := choose_state r size x
  let u : Face r a → K :=
    Quot.lift (fun p => tag r x p.1 p.2) (respects r x ha)
  have un (q : Face r a) : u q ≠ 0 := by
    refine Quot.inductionOn q ?_
    exact fun p => tag_ne r x p.1 p.2
  let f (q : Face r a) := (three size).symm ⟨u q, un q⟩
  have fu (q) : ink size (f q) = u q := by simp [ink, f]
  let c : FaceColor r a 3 := ⟨f, by
    intro e h
    apply tag_sep r x (e,false)
    change u (flag r a (e,false) false) = u (flag r a (e,false) true)
    rw [← fu, ← fu]
    exact congrArg _ h⟩
  refine ⟨⟨a,c⟩, Subtype.ext ?_⟩
  funext e
  change diff r (ink size ∘ f) e = x.val e
  simp only [diff, Function.comp_apply, fu]
  exact tag_sum r x (e,false)

lemma fiberCard {A B C : Type} (e : A ≃ B × C) (c : C) :
    Nat.card {x : A // (e x).2 = c} = Nat.card B := by
  apply Nat.card_congr
  exact {
    toFun := fun x => (e x.val).1
    invFun := fun b => ⟨e.symm (b,c), by simp⟩
    left_inv := fun x => Subtype.ext (e.injective (by
      rw [e.apply_symm_apply]
      exact Prod.ext rfl x.property.symm))
    right_inv := fun b => by simp }

-- Both sides record the same flow, with one free base face color on the plane.
include size in
lemma correspondence [Fintype V] [Fintype E] [Nonempty V]
    (hc : IsConnected r) (hp : IsPlanar r) :
    Nonempty (Plane r ≃ K × States r) := by
  let p := Classical.arbitrary (Face r (fun _ => false))
  let f := Equiv.ofBijective (planeMap r (four size) p)
    ⟨planeInj r hc _ _, planeSurj r hc hp _ _⟩
  let g := Equiv.ofBijective (stateMap r size) ⟨stateInj r size, stateSurj r size⟩
  exact ⟨f.trans (Equiv.prodCongr (Equiv.refl _) g.symm)⟩

end Ribbon

open Ribbon

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_18558.main := by
  intro V E _ _ _ _ r hc hp
  have h : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨e⟩ := correspondence r h hc hp
  haveI (a : E → Bool) : Finite (FaceColor r a 3) := by
    unfold FaceColor
    infer_instance
  constructor
  · rw [Nat.card_congr e, Nat.card_prod, h, Nat.card_sigma]
  · exact ⟨fun x => (e x).2, fun p => (fiberCard e p).trans h⟩
