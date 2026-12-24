import OMAStatements.S_mo_361646

/-! ## Two exact sequences on the disk

Use the same incidence argument over the rationals for changing a
matching and over the field of three elements for finding a state.
The rank argument adapts the sphere calculation for MO 375807 to
interior vertex equations, with free boundary values.
-/

namespace Web361
open OMA.S_mo_361646 Finset Module Matrix Equiv
open scoped Classical
noncomputable section

variable {E B W F : Type} (G : Web E B W F) (K : Type) [Field K]

def incidence : Matrix (B ⊕ W) E K := Matrix.of fun v e =>
  if v ∈ G.rim then 0 else if touch G v e then 1 else 0

def gradient : Matrix E F K := Matrix.of fun e f =>
  (if G.plus e = f then 1 else 0) - (if G.minus e = f then 1 else 0)

def masked (x : B ⊕ W → K) (v : B ⊕ W) := if v ∈ G.rim then 0 else x v



lemma prim_eval [Fintype B] [Fintype W] (x : B ⊕ W → K) (e : E) :
    (incidence G K)ᵀ.mulVecLin x e =
      masked G K x (.inl (G.black e)) + masked G K x (.inr (G.white e)) := by
  change ∑ v, incidence G K v e * x v = _
  have a (v : B ⊕ W) : incidence G K v e * x v =
      (if Sum.inl (G.black e) = v then masked G K x v else 0) +
      (if Sum.inr (G.white e) = v then masked G K x v else 0) := by
    rcases v with b|w <;> simp [incidence,touch,masked] <;>
      split_ifs <;> simp_all
  simp [a,sum_add_distrib]

lemma grad_eval [Fintype F] (x : F → K) (e : E) :
    (gradient G K).mulVecLin x e = x (G.plus e) - x (G.minus e) := by
  simp [gradient,mulVec,dotProduct,sub_mul,ite_mul,sum_sub_distrib]

variable {G K}

lemma in_ker [Fintype E] (x : E → K) :
    x ∈ LinearMap.ker (incidence G K).mulVecLin ↔
      ∀ v ∉ G.rim, ∑ e ∈ univ.filter (touch G v), x e = 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro h v hv
    simpa [incidence,mulVec,dotProduct,hv,ite_mul,sum_filter] using h v
  · intro h v
    by_cases hv : v ∈ G.rim
    · simp [incidence,mulVec,dotProduct,hv]
    · simpa [incidence,mulVec,dotProduct,hv,ite_mul,sum_filter] using h v hv

variable [Fintype E] [Fintype B] [Fintype W] [Fintype F]

lemma rotate_sum {A : Type} [AddCommMonoid A] (s : Disk G)
    (x : F → A) (v) (hv : v ∉ G.rim) :
    (∑ e ∈ univ.filter (touch G v), x (G.plus e)) =
    ∑ e ∈ univ.filter (touch G v), x (G.minus e) := by
  have t := Equiv.sum_comp (G.turn v) (fun e => if touch G v e then x (G.minus e) else 0)
  simp only [sum_filter]
  refine Eq.trans ?_ t
  apply sum_congr rfl
  intro e he
  rw [(s.rotation _ hv e).1]
  split_ifs with h
  · rw [(s.rotation _ hv e).2 h]
  · rfl

lemma prim_ker (s : Disk G) :
    finrank K (LinearMap.ker (incidence G K)ᵀ.mulVecLin) ≤ G.rim.card := by
  let r : LinearMap.ker (incidence G K)ᵀ.mulVecLin →ₗ[K] (↥G.rim → K) :=
    { toFun x v := x.val v.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have t : Function.Injective r := by
    intro x y eq
    apply Subtype.ext
    funext v
    by_contra ne
    let S := univ.filter fun w => x.val w ≠ y.val w
    have mm (v : B ⊕ W) : v ∈ S ↔ masked G K x.val v ≠ masked G K y.val v := by
      by_cases hv : v ∈ G.rim
      · have z : x.val v = y.val v := congrFun eq ⟨v,hv⟩
        simp [S,masked,hv,z]
      · simp [S,masked,hv]
    have h (e : E) : Sum.inl (G.black e) ∈ S ↔ Sum.inr (G.white e) ∈ S := by
      have u := congrFun (LinearMap.mem_ker.mp x.property) e
      have w := congrFun (LinearMap.mem_ker.mp y.property) e
      rw [prim_eval,Pi.zero_apply,add_eq_zero_iff_eq_neg] at u w
      rw [mm,mm,u,w,ne_eq,neg_inj]
    obtain ⟨z,hz,k⟩ := s.components S ⟨v,mem_filter.mpr ⟨mem_univ _,ne⟩⟩ h
    exact (mem_filter.mp hz).2 (congrFun eq ⟨z,k⟩)
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective t

lemma gradient_ker (s : Disk G) :
    finrank K (LinearMap.ker (gradient G K).mulVecLin) ≤ 1 := by
  let r : LinearMap.ker (gradient G K).mulVecLin →ₗ[K] K :=
    { toFun x := x.val G.anchor
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have t : Function.Injective r := by
    intro x y eq
    apply Subtype.ext
    funext v
    by_contra ne
    let S := univ.filter fun w => x.val w ≠ y.val w
    have h : S ≠ univ := by
      intro e
      exact (mem_filter.mp (show G.anchor ∈ S from e.symm ▸ mem_univ _)).2 eq
    obtain ⟨e,k⟩ := s.dual S ⟨v,mem_filter.mpr ⟨mem_univ _,ne⟩⟩ h
    have u := congrFun (LinearMap.mem_ker.mp x.property) e
    have w := congrFun (LinearMap.mem_ker.mp y.property) e
    rw [grad_eval,Pi.zero_apply,sub_eq_zero] at u w
    simp [S,u,w] at k
  simpa using LinearMap.finrank_le_finrank_of_injective t

lemma exact_faces (s : Disk G) :
    LinearMap.range (gradient G K).mulVecLin = LinearMap.ker (incidence G K).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    apply (in_ker _).2
    intro v hv
    simp only [grad_eval,sum_sub_distrib,rotate_sum s x v hv,sub_self]
  · have a := (incidence G K).mulVecLin.finrank_range_add_finrank_ker
    have d := (incidence G K)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have g := (gradient G K).mulVecLin.finrank_range_add_finrank_ker
    have e := (incidence G K).rank_transpose
    unfold Matrix.rank at e
    rw [finrank_pi] at a d g
    have v := prim_ker (K := K) s
    have w := gradient_ker (K := K) s
    have t := s.euler
    omega

lemma potential (s : Disk G) (x : E → K)
    (hx : ∀ v ∉ G.rim, ∑ e ∈ univ.filter (touch G v), x e = 0) :
    ∃ p : F → K, ∀ e, p (G.plus e) - p (G.minus e) = x e := by
  have h := (in_ker (G := G) x).2 hx
  rw [← exact_faces s] at h
  obtain ⟨p,rfl⟩ := h
  exact ⟨p,fun e => (grad_eval _ _ _ e).symm⟩

end
end Web361

/-! ## Every face is alternating in a simultaneous three-index state -/

namespace Web361
open OMA.S_mo_361646 Finset Equiv
open scoped Classical
noncomputable section

variable {E B W F : Type} {G : Web E B W F}

def delta (f u : F) : ℤ := if u = f then 1 else 0

def rise (G : Web E B W F) (f : F) (x : E → ℤ) (e : E) :=
  x e + (delta f (G.plus e) - delta f (G.minus e))

def Dimer [Fintype E] (G : Web E B W F) (x : E → ℤ) :=
  (∀ e, x e = 0 ∨ x e = 1) ∧
  ∀ v ∉ G.rim, ∑ e ∈ univ.filter (touch G v), x e = 1

variable [Fintype E] [Fintype B] [Fintype W] [Fintype F]

omit [Fintype B] [Fintype W] [Fintype F] in
lemma as_dimer {c : E → ZMod 3} (hc : State G c) : Dimer G (mark c 0) := by
  refine ⟨fun e => ?_,fun v hv => hc _ hv _⟩
  unfold mark
  split <;> simp

lemma levels (s : Disk G) (f : F) :
    ∃ p : F → ZMod 3, p f = 0 ∧ ∀ e, p (G.plus e) - p (G.minus e) = 1 := by
  obtain ⟨a,ha⟩ := potential s (fun _ => (1 : ZMod 3)) (by
    intro v hv
    simp [s.valence,hv]
    decide)
  exact ⟨fun u => a u - a f,sub_self _,fun e => by simpa using ha e⟩

lemma different (s : Disk G) (e : E) : G.plus e ≠ G.minus e := by
  obtain ⟨p,_,hp⟩ := levels s G.anchor
  intro t
  simpa [t] using hp e

lemma colored (s : Disk G) (p : F → ZMod 3)
    (h : ∀ e, p (G.plus e) - p (G.minus e) = 1) :
    State G (fun e => p (G.plus e)) := by
  intro v hv
  let a := univ.filter (touch G v)
  let k (i : ZMod 3) := ∑ e ∈ a, mark (fun e => p (G.plus e)) i e
  have rep (i : ZMod 3) : k i = k (i+1) := by
    have r := rotate_sum s (fun u => mark p i u) v hv
    refine r.trans ?_
    apply sum_congr rfl
    intro e _
    have u : p (G.plus e) = p (G.minus e) + 1 := by rw [add_comm,← sub_eq_iff_eq_add,h]
    simp [mark,u]
  have three : k 0 + k 1 + k 2 = 3 := by
    unfold k
    rw [← sum_add_distrib,← sum_add_distrib]
    have t (x : ZMod 3) :
        (if x = 0 then (1 : ℤ) else 0) + (if x = 1 then 1 else 0) +
          (if x = 2 then 1 else 0) = 1 := by revert x; decide
    simp only [mark,t]
    simp [a,s.valence,hv]
  have r0 : k 0 = k 1 := by simpa using rep 0
  have r1 : k 1 = k 2 := by convert rep 1 using 2; decide
  intro i
  change k i = 1
  rcases (show ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> omega

lemma rise_sum (s : Disk G) (f : F) (x : E → ℤ) (v) (hv : v ∉ G.rim) :
    ∑ e ∈ univ.filter (touch G v), rise G f x e =
      ∑ e ∈ univ.filter (touch G v), x e := by
  simp only [rise,sum_add_distrib,sum_sub_distrib,rotate_sum s (delta f) v hv,sub_self,add_zero]

lemma rise_boundary (s : Disk G) {f} (hf : f ∉ G.frame)
    (x : E → ℤ) (e) (he : boundary G e) : rise G f x e = x e := by
  have a := s.ends _ he
  have l : G.plus e ≠ f := by rintro rfl; exact hf a.1
  have r : G.minus e ≠ f := by rintro rfl; exact hf a.2
  simp [rise,delta,l,r]

lemma alternating (s : Disk G) (f : F) :
    ∃ c d, State G c ∧ State G d ∧ mark c 0 = rise G f (mark d 0) := by
  obtain ⟨p,z,hp⟩ := levels s f
  let c (e : E) := p (G.plus e)
  let d (e : E) := if G.plus e = f then (1 : ZMod 3) else
                    if G.minus e = f then 0 else c e
  have hc : State G c := colored s p hp
  have change' (e : E) (i : ZMod 3) :
      mark d i e = mark c i e +
        ((if (1 : ZMod 3) = i then (1 : ℤ) else 0) - (if (0 : ZMod 3) = i then 1 else 0)) *
        (delta f (G.plus e) - delta f (G.minus e)) := by
    have a := hp e
    by_cases l : G.plus e = f
    · have r : G.minus e ≠ f := fun r => different s e (l.trans r.symm)
      simp [d,c,mark,delta,l,r,z]
    by_cases r : G.minus e = f
    · have u : p (G.plus e) = 1 := by simpa [r,z] using a
      simp [d,c,mark,delta,l,r,u]
    simp [d,mark,delta,l,r]
  refine ⟨c,d,hc,?_,?_⟩
  · intro v hv i
    simp only [change',sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,
      rotate_sum s (delta f) v hv,sub_self,mul_zero,add_zero,hc v hv i]
  · funext e
    rw [rise,change']
    simp
    ring

end
end Web361

/-! ## Relative transport and the black corners of a face -/

namespace Web361
open OMA.S_mo_361646 Finset Equiv
open scoped Classical
noncomputable section

variable {E B W F : Type} {G : Web E B W F} {x y z : E → ℤ} {p q : Perm B}

lemma stay (G : Web E B W F) (x : E → ℤ) : Transport G x x 1 :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => rfl⟩

lemma follow (h : Transport G x y p) (k : Transport G y z q) :
    Transport G x z (q * p) := by
  refine ⟨fun b w => (h.1 b w).trans (k.1 _ w),?_⟩
  intro b hb
  have a := h.2 b hb
  have d := k.2 (p b) (fun w l => hb w ((h.1 b w).2 l))
  exact d.trans a

lemma reverse (h : Transport G x y p) : Transport G y x p⁻¹ := by
  constructor
  · intro b w
    simpa using (h.1 (p⁻¹ b) w).symm
  · intro b hb
    have d := h.2 (p⁻¹ b) (fun w l => hb w (by simpa using (h.1 _ _).1 l))
    simpa using d.symm

variable [Fintype E] [Fintype B] [Fintype W] [Fintype F]

lemma unique_edge (s : Disk G) (hx : Dimer G x) {e e' v}
    (u : x e = 1) (w : x e' = 1) (a : touch G v e) (b : touch G v e') : e = e' := by
  let S := univ.filter (touch G v)
  have i : e ∈ S := mem_filter.mpr ⟨mem_univ _,a⟩
  have j : e' ∈ S := mem_filter.mpr ⟨mem_univ _,b⟩
  by_cases hv : v ∈ G.rim
  · have k : S.card = 1 := by simp [S,s.valence,hv]
    obtain ⟨z,hz⟩ := card_eq_one.mp k
    simp [hz] at i j
    exact i.trans j.symm
  by_contra ne
  have t : ({e,e'} : Finset E) ⊆ S := by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨i,j⟩
  have low := sum_le_sum_of_subset_of_nonneg (f := x) t
    (fun k _ _ => by have := hx.1 k; omega)
  have one : ∑ k ∈ S, x k = 1 := hx.2 _ hv
  rw [one] at low
  simp [ne,u,w] at low

lemma link_iff (s : Disk G) (hx : Dimer G x) {e} (h : x e = 1) (w) :
    link G x (G.black e) w ↔ w = G.white e := by
  constructor
  · rintro ⟨d,hd,bd,wd⟩
    have t := unique_edge s hx hd h (v := Sum.inl (G.black e))
      (Or.inl (congrArg Sum.inl bd)) (Or.inl rfl)
    exact wd.symm.trans (congrArg _ t)
  · rintro rfl
    exact ⟨e,h,rfl,rfl⟩

lemma port_unique (s : Disk G) (hy : Dimer G y)
    (h : Transport G x y p) (k : Transport G x y q) : p = q := by
  ext b
  by_cases hb : ∀ w, ¬ link G x b w
  · rw [h.2 b hb,k.2 b hb]
  push Not at hb
  obtain ⟨w,hw⟩ := hb
  obtain ⟨e,he,be,we⟩ := (h.1 b w).1 hw
  obtain ⟨d,hd,bd,wd⟩ := (k.1 b w).1 hw
  have t := unique_edge s hy he hd (v := Sum.inr w)
    (Or.inr (congrArg Sum.inr we)) (Or.inr (congrArg Sum.inr wd))
  exact be.symm.trans ((congrArg _ t).trans bd)

lemma on_other (s : Disk G) {f} (hf : f ∉ G.frame) {b}
    (fixed : G.cycle f b = b) {e} (he : G.black e = b) :
    rise G f x e = x e := by
  have l : G.plus e ≠ f := fun h => (s.corners f hf b).2 ⟨e,h,he⟩ fixed
  have r : G.minus e ≠ f := by
    intro h
    have hb : Sum.inl b ∉ G.rim := by
      intro u
      have i := s.ends e (Or.inl (by rwa [he]))
      exact hf (h ▸ i.2)
    obtain ⟨d,hd⟩ := (G.turn (.inl b)).surjective e
    have z := s.rotation _ hb d
    rw [hd] at z
    have u := z.1.mp (Or.inl (congrArg Sum.inl he))
    have be : G.black d = b := by simpa [touch] using u
    exact (s.corners f hf b).2 ⟨d,(z.2 u).symm.trans h,be⟩ fixed
  simp [rise,delta,l,r]

lemma on_face (s : Disk G) {f} (hf : f ∉ G.frame)
    (hx : Dimer G x) (hy : Dimer G y) (step : x = rise G f y) :
    Transport G x y (G.cycle f) := by
  have pair (b : B) (hb : G.cycle f b ≠ b) :
      ∃ e d, x e = 1 ∧ G.black e = b ∧ y d = 1 ∧ G.black d = G.cycle f b ∧
        G.white d = G.white e := by
    obtain ⟨e,l,rfl⟩ := (s.corners _ hf b).1 hb
    obtain ⟨d,r,bd,wd⟩ := s.next _ hf e l
    have le : G.minus e ≠ f := fun t => different s e (l.trans t.symm)
    have rd : G.plus d ≠ f := fun t => different s d (t.trans r.symm)
    have a := congrFun step e
    have c := congrFun step d
    simp [rise,delta,l,r,le,rd] at a c
    have u := hx.1 e
    have w := hy.1 e
    have g := hx.1 d
    have k := hy.1 d
    exact ⟨e,d,by omega,rfl,by omega,bd,wd⟩
  constructor
  · intro b w
    by_cases hb : G.cycle f b = b
    · rw [hb]
      constructor
      · rintro ⟨e,he,be,we⟩
        rw [step,on_other s hf hb be] at he
        exact ⟨e,he,be,we⟩
      · rintro ⟨e,he,be,we⟩
        exact ⟨e,by rw [step,on_other s hf hb be,he],be,we⟩
    obtain ⟨e,d,he,be,hd,bd,wd⟩ := pair b hb
    have a := link_iff s hx he w
    have k := link_iff s hy hd w
    rw [be] at a
    rw [bd,wd] at k
    exact a.trans k.symm
  · intro b hb
    by_contra h
    obtain ⟨e,d,he,be,_⟩ := pair b h
    exact hb _ ⟨e,he,be,rfl⟩

end
end Web361

/-! ## Integer heights and a strict lift of the uniform one-third flow -/

namespace Web361
open OMA.S_mo_361646 Finset Equiv
open scoped Classical
noncomputable section

variable {E B W F : Type} {G : Web E B W F} {x y : E → ℤ}

def Between (G : Web E B W F) (x y : E → ℤ) (p : F → ℤ) :=
  (∀ f ∈ G.frame, p f = 0) ∧
  ∀ e, y e = x e + (p (G.plus e) - p (G.minus e))

def area [Fintype F] (p : F → ℤ) := ∑ f, (p f).natAbs

variable [Fintype E] [Fintype B] [Fintype W] [Fintype F]

lemma distance (s : Disk G) (hx : Dimer G x) (hy : Dimer G y)
    (agree : ∀ e, boundary G e → x e = y e) : ∃ p, Between G x y p := by
  obtain ⟨a,ha⟩ := potential s (fun e => ((y e - x e : ℤ) : ℚ)) (by
    intro v hv
    simp only [← Int.cast_sum,sum_sub_distrib,hx.2 v hv,hy.2 v hv,sub_self,Int.cast_zero])
  let p (f : F) := ⌊a f⌋ - ⌊a G.anchor⌋
  have eq (e) : y e = x e + (p (G.plus e) - p (G.minus e)) := by
    have u := (sub_eq_iff_eq_add.mp (ha e)).trans (add_comm _ _)
    unfold p
    rw [u,Int.floor_add_intCast]
    omega
  refine ⟨p,?_,eq⟩
  have r : G.frame ⊆ univ.filter (fun f => p f = 0) := by
    apply s.sectors
    · simp [p]
    intro e he
    have u := agree e he
    have t := eq e
    simp only [mem_filter,mem_univ,true_and]
    omega
  exact fun f hf => (mem_filter.mp (r hf)).2

lemma reference (s : Disk G) (hx : Dimer G x) :
    ∃ q : F → ℚ, ∀ e, q (G.plus e) - q (G.minus e) = (x e : ℚ) - 1/3 := by
  apply potential s
  intro v hv
  rw [sum_sub_distrib,← Int.cast_sum,hx.2 _ hv,sum_const,s.valence,if_neg hv]
  norm_num

lemma next_height (s : Disk G) {p : F → ℤ} (hx : Dimer G x) (hy : Dimer G y)
    (h : Between G x y p) (pos : ∃ g, 0 < p g) :
    ∃ f, f ∉ G.frame ∧ 0 < p f ∧ Dimer G (rise G f x) := by
  obtain ⟨g,hg⟩ := pos
  obtain ⟨z,_,hz⟩ := exists_max_image univ p ⟨g,mem_univ _⟩
  obtain ⟨q,hq⟩ := reference s hx
  obtain ⟨f,hf,low⟩ := exists_min_image (univ.filter fun i => p i = p z) q
    ⟨z,by simp⟩
  have hi := (mem_filter.mp hf).2
  have top (i : F) : p i ≤ p f := hi.symm ▸ hz i (mem_univ _)
  have hp := hg.trans_le (top g)
  have tie (i) (u : p i = p f) : q f ≤ q i := low i (by simp [u,hi])
  have inner : f ∉ G.frame := fun u => hp.ne' (h.1 _ u)
  refine ⟨f,inner,hp,?_,fun v hv => (rise_sum s _ _ v hv).trans (hx.2 _ hv)⟩
  intro e
  have a := hx.1 e
  have b := hy.1 e
  have r := h.2 e
  have t := hq e
  have l := top (G.plus e)
  have w := top (G.minus e)
  by_cases left : G.plus e = f
  · have ne : G.minus e ≠ f := fun k => different s e (left.trans k.symm)
    have u : x e = 0 := by
      by_contra d
      have k : x e = 1 := by omega
      have eq : p (G.minus e) = p f := by rw [left] at r; omega
      have j := tie _ eq
      rw [left,k,Int.cast_one] at t
      linarith
    simp [rise,delta,left,ne,u]
  by_cases right : G.minus e = f
  · have u : x e = 1 := by
      by_contra d
      have k : x e = 0 := by omega
      have eq : p (G.plus e) = p f := by rw [right] at r; omega
      have j := tie _ eq
      rw [right,k,Int.cast_zero] at t
      linarith
    simp [rise,delta,right,left,u]
  simpa [rise,delta,left,right] using a

omit [Fintype B] [Fintype W] [Fintype E] in
lemma step_area (p : F → ℤ) {f} (hp : 0 < p f) : area (p - delta f) < area p := by
  unfold area
  apply sum_lt_sum
  · intro i _
    by_cases e : i = f
    · simp only [Pi.sub_apply,delta,e,if_true]
      omega
    · simp [delta,e]
  · exact ⟨f,mem_univ _,by simp only [Pi.sub_apply,delta,if_true]; omega⟩

omit [Fintype E] [Fintype B] [Fintype W] [Fintype F] in
lemma lower_height {p : F → ℤ} (h : Between G x y p)
    {f} (hf : f ∉ G.frame) : Between G (rise G f x) y (p - delta f) := by
  constructor
  · intro i hi
    have n : i ≠ f := fun t => hf (t ▸ hi)
    simp [delta,n,h.1 i hi]
  · intro e
    rw [h.2]
    simp only [rise,Pi.sub_apply]
    ring

end
end Web361

/-! ## Matrix calculation and induction on the volume between the heights -/

namespace Web361
open OMA.S_mo_361646 Finset Equiv Matrix
open scoped Classical Kronecker
noncomputable section

variable {E B W F : Type} {G : Web E B W F} {x y : E → ℤ}

lemma slot_equivariant (p : Perm B) (g : SpecialLinearGroup (Fin 3) ℂ) [Fintype B] :
    Commute (slots p) (action B g) := by
  change slots p * action B g = action B g * slots p
  unfold slots action
  rw [← mul_kronecker_mul,← mul_kronecker_mul]
  simp

lemma slot_sign [Fintype B] (p : Perm B) :
    (slots p).det = 1 ↔ Perm.sign p = 1 := by
  unfold slots
  rw [det_kronecker,det_permutation,det_one,Fintype.card_fin]
  rcases Int.units_eq_one_or (Perm.sign p) with h|h <;> norm_num [h]

lemma face_sign [Fintype B] (p : Perm B) (cp : p.IsCycle) :
    Perm.sign p = 1 ↔ ¬ 4 ∣ 2 * p.support.card := by
  rw [cp.sign]
  rcases Nat.even_or_odd p.support.card with ⟨k,h⟩|⟨k,h⟩
  · rw [h,← two_mul,pow_mul]
    have b : 4 ∣ 2 * (2 * k) := by omega
    norm_num [b]
  · rw [h,pow_succ,pow_mul]
    have b : ¬4 ∣ 2 * (2 * k + 1) := by omega
    norm_num [b]

def Good [Fintype B] (G : Web E B W F) (x y : E → ℤ) :=
  ∃ p, Transport G x y p ∧ (Kreweras G → Perm.sign p = 1)

lemma reverse_good [Fintype B] (h : Good G x y) : Good G y x := by
  obtain ⟨p,t,h⟩ := h
  exact ⟨p⁻¹,reverse t,fun k => by rw [Perm.sign_inv,h k]⟩

variable [Fintype E] [Fintype B] [Fintype W] [Fintype F]

lemma through_faces (s : Disk G) (hx : Dimer G x) (hy : Dimer G y)
    {p} (hp : Between G x y p) : Good G x y := by
  generalize hn : area p = n
  induction n using Nat.strong_induction_on generalizing x y p with
  | h n ih =>
    have step (u v : E → ℤ) (q : F → ℤ) (hu : Dimer G u) (hv : Dimer G v)
        (hq : Between G u v q) (a : area q = n) (pos : ∃ g, 0 < q g) : Good G u v := by
      obtain ⟨f,hf,r,d⟩ := next_height s hu hv hq pos
      have lt := (step_area _ r).trans_eq a
      obtain ⟨π,t,z⟩ := ih _ lt d hv (lower_height hq hf) rfl
      have k := on_face s hf d hu rfl
      refine ⟨π * (G.cycle f)⁻¹,follow (reverse k) t,?_⟩
      intro h
      rw [Perm.sign_mul,Perm.sign_inv,z h,(face_sign _ (s.circuit f hf).1).2 (h f hf),one_mul]
    by_cases pos : ∃ g, 0 < p g
    · exact step x y p hx hy hp hn pos
    by_cases neg : ∃ g, 0 < (-p) g
    · apply reverse_good
      apply step y x (-p) hy hx _ _ neg
      · refine ⟨fun f h => by simp [hp.1 f h],fun e => ?_⟩
        rw [hp.2 e]
        simp only [Pi.neg_apply]
        ring
      · simpa [area] using hn
    have z (f : F) : p f = 0 := by
      have a : ¬0 < p f := fun h => pos ⟨f,h⟩
      have b : ¬0 < -p f := fun h => neg ⟨f,h⟩
      omega
    have eq : y = x := funext fun e => by simpa [z] using hp.2 e
    subst y
    exact ⟨1,stay G x,fun _ => map_one _⟩

end
end Web361

open Web361 OMA.S_mo_361646

theorem OMA.solution : type_of% @OMA.S_mo_361646.main := by
  intro E B W F _ _ _ _ G s
  classical
  have move (c d) (hc : State G c) (hd : State G d)
      (a : ∀ e, boundary G e → mark c 0 e = mark d 0 e) :
      Good G (mark c 0) (mark d 0) := by
    obtain ⟨p,hp⟩ := distance s (as_dimer hc) (as_dimer hd) a
    exact through_faces s (as_dimer hc) (as_dimer hd) hp
  refine ⟨?_,fun p g => slot_equivariant p g,?_,?_⟩
  · obtain ⟨c,d,hc,_⟩ := alternating s G.anchor
    exact ⟨c,hc⟩
  · intro c d hc hd a
    obtain ⟨p,t,_⟩ := move c d hc hd a
    exact ⟨p,t,fun _ h => port_unique s (as_dimer hd) h t⟩
  · constructor
    · intro h c d hc hd a p t
      obtain ⟨q,r,z⟩ := move c d hc hd a
      rw [port_unique s (as_dimer hd) t r]
      exact (slot_sign q).2 (z h)
    · intro h f hf
      obtain ⟨c,d,hc,hd,u⟩ := alternating s f
      have a : ∀ e, boundary G e → mark c 0 e = mark d 0 e :=
        fun e he => (congrFun u e).trans (rise_boundary s hf _ _ he)
      have t := on_face s hf (as_dimer hc) (as_dimer hd) u
      exact (face_sign _ (s.circuit _ hf).1).mp ((slot_sign _).mp (h c d hc hd a _ t))
