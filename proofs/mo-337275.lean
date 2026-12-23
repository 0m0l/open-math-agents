import OMAStatements.S_mo_337275
import Mathlib

-- Problem: mo-337275
-- Upstream: https://mathoverflow.net/questions/337275
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_337275
open OMA.S_mo_337275

lemma diag (X : SqMetricSpace) (x : X.carrier) : X.q x x = 0 :=
  (X.eq_zero_iff x x).mpr rfl

lemma unique {X : SqMetricSpace} {x y m n : X.carrier}
    (h : IsMidpoint X x y n) (c : CNIneq X x y m n) : n = m := by
  apply (X.eq_zero_iff _ _).mp
  unfold CNIneq at c
  rw [X.symm n x] at c
  linarith [h.1, h.2, X.nonneg n m]

lemma localOfGlobal (X : SqMetricSpace) (h : IsCAT0 X) : IsLocallyCAT0 X := by
  intro p
  refine ⟨1, fun _ => True, by norm_num, fun _ _ => trivial, ?_⟩
  intro x y _ _
  obtain ⟨m, hm, hc⟩ := h x y
  exact ⟨m, trivial, hm, fun z _ => hc z⟩

lemma balls (X : SqMetricSpace) (h : IsLocallyCAT0 X) (p : X.carrier) :
    ∃ r : Rat, 0 < r ∧
      ∀ x y, X.q p x < r → X.q p y < r →
        ∃ m, X.q p m < r ∧ IsMidpoint X x y m ∧
          (∀ z, X.q p z < r → CNIneq X x y m z) ∧
          (∀ n, X.q p n < r → IsMidpoint X x y n → n = m) := by
  obtain ⟨r, U, hr, hu, hc⟩ := h p
  refine ⟨r, hr, ?_⟩
  intro x y hx hy
  obtain ⟨m, _, hm, hcn⟩ := hc x y (hu x hx) (hu y hy)
  refine ⟨m, ?_, hm, fun z hz => hcn z (hu z hz),
    fun n hn hmid => unique hmid (hcn n (hu n hn))⟩
  have hp := hcn p (hu p (by rwa [diag]))
  unfold CNIneq at hp
  linarith [X.nonneg x y]

variable {X Y : SqMetricSpace}

lemma pairMid {x y m : X.carrier} {a b n : Y.carrier}
    (h : IsMidpoint X x y m) (k : IsMidpoint Y a b n) :
    IsMidpoint (prodSqMetric X Y) (x,a) (y,b) (m,n) := by
  simp only [IsMidpoint, prodSqMetric, mul_add, h.1, h.2, k.1, k.2, and_self]

lemma pairCN {x y m z : X.carrier} {a b n w : Y.carrier}
    (h : CNIneq X x y m z) (k : CNIneq Y a b n w) :
    CNIneq (prodSqMetric X Y) (x,a) (y,b) (m,n) (z,w) := by
  simp only [CNIneq, prodSqMetric] at *
  linarith

lemma leftSlice {x y m : X.carrier} {a n : Y.carrier}
    (h : IsMidpoint (prodSqMetric X Y) (x,a) (y,a) (m,n)) :
    n = a ∧ IsMidpoint X x y m := by
  simp only [IsMidpoint, prodSqMetric, diag] at h
  have e : n = a := by
    apply (Y.eq_zero_iff _ _).mp
    linarith [X.quad_tri x m y, Y.nonneg a n, Y.nonneg n a]
  subst n
  exact ⟨rfl, by simpa only [diag, add_zero, IsMidpoint] using h⟩

lemma leftCN {x y m z : X.carrier} {a : Y.carrier}
    (h : CNIneq (prodSqMetric X Y) (x,a) (y,a) (m,a) (z,a)) :
    CNIneq X x y m z := by
  simpa only [CNIneq, prodSqMetric, diag, add_zero] using h

lemma splitGlobal (X Y : SqMetricSpace) (hx : ∃ _ : X.carrier, True)
    (hy : ∃ _ : Y.carrier, True) :
    IsCAT0 (prodSqMetric X Y) ↔ IsCAT0 X ∧ IsCAT0 Y := by
  obtain ⟨p, _⟩ := hx
  obtain ⟨q, _⟩ := hy
  constructor
  · intro h
    constructor
    · intro x y
      obtain ⟨⟨m,n⟩, hm, hc⟩ := h (x,q) (y,q)
      obtain ⟨rfl, he⟩ := leftSlice hm
      exact ⟨m, he, fun z => leftCN (hc (z,n))⟩
    · intro a b
      obtain ⟨⟨m,n⟩, hm, hc⟩ := h (p,a) (p,b)
      simp only [IsMidpoint, prodSqMetric, diag] at hm
      have e : m = p := by
        apply (X.eq_zero_iff _ _).mp
        linarith [Y.quad_tri a n b, X.nonneg p m, X.nonneg m p]
      subst m
      refine ⟨n, by simpa only [IsMidpoint, diag, zero_add] using hm, ?_⟩
      intro w
      simpa only [CNIneq, prodSqMetric, diag, zero_add] using hc (p,w)
  · rintro ⟨h,k⟩ ⟨x,a⟩ ⟨y,b⟩
    obtain ⟨m, hm, hc⟩ := h x y
    obtain ⟨n, hn, hd⟩ := k a b
    exact ⟨(m,n), pairMid hm hn, fun z => pairCN (hc z.1) (hd z.2)⟩

lemma descend (X Y : SqMetricSpace) (hy : ∃ _ : Y.carrier, True)
    (h : IsLocallyCAT0 (prodSqMetric X Y)) : IsLocallyCAT0 X := by
  obtain ⟨q, _⟩ := hy
  intro p
  obtain ⟨r,U,hr,hu,hc⟩ := h (p,q)
  refine ⟨r, fun x => U (x,q), hr, ?_, ?_⟩
  · intro x hx
    apply hu
    simpa only [prodSqMetric, diag, add_zero] using hx
  · intro x y hx hy
    obtain ⟨⟨m,n⟩, hu', hm, hd⟩ := hc (x,q) (y,q) hx hy
    obtain ⟨rfl, he⟩ := leftSlice hm
    exact ⟨m, hu', he, fun z hz => leftCN (hd (z,n) hz)⟩

lemma ascend (X Y : SqMetricSpace) (h : IsLocallyCAT0 X) (k : IsLocallyCAT0 Y) :
    IsLocallyCAT0 (prodSqMetric X Y) := by
  rintro ⟨p,q⟩
  obtain ⟨r,U,hr,hu,hc⟩ := h p
  obtain ⟨s,V,hs,hv,hd⟩ := k q
  refine ⟨min r s, fun z => U z.1 ∧ V z.2, lt_min hr hs, ?_, ?_⟩
  · rintro ⟨x,a⟩ hx
    change X.q p x + Y.q q a < min r s at hx
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
    exact ⟨hu x (by linarith [Y.nonneg q a]), hv a (by linarith [X.nonneg p x])⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩ ⟨hx,ha⟩ ⟨hy,hb⟩
    obtain ⟨m,hm,he,hf⟩ := hc x y hx hy
    obtain ⟨n,hn,hg,hi⟩ := hd a b ha hb
    exact ⟨(m,n), ⟨hm,hn⟩, pairMid he hg,
      fun z hz => pairCN (hf z.1 hz.1) (hi z.2 hz.2)⟩

lemma fixed (W : SqMetricSpace) (σ : W.carrier → W.carrier)
    (h : IsLocallyCAT0 W) (k : IsIsometry W σ) :
    IsLocallyCAT0 (subSqMetric W (fun w => σ w = w)) := by
  rintro ⟨p,hp⟩
  obtain ⟨r,hr,hb⟩ := balls W h p
  refine ⟨r, fun x => W.q p x.val < r, hr, fun _ hx => hx, ?_⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h₁ h₂
  obtain ⟨m,hm,he,hc,hu⟩ := hb x y h₁ h₂
  have e : σ m = m := by
    apply hu
    · rwa [← hp, k]
    · have h₃ := k x m
      have h₄ := k m y
      rw [hx] at h₃
      rw [hy] at h₄
      exact ⟨by rw [h₃, he.1], by rw [h₄, he.2]⟩
  exact ⟨⟨m,e⟩, hm, he, fun z hz => hc z.val hz⟩

def two : SqMetricSpace where
  carrier := Bool
  q x y := if x = y then 0 else 1
  nonneg := by intros x y; split <;> norm_num
  eq_zero_iff := by intros x y; simp
  symm := by intros x y; cases x <;> cases y <;> rfl
  quad_tri := by intros x y z; cases x <;> cases y <;> cases z <;> norm_num

def one : SqMetricSpace where
  carrier := Unit
  q _ _ := 0
  nonneg := by intros; exact le_rfl
  eq_zero_iff := by intros; simp
  symm := by intros; rfl
  quad_tri := by intros; norm_num

lemma oneGlobal : IsCAT0 one := by
  intro x y
  refine ⟨x, ?_, ?_⟩ <;> simp [IsMidpoint, CNIneq, one]

lemma twoLocal : IsLocallyCAT0 two := by
  intro p
  refine ⟨1, fun x => p = x, by norm_num, ?_, ?_⟩
  · intro x hx
    by_contra hn
    cases p <;> cases x <;> first | exact hn rfl | exact lt_irrefl (1 : Rat) hx
  · rintro x y rfl rfl
    refine ⟨p, rfl, ?_, ?_⟩
    · simp [IsMidpoint, diag]
    · rintro z rfl
      simp [CNIneq, diag]

lemma twoBad : ¬ IsCAT0 two := by
  intro h
  obtain ⟨m,hm,_⟩ := h false true
  have e := hm.1
  cases m
  · change (4 : Rat) * 0 = 1 at e
    norm_num at e
  · change (4 : Rat) * 1 = 1 at e
    norm_num at e

end OMA.Aux_mo_337275

open OMA.Aux_mo_337275 in
theorem OMA.solution : type_of% @OMA.S_mo_337275.main := by
  refine ⟨?_, localOfGlobal, balls, splitGlobal, descend, ascend, fixed, ?_⟩
  · intro X x y a b h ha hb
    obtain ⟨m,_,hc⟩ := h x y
    exact (unique ha (hc a)).trans (unique hb (hc b)).symm
  · have u : ∃ _ : one.carrier, True := ⟨(), trivial⟩
    have v : ∃ _ : two.carrier, True := ⟨false, trivial⟩
    exact ⟨one, two, u, v, oneGlobal, twoLocal, twoBad,
      ascend one two (localOfGlobal one oneGlobal) twoLocal,
      fun h => twoBad (((splitGlobal one two u v).mp h).2)⟩
