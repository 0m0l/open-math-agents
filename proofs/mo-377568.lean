import OMAStatements.S_mo_377568
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_377568


namespace OMA.P377568

def bzInt (s : BZSimplex 1) : Int := s.val ⟨1, by omega⟩

theorem bz_cocycle (σ : BZSimplex 2) :
    bzInt (bzFace ⟨1, by omega⟩ σ) = bzInt (bzFace ⟨2, by omega⟩ σ) + bzInt (bzFace ⟨0, by omega⟩ σ) := by
  simp only [bzInt, bzFace, coface]
  simp

theorem bz_degen_pt : bzInt (bzDegen ⟨0, by omega⟩ (BZ.pt : BZSimplex 0)) = 0 := rfl

def cf {K : PointedKan} (f : PointedMap K BZ) (α : K.obj 1) : Int := bzInt (f.toFun 1 α)

theorem cf_cocycle {K : PointedKan} (f : PointedMap K BZ) (σ : K.obj 2) :
    cf f (K.face ⟨1, by omega⟩ σ) = cf f (K.face ⟨2, by omega⟩ σ) + cf f (K.face ⟨0, by omega⟩ σ) := by
  unfold cf
  rw [f.map_face, f.map_face, f.map_face]
  exact bz_cocycle (f.toFun 2 σ)

theorem cf_degen {K : PointedKan} (f : PointedMap K BZ) :
    cf f (K.degen ⟨0, by omega⟩ K.pt) = 0 := by
  unfold cf
  rw [f.map_degen, f.map_pt]
  rfl

theorem v11 (K : PointedKan) (σ : K.obj 2) :
    K.face ⟨1, by omega⟩ (K.face ⟨1, by omega⟩ σ) = K.face ⟨1, by omega⟩ (K.face ⟨2, by omega⟩ σ) :=
  (K.face_face ⟨1, by omega⟩ ⟨1, by omega⟩ σ (by decide)).symm

theorem v00 (K : PointedKan) (σ : K.obj 2) :
    K.face ⟨0, by omega⟩ (K.face ⟨1, by omega⟩ σ) = K.face ⟨0, by omega⟩ (K.face ⟨0, by omega⟩ σ) :=
  K.face_face ⟨0, by omega⟩ ⟨0, by omega⟩ σ (by decide)

theorem v02 (K : PointedKan) (σ : K.obj 2) :
    K.face ⟨0, by omega⟩ (K.face ⟨2, by omega⟩ σ) = K.face ⟨1, by omega⟩ (K.face ⟨0, by omega⟩ σ) :=
  K.face_face ⟨0, by omega⟩ ⟨1, by omega⟩ σ (by decide)

theorem path_refl (K : PointedKan) (x : K.obj 0) : PathRel K x x :=
  ⟨K.degen ⟨0, by omega⟩ x, K.face_degen_succ ⟨0, by omega⟩ x, K.face_degen_eq ⟨0, by omega⟩ x⟩

theorem path_symm (K : PointedKan) {x y : K.obj 0} (h : PathRel K x y) : PathRel K y x := by
  obtain ⟨e, h1, h0⟩ := h
  obtain ⟨σ, s0, s1⟩ := K.fill2_2 e (K.degen ⟨0, by omega⟩ y)
    (by rw [h0]; exact (K.face_degen_eq ⟨0, by omega⟩ y).symm)
  refine ⟨K.face ⟨2, by omega⟩ σ, ?_, ?_⟩
  · rw [← v11, s1]; exact K.face_degen_succ ⟨0, by omega⟩ y
  · rw [v02, s0, h1]

theorem comp_edge (K : PointedKan) (f : PointedMap K BZ) {a b c : K.obj 0} (β α : K.obj 1)
    (hb1 : K.face ⟨1, by omega⟩ β = a) (hb0 : K.face ⟨0, by omega⟩ β = b)
    (ha1 : K.face ⟨1, by omega⟩ α = b) (ha0 : K.face ⟨0, by omega⟩ α = c) :
    ∃ γ : K.obj 1, K.face ⟨1, by omega⟩ γ = a ∧ K.face ⟨0, by omega⟩ γ = c ∧
      cf f γ = cf f β + cf f α := by
  obtain ⟨σ, s0, s2⟩ := K.fill2_1 α β (by rw [ha1, hb0])
  refine ⟨K.face ⟨1, by omega⟩ σ, ?_, ?_, ?_⟩
  · rw [v11, s2, hb1]
  · rw [v00, s0, ha0]
  · rw [cf_cocycle, s0, s2]

theorem path_trans (K : PointedKan) {x y z : K.obj 0} (h : PathRel K x y) (h' : PathRel K y z) :
    PathRel K x z := by
  obtain ⟨e, h1, h0⟩ := h
  obtain ⟨e', h1', h0'⟩ := h'
  obtain ⟨σ, s0, s2⟩ := K.fill2_1 e' e (by rw [h1', h0])
  exact ⟨K.face ⟨1, by omega⟩ σ, by rw [v11, s2, h1], by rw [v00, s0, h0']⟩

theorem path_of_pi0 (K : PointedKan) (hK : ∀ x y : Pi0 K, x = y) (x y : K.obj 0) :
    PathRel K x y := by
  have h := Quot.eqvGen_exact (hK (Quot.mk _ x) (Quot.mk _ y))
  exact (Equivalence.eqvGen_iff ⟨path_refl K, path_symm K, path_trans K⟩).mp h

def degLoop (K : PointedKan) : Loop K :=
  ⟨K.degen ⟨0, by omega⟩ K.pt, K.face_degen_succ ⟨0, by omega⟩ K.pt, K.face_degen_eq ⟨0, by omega⟩ K.pt⟩

theorem loop_zero (K : PointedKan) (hK : IsContractible K) (f : PointedMap K BZ) (α : K.obj 1)
    (h1 : K.face ⟨1, by omega⟩ α = K.pt) (h0 : K.face ⟨0, by omega⟩ α = K.pt) : cf f α = 0 := by
  let φ : Pi1 K → Int := Quot.lift (fun γ => cf f γ.edge) (by
    intro γ₁ γ₂ ⟨σ, s2, s1, s0⟩
    show cf f γ₁.edge = cf f γ₂.edge
    rw [← s1, cf_cocycle, s2, s0, cf_degen]; simp)
  have := congrArg φ (hK.2 (Quot.mk _ ⟨α, h1, h0⟩) (Quot.mk _ (degLoop K)))
  have h2 : φ (Quot.mk _ (degLoop K)) = 0 := cf_degen f
  rw [← h2, ← this]

theorem edge_unique (K : PointedKan) (hK : IsContractible K) (f : PointedMap K BZ) {e : K.obj 0}
    (α β : K.obj 1) (ha1 : K.face ⟨1, by omega⟩ α = K.pt) (ha0 : K.face ⟨0, by omega⟩ α = e)
    (hb1 : K.face ⟨1, by omega⟩ β = K.pt) (hb0 : K.face ⟨0, by omega⟩ β = e) : cf f α = cf f β := by
  obtain ⟨σ, s0, s1⟩ := K.fill2_2 β α (by rw [ha0, hb0])
  have hl := loop_zero K hK f (K.face ⟨2, by omega⟩ σ) (by rw [← v11, s1, ha1]) (by rw [v02, s0, hb1])
  rw [← s1, cf_cocycle, hl, s0]; simp

def bzLoop1 : Loop BZ where
  edge := (⟨fun k => if k.val = 0 then 0 else 1, rfl⟩ : BZSimplex 1)
  src_eq := by
    show (bzFace _ _ : BZSimplex 0) = ⟨fun _ => 0, rfl⟩
    cases h : (bzFace ⟨1, by omega⟩ (⟨fun k => if k.val = 0 then 0 else 1, rfl⟩ : BZSimplex 1) : BZSimplex 0) with
    | mk v hv =>
      congr; funext k; have : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst this; exact hv
  tgt_eq := by
    show (bzFace _ _ : BZSimplex 0) = ⟨fun _ => 0, rfl⟩
    cases h : (bzFace ⟨0, by omega⟩ (⟨fun k => if k.val = 0 then 0 else 1, rfl⟩ : BZSimplex 1) : BZSimplex 0) with
    | mk v hv =>
      congr; funext k; have : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst this; exact hv

def bzPi1Int : Pi1 BZ → Int := Quot.lift (fun γ => bzInt γ.edge) (by
  intro γ₁ γ₂ ⟨σ, s2, s1, s0⟩
  show bzInt γ₁.edge = bzInt γ₂.edge
  have := bz_cocycle σ
  have e1 : (bzFace ⟨1, by omega⟩ σ : BZSimplex 1) = γ₂.edge := s1
  have e2 : (bzFace ⟨2, by omega⟩ σ : BZSimplex 1) = γ₁.edge := s2
  have e0 : (bzFace ⟨0, by omega⟩ σ : BZSimplex 1) = bzDegen ⟨0, by omega⟩ (BZ.pt : BZSimplex 0) := s0
  rw [e1, e2, e0, bz_degen_pt] at this; omega)

theorem part4 (T : ComplexRealization) :
    ¬ IsHomotopyFiberSeq (T.realizeMap (MotMap.id ptMot)) (T.realizeMap gmBasepointMap) := by
  rintro ⟨_, comp, _, _, hsurj⟩
  set E := T.realizeObj ptMot with hEdef
  set B := T.realizeObj GmMot
  set p : PointedMap E B := T.realizeMap gmBasepointMap
  set g := T.realize_Gm_to_BZ
  have hE : IsContractible E := T.realize_pt
  let f : PointedMap E BZ := PointedMap.comp g p
  have cg_cocycle := cf_cocycle g
  have hcfp : ∀ α, cf g (p.toFun 1 α) = cf f α := fun _ => rfl
  let P : HofibObj p → Prop := fun x => ∃ β : E.obj 1, E.face ⟨1, by omega⟩ β = E.pt ∧
    E.face ⟨0, by omega⟩ β = x.ptE ∧ cf g x.pathB + cf f β = 0
  have hrel : ∀ x y, HofibRel p x y → (P x ↔ P y) := by
    intro x y ⟨α, σ, ha1, ha0, s2, s0, s1⟩
    have hc : cf g x.pathB = cf f α + cf g y.pathB := by
      rw [← s1, cg_cocycle, s2, s0, hcfp]
    constructor
    · rintro ⟨β, hb1, hb0, hk⟩
      obtain ⟨γ, g1, g0, gc⟩ := comp_edge E f β α hb1 hb0 ha1 ha0
      exact ⟨γ, g1, g0, by rw [gc]; omega⟩
    · rintro ⟨β', hb1, hb0, hk⟩
      obtain ⟨β, hb1x, hb0x⟩ := path_of_pi0 E hE.1 E.pt x.ptE
      obtain ⟨γ, g1, g0, gc⟩ := comp_edge E f β α hb1x hb0x ha1 ha0
      have hu := edge_unique E hE f γ β' g1 g0 hb1 hb0
      exact ⟨β, hb1x, hb0x, by omega⟩
  let PQ : Pi0Hofib p → Prop := Quot.lift P (fun x y h => propext (hrel x y h))
  let x0 : HofibObj p := ⟨E.pt, B.degen ⟨0, by omega⟩ B.pt,
    by rw [B.face_degen_succ ⟨0, by omega⟩ B.pt, p.map_pt], B.face_degen_eq ⟨0, by omega⟩ B.pt⟩
  have hx0 : PQ (Quot.mk _ x0) := ⟨E.degen ⟨0, by omega⟩ E.pt, E.face_degen_succ ⟨0, by omega⟩ E.pt,
    E.face_degen_eq ⟨0, by omega⟩ E.pt, by
      show cf g (B.degen ⟨0, by omega⟩ B.pt) + cf f (E.degen ⟨0, by omega⟩ E.pt) = 0
      rw [cf_degen, cf_degen]; rfl⟩
  obtain ⟨xg, hxg⟩ := T.realize_Gm_pi1_surj (Quot.mk _ bzLoop1)
  induction xg using Quot.ind with
  | mk γ =>
  have hγ : cf g γ.edge = 1 := by
    have := congrArg bzPi1Int hxg
    exact this
  let x1 : HofibObj p := ⟨E.pt, γ.edge, by rw [γ.src_eq, p.map_pt], γ.tgt_eq⟩
  have hx1 : ¬ PQ (Quot.mk _ x1) := by
    rintro ⟨β, hb1, hb0, hk⟩
    have := loop_zero E hE f β hb1 hb0
    change cf g γ.edge + cf f β = 0 at hk
    omega
  obtain ⟨a0, ha0⟩ := hsurj (Quot.mk _ x0)
  obtain ⟨a1, ha1⟩ := hsurj (Quot.mk _ x1)
  have := hE.1 a0 a1
  apply hx1
  rw [← ha1, ← this, ha0]
  exact hx0

end OMA.P377568

namespace OMA.P377568

theorem d_mul_zero (R : IntDomain) (x : R.carrier) : R.mul x R.zero = R.zero := by
  have hz : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, R.add_zero]
  have hneg := congrArg (R.add (R.neg (R.mul x R.zero))) hz
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at hneg
  exact hneg

theorem d_zero_mul (R : IntDomain) (x : R.carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm]; exact d_mul_zero R x

theorem finSum_zero (R : IntDomain) (n : Nat) (t : Nat → R.carrier) (h : ∀ i, i < n → t i = R.zero) :
    finSum R n t = R.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show R.add (finSum R m t) (t m) = R.zero
    rw [ih (fun i hi => h i (by omega)), h m (by omega), R.zero_add]

theorem finSum_single (R : IntDomain) (n j : Nat) (t : Nat → R.carrier) (hj : j < n)
    (h : ∀ i, i < n → i ≠ j → t i = R.zero) : finSum R n t = t j := by
  induction n with
  | zero => omega
  | succ m ih =>
    show R.add (finSum R m t) (t m) = t j
    by_cases hjm : j = m
    · subst hjm
      rw [finSum_zero R j t (fun i hi => h i (by omega) (by omega)), R.zero_add]
    · rw [ih (by omega) (fun i hi hij => h i (by omega) hij), h m (by omega) (Ne.symm hjm), R.add_zero]

theorem top_coeff (R : IntDomain) (f : Poly R) (h0 : f.coeff 0 ≠ R.zero) :
    ∃ a : Nat, f.coeff a ≠ R.zero ∧ ∀ k, a < k → f.coeff k = R.zero := by
  classical
  have hex : ∃ N : Nat, ∀ k : Nat, N ≤ k → f.coeff k = R.zero := f.finite_support
  let N := Nat.find hex
  have hN : ∀ k, N ≤ k → f.coeff k = R.zero := Nat.find_spec hex
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact absurd (hN 0 (by omega)) h0
    · exact h
  refine ⟨N - 1, ?_, fun k hk => hN k (by omega)⟩
  intro hc
  have := Nat.find_min hex (show N - 1 < N by omega)
  apply this
  intro k hk
  rcases Nat.eq_or_lt_of_le hk with h | h
  · rw [← h]; exact hc
  · exact hN k (by omega)

theorem part1 (R : IntDomain) (u : PolyUnit R) :
    ∃ c : Units R, PolyEq u.val (constPolyUnit R c).val := by
  have h0 : R.mul (u.val.coeff 0) (u.inv.coeff 0) = R.one := by
    have := u.val_inv 0
    change R.add R.zero (R.mul (u.val.coeff 0) (u.inv.coeff (0 - 0))) = R.one at this
    rwa [R.zero_add] at this
  have hf0 : u.val.coeff 0 ≠ R.zero := by
    intro h; rw [h, d_zero_mul] at h0; exact R.zero_ne_one h0
  have hg0 : u.inv.coeff 0 ≠ R.zero := by
    intro h; rw [h, d_mul_zero] at h0; exact R.zero_ne_one h0
  obtain ⟨a, ha, hat⟩ := top_coeff R u.val hf0
  obtain ⟨b, hb, hbt⟩ := top_coeff R u.inv hg0
  have hab : a = 0 := by
    by_contra hne
    have hc := u.val_inv (a + b)
    have hrhs : (polyConst R R.one).coeff (a + b) = R.zero := by
      obtain ⟨m, hm⟩ : ∃ m, a + b = m + 1 := ⟨a + b - 1, by omega⟩
      rw [hm]; rfl
    rw [hrhs] at hc
    unfold polyMulCoeff at hc
    rw [finSum_single R (a + b + 1) a _ (by omega)] at hc
    · rw [show a + b - a = b by omega] at hc
      rcases R.mul_eq_zero _ _ hc with h | h
      · exact ha h
      · exact hb h
    · intro i hi hia
      rcases Nat.lt_or_gt_of_ne hia with h | h
      · rw [hbt (a + b - i) (by omega), d_mul_zero]
      · rw [hat i h, d_zero_mul]
  refine ⟨⟨u.val.coeff 0, u.inv.coeff 0, h0⟩, ?_⟩
  intro k
  cases k with
  | zero => rfl
  | succ k => exact hat (k + 1) (by omega)

theorem part2 (R : IntDomain) (c₁ c₂ : Units R)
    (h : PolyEq (constPolyUnit R c₁).val (constPolyUnit R c₂).val) : c₁.val = c₂.val := h 0

theorem constPt_gm (R : IntDomain) (n : Nat) :
    constPt (constKan (Units R) (Units.one R)) n = Units.one R := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem part3 : IsMotHomotopyFiberSeq (MotMap.id ptMot) gmBasepointMap := by
  intro R
  have hc : ∀ (n : Nat) (x : (ptMot.eval R).obj n),
      (gmBasepointMap.app R).toFun n ((MotMap.id ptMot |>.app R).toFun n x) =
        constPt (GmMot.eval R) n := fun n _ => (constPt_gm R n).symm
  let y0 : HofibObj (gmBasepointMap.app R) := ⟨(), Units.one R, rfl, rfl⟩
  refine ⟨hc, fun _ => Quot.mk _ y0, ?_, ?_, ?_⟩
  · intro x; rfl
  · intro a b _
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  · intro y
    induction y using Quot.ind with
    | mk y =>
    refine ⟨Quot.mk _ (), ?_⟩
    obtain ⟨e, γ, h1, h2⟩ := y
    have : γ = Units.one R := h1
    subst this
    rfl

end OMA.P377568

namespace OMA.P377568

structure NS (A : Type) [AddCommGroup A] (n : Nat) where
  val : Fin (n + 1) → A
  zero_eq : val ⟨0, Nat.zero_lt_succ n⟩ = 0

theorem ns_ext {A : Type} [AddCommGroup A] {n : Nat} (x y : NS A n) (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

theorem ns0_eq {A : Type} [AddCommGroup A] (x y : NS A 0) : x = y := by
  apply ns_ext; funext k
  have : k = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst this; rw [x.zero_eq, y.zero_eq]

def nsFace {A : Type} [AddCommGroup A] {n : Nat} (i : Fin (n + 2)) (x : NS A (n + 1)) : NS A n where
  val := fun k => x.val (coface i k) - x.val (coface i ⟨0, Nat.zero_lt_succ n⟩)
  zero_eq := sub_self _

def nsDegen {A : Type} [AddCommGroup A] {n : Nat} (i : Fin (n + 1)) (x : NS A n) : NS A (n + 1) where
  val := fun k => x.val (codegen i k)
  zero_eq := by
    have h0 : codegen i ⟨0, Nat.zero_lt_succ (n + 1)⟩ = ⟨0, Nat.zero_lt_succ n⟩ := by
      simp [codegen]
    rw [h0, x.zero_eq]

def nerve (A : Type) [AddCommGroup A] : PointedKan where
  obj := NS A
  face := nsFace
  degen := nsDegen
  face_face := by
    intro n i j x hij
    apply ns_ext
    have hco : ∀ k : Fin (n + 1),
        coface ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (coface i k) =
        coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ (coface j k) := by
      intro k
      apply Fin.ext
      simp only [coface]
      by_cases h1 : k.val < i.val <;> by_cases h2 : k.val < j.val
      · simp [h1, h2, show k.val < j.val + 1 by omega]
      · omega
      · simp [h1, h2, show k.val + 1 < j.val + 1 by omega]
      · simp [h1, h2, show ¬(k.val + 1 < j.val + 1) by omega, show ¬(k.val + 1 < i.val) by omega]
    funext k
    simp only [nsFace]
    rw [hco k, hco ⟨0, Nat.zero_lt_succ n⟩]
    abel
  face_degen_eq := by
    intro n i x
    apply ns_ext
    funext k
    have hcd : codegen i (coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ k) = k := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases hk : k.val < i.val
      · simp [hk, Nat.le_of_lt hk]
      · simp [hk, show ¬(k.val + 1 ≤ i.val) by omega]
    have hcd0 : codegen i (coface ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ ⟨0, Nat.zero_lt_succ n⟩) =
        ⟨0, Nat.zero_lt_succ n⟩ := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases h0i : 0 < i.val
      · simp [h0i]
      · have hi0 : i.val = 0 := by omega
        simp [hi0]
    simp only [nsFace, nsDegen]
    rw [hcd, hcd0, x.zero_eq, sub_zero]
  face_degen_succ := by
    intro n i x
    apply ns_ext
    funext k
    have hcd : codegen i (coface ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ k) = k := by
      apply Fin.ext
      simp only [coface, codegen]
      by_cases hk : k.val < i.val + 1
      · simp [hk, Nat.le_of_lt_succ hk]
      · simp [hk, show ¬(k.val + 1 ≤ i.val) by omega]
    have hcd0 : codegen i (coface ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ n⟩) =
        ⟨0, Nat.zero_lt_succ n⟩ := by
      apply Fin.ext
      simp only [coface, codegen]
      simp
    simp only [nsFace, nsDegen]
    rw [hcd, hcd0, x.zero_eq, sub_zero]
  pt := ⟨fun _ => 0, rfl⟩
  fill2_0 := by
    intro e1 e2 _
    refine ⟨⟨fun k => if k.val = 0 then 0 else if k.val = 1 then e2.val ⟨1, by omega⟩ else e1.val ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
    · apply ns_ext; funext k; match k with
      | ⟨0, _⟩ => simp only [nsFace, coface]; simp; exact e1.zero_eq.symm
      | ⟨1, _⟩ => simp [nsFace, coface]
    · apply ns_ext; funext k; match k with
      | ⟨0, _⟩ => simp only [nsFace, coface]; simp; exact e2.zero_eq.symm
      | ⟨1, _⟩ => simp [nsFace, coface]
  fill2_1 := by
    intro e0 e2 _
    refine ⟨⟨fun k => if k.val = 0 then 0 else if k.val = 1 then e2.val ⟨1, by omega⟩ else e2.val ⟨1, by omega⟩ + e0.val ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
    · apply ns_ext; funext k; match k with
      | ⟨0, _⟩ => simp only [nsFace, coface]; simp; exact e0.zero_eq.symm
      | ⟨1, _⟩ => simp [nsFace, coface]
    · apply ns_ext; funext k; match k with
      | ⟨0, _⟩ => simp only [nsFace, coface]; simp; exact e2.zero_eq.symm
      | ⟨1, _⟩ => simp [nsFace, coface]
  fill2_2 := by
    intro e0 e1 _
    refine ⟨⟨fun k => if k.val = 0 then 0 else if k.val = 1 then e1.val ⟨1, by omega⟩ - e0.val ⟨1, by omega⟩ else e1.val ⟨1, by omega⟩, rfl⟩, ?_, ?_⟩
    · apply ns_ext; funext k; match k with
      | ⟨0, _⟩ => simp only [nsFace, coface]; simp; exact e0.zero_eq.symm
      | ⟨1, _⟩ => simp [nsFace, coface]
    · apply ns_ext; funext k; match k with
      | ⟨0, _⟩ => simp only [nsFace, coface]; simp; exact e1.zero_eq.symm
      | ⟨1, _⟩ => simp [nsFace, coface]

end OMA.P377568

namespace OMA.P377568

def nmap {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) : PointedMap (nerve A) (nerve B) where
  toFun := fun n x => (⟨fun k => φ ((x : NS A n).val k), by rw [x.zero_eq, map_zero]⟩ : NS B n)
  map_face := by
    intro n i x
    apply ns_ext; funext k
    show φ (x.val _ - x.val _) = φ (x.val _) - φ (x.val _)
    rw [map_sub]
  map_degen := fun _ _ => rfl
  map_pt := by
    apply ns_ext; funext k
    show φ 0 = 0
    exact map_zero φ

def toBZ {A : Type} [AddCommGroup A] (φ : A →+ Int) : PointedMap (nerve A) BZ where
  toFun := fun n x => (⟨fun k => φ ((x : NS A n).val k), by rw [x.zero_eq, map_zero]⟩ : BZSimplex n)
  map_face := by
    intro n i x
    show (⟨_, _⟩ : BZSimplex n) = ⟨_, _⟩
    congr 1; funext k
    show φ (x.val _ - x.val _) = φ (x.val _) - φ (x.val _)
    rw [map_sub]
  map_degen := fun _ _ => rfl
  map_pt := by
    show (⟨_, _⟩ : BZSimplex 0) = ⟨_, _⟩
    congr 1; funext k
    show φ 0 = 0
    exact map_zero φ

def ZDom : IntDomain where
  carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := fun a b c => Int.add_assoc a b c
  zero_add := fun a => Int.zero_add a
  add_zero := fun a => Int.add_zero a
  add_left_neg := fun a => Int.add_left_neg a
  add_comm := fun a b => Int.add_comm a b
  mul_assoc := fun a b c => Int.mul_assoc a b c
  one_mul := fun a => Int.one_mul a
  mul_one := fun a => Int.mul_one a
  mul_comm := fun a b => Int.mul_comm a b
  left_distrib := fun a b c => Int.mul_add a b c
  zero_ne_one := by decide
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h

abbrev SX (X : MotSpace) : Type := Pi0 (X.eval ZDom)

def pi0map {K L : PointedKan} (φ : PointedMap K L) : Pi0 K → Pi0 L :=
  Quot.lift (fun x => Quot.mk _ (φ.toFun 0 x)) (by
    intro x y ⟨e, h1, h0⟩
    apply Quot.sound
    exact ⟨φ.toFun 1 e, by rw [← φ.map_face, h1], by rw [← φ.map_face, h0]⟩)

noncomputable def aug (S : Type) : (S →₀ Int) →+ (Unit →₀ Int) :=
  Finsupp.mapDomain.addMonoidHom (fun _ => ())

abbrev AX (X : MotSpace) : Type := (aug (SX X)).ker

noncomputable def amapS {S S' : Type} (h : S → S') : (aug S).ker →+ (aug S').ker where
  toFun := fun a => ⟨Finsupp.mapDomain h a.1, by
    have ha : Finsupp.mapDomain (fun _ => ()) a.1 = 0 := a.2
    show Finsupp.mapDomain (fun _ => ()) (Finsupp.mapDomain h a.1) = 0
    rw [← Finsupp.mapDomain_comp]; exact ha⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' := by intro a b; apply Subtype.ext; simp [Finsupp.mapDomain_add]

noncomputable def realizeMap' {X Y : MotSpace} (f : MotMap X Y) : PointedMap (nerve (AX X)) (nerve (AX Y)) :=
  nmap (amapS (pi0map (f.app ZDom)))

def unitNeg : Units ZDom := ⟨(-1 : Int), (-1 : Int), by show (-1 : Int) * -1 = 1; decide⟩

def negPt : SX GmMot := Quot.mk (PathRel (GmMot.eval ZDom)) (show (GmMot.eval ZDom).obj 0 from unitNeg)

def onePt : SX GmMot := Quot.mk (PathRel (GmMot.eval ZDom)) (show (GmMot.eval ZDom).obj 0 from Units.one ZDom)

def unitVal : SX GmMot → Int := Quot.lift (fun u : Units ZDom => (u.val : Int)) (by
  intro x y ⟨e, h1, h0⟩
  have h1' : e = x := h1
  have h0' : e = y := h0
  rw [← h1', ← h0'])

theorem neg_ne_one : negPt ≠ onePt := by
  intro h
  have := congrArg unitVal h
  exact absurd this (by show ¬ ((-1 : Int) = 1); decide)

noncomputable def phiGm : AX GmMot →+ Int :=
  (Finsupp.applyAddHom negPt).comp (AddSubgroup.subtype _)

theorem ax_pt_subsingleton (a : AX ptMot) : a = 0 := by
  apply Subtype.ext
  have ha : Finsupp.mapDomain (fun _ => ()) a.1 = 0 := a.2
  have hinj : Function.Injective (fun _ : SX ptMot => ()) := by
    intro x y _
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  apply Finsupp.mapDomain_injective hinj
  rw [ha]; simp

noncomputable def theRealization : ComplexRealization where
  realizeObj := fun X => nerve (AX X)
  realizeMap := fun f => realizeMap' f
  realize_id := by
    intro X n x
    apply ns_ext; funext k
    show (amapS (pi0map ((MotMap.id X).app ZDom))) (x.val k) = x.val k
    apply Subtype.ext
    show Finsupp.mapDomain _ (x.val k).1 = (x.val k).1
    have : pi0map ((MotMap.id X).app ZDom) = id := by
      funext s; induction s using Quot.ind; rfl
    rw [this, Finsupp.mapDomain_id]
  realize_comp := by
    intro X Y Z g f n x
    apply ns_ext; funext k
    show (amapS (pi0map ((MotMap.comp g f).app ZDom))) (x.val k) =
      amapS (pi0map (g.app ZDom)) (amapS (pi0map (f.app ZDom)) (x.val k))
    apply Subtype.ext
    show Finsupp.mapDomain _ (x.val k).1 = Finsupp.mapDomain _ (Finsupp.mapDomain _ (x.val k).1)
    have : pi0map ((MotMap.comp g f).app ZDom) = pi0map (g.app ZDom) ∘ pi0map (f.app ZDom) := by
      funext s; induction s using Quot.ind; rfl
    rw [this, Finsupp.mapDomain_comp]
  realize_pt := by
    constructor
    · intro x y
      induction x using Quot.ind
      induction y using Quot.ind
      exact congrArg _ (ns0_eq _ _)
    · intro a b
      induction a using Quot.ind with
      | mk a =>
      induction b using Quot.ind with
      | mk b =>
      congr 1
      cases a with
      | mk ea _ _ =>
      cases b with
      | mk eb _ _ =>
      have : ea = eb := by
        apply ns_ext; funext k
        rw [ax_pt_subsingleton ((ea : NS _ 1).val k), ax_pt_subsingleton ((eb : NS _ 1).val k)]
      subst this; rfl
  realize_Gm_to_BZ := toBZ phiGm
  realize_Gm_pi1_surj := by
    intro z
    induction z using Quot.ind with
    | mk γ =>
    let kk : Int := (γ.edge : BZSimplex 1).val ⟨1, by omega⟩
    let v : AX GmMot := ⟨Finsupp.single negPt kk - Finsupp.single onePt kk, by
      show Finsupp.mapDomain _ _ = 0
      rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single, sub_self]⟩
    let ed : NS (AX GmMot) 1 := ⟨fun j => if j.val = 0 then 0 else v, by simp⟩
    let lp : Loop (nerve (AX GmMot)) := ⟨ed, ns0_eq _ _, ns0_eq _ _⟩
    refine ⟨Quot.mk _ lp, ?_⟩
    show Quot.mk _ (mapLoop (toBZ phiGm) lp) = Quot.mk _ γ
    congr 1
    cases γ with
    | mk eg _ _ =>
    have : (mapLoop (toBZ phiGm) lp).edge = eg := by
      show (⟨_, _⟩ : BZSimplex 1) = eg
      cases eg with
      | mk val z0 =>
      congr 1
      funext j
      match j with
      | ⟨0, _⟩ =>
        show phiGm (if (0 : Nat) = 0 then 0 else v) = val ⟨0, _⟩
        rw [if_pos rfl, map_zero, z0]
      | ⟨1, _⟩ =>
        show phiGm (if (1 : Nat) = 0 then 0 else v) = val ⟨1, _⟩
        simp only [one_ne_zero, if_false]
        show (Finsupp.single negPt kk - Finsupp.single onePt kk : SX GmMot →₀ Int) negPt = _
        rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne neg_ne_one, sub_zero]
    cases hm : mapLoop (toBZ phiGm) lp with
    | mk e' _ _ =>
    rw [hm] at this
    subst this; rfl

end OMA.P377568

theorem OMA.solution : type_of% @OMA.S_mo_377568.main :=
  ⟨OMA.P377568.part1, OMA.P377568.part2, OMA.P377568.part3, OMA.P377568.part4,
    fun T => ⟨_, _, _, _, _, OMA.P377568.part3, OMA.P377568.part4 T⟩,
    ⟨OMA.P377568.theRealization⟩⟩

