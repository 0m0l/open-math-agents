import OMAStatements.S_mo_79821
import Mathlib

-- Problem: mo-79821
-- Upstream: https://mathoverflow.net/questions/79821
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_79821
open OMA.S_mo_79821

variable {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M} {φ : LinearFunc M}

lemma cancel {a b c : R.Carrier} (h : R.add a c = R.add b c) : a = b := by
  have t := congrArg (fun z => R.add z (R.neg c)) h
  simpa only [R.add_assoc, R.add_neg, R.add_zero] using t

lemma fzero (f : LinearFunc M) : f.toFun M.zero = R.zero := by
  apply cancel (c := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, R.zero_add]

lemma diff (f : LinearFunc M) (b x y : M.Carrier) :
    f.toFun (M.mul b (M.add x (M.neg y))) = R.zero ↔
      f.toFun (M.mul b x) = f.toFun (M.mul b y) := by
  have hz : f.toFun (M.mul b M.zero) = R.zero := by
    apply cancel (c := f.toFun (M.mul b M.zero))
    rw [← f.map_add, ← M.left_distrib, M.zero_add, R.zero_add]
  have hh := hz
  rw [← M.add_neg y, M.left_distrib, f.map_add] at hh
  rw [M.left_distrib, f.map_add]
  exact ⟨fun h => cancel (h.trans hh.symm), fun h => h.symm ▸ hh⟩

lemma eqdiff {x y : M.Carrier} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have t := congrArg (fun z => M.add z y) h
  simpa only [M.add_assoc, M.add_comm (M.neg y) y, M.add_neg, M.add_zero, M.zero_add] using t

lemma sep (hf : IsFaithfulOn A φ) {x y} (hx : A.mem x) (hy : A.mem y)
    (h : ∀ b, A.mem b → φ.toFun (M.mul b x) = φ.toFun (M.mul b y)) : x = y :=
  eqdiff (hf _ (A.add_mem hx (A.neg_mem hy)) fun _ hb =>
    (diff φ _ _ _).mpr (h _ (A.star_mem hb)))

lemma test {E : CondExp M A} (hp : PreservesState E φ) (x b) (hb : A.mem b) :
    φ.toFun (M.mul b (E.toFun x)) = φ.toFun (M.mul b x) := by
  rw [← E.bimod_left b x hb, hp]

lemma restr (hf : IsFaithful φ) {E : CondExp M A} (hp : PreservesState E φ) :
    IsFaithfulOn A φ := by
  intro a ha h
  apply hf
  intro y
  rw [← hp, E.bimod_right _ _ ha, E.preserves_star]
  exact h _ (E.range_mem y)

lemma uniq (hf : IsFaithful φ) (E F : CondExp M A) (he : PreservesState E φ)
    (hg : PreservesState F φ) (x) : E.toFun x = F.toFun x :=
  sep (restr hf he) (E.range_mem x) (F.range_mem x) fun b hb =>
    (test he x b hb).trans (test hg x b hb).symm

lemma central (ab : IsAbelianSub A) (E : CondExp M A) (he : PreservesState E φ)
    (a) (ha : A.mem a) : InCentralizer φ a := by
  intro x
  rw [← test he x a ha, ab _ _ ha (E.range_mem x), ← E.bimod_right _ _ ha, he]

lemma fixed (hf : IsFaithful φ) (s : ModularAut M φ) (a) :
    InCentralizer φ a ↔ s.toFun a = a := by
  constructor
  · intro h
    apply eqdiff
    apply hf
    intro b
    rw [diff, ← s.kms, h]
  · intro h x
    rw [s.kms, h]

lemma extendState (ab : IsAbelianSub A) (E : CondExp M A) (ψ : LinearFunc M)
    (he : IsFaithfulCondExp E) (hf : IsFaithfulOn A ψ) :
    ∃ f : LinearFunc M, IsFaithful f ∧ PreservesState E f ∧
      ∀ a, A.mem a → InCentralizer f a := by
  let f : LinearFunc M := {
    toFun := fun x => ψ.toFun (E.toFun x)
    map_add := by intros; rw [E.map_add, ψ.map_add]
    map_smul := by intros; rw [E.map_smul, ψ.map_smul] }
  have hp : PreservesState E f := fun x => congrArg ψ.toFun (E.idemp _ (E.range_mem x))
  refine ⟨f, ?_, hp, central ab E hp⟩
  intro x hx
  apply he
  intro y
  apply hf _ (E.range_mem _)
  intro b hb
  rw [← E.bimod_left _ _ (A.star_mem hb), ← M.mul_assoc, ← M.star_mul]
  exact hx _

lemma project (hf : IsFaithfulOn A φ) (her : IsHermitian φ)
    (cen : ∀ a, A.mem a → InCentralizer φ a) (P : OrthProjData M A φ) :
    ∃ E : CondExp M A, PreservesState E φ ∧ ∀ x, E.toFun x = P.proj x := by
  have t (x b) (hb : A.mem b) :
      φ.toFun (M.mul b (P.proj x)) = φ.toFun (M.mul b x) := by
    have h := (diff φ _ _ _).mp (P.orth x _ (A.star_mem hb))
    rw [M.star_star] at h
    exact h.symm
  have check (x y) (hy : A.mem y)
      (h : ∀ b, A.mem b → φ.toFun (M.mul b x) = φ.toFun (M.mul b y)) :
      P.proj x = y :=
    sep hf (P.proj_mem x) hy fun b hb => (t x b hb).trans (h b hb)
  have flip (x b) (hb : A.mem b) :
      φ.toFun (M.mul b (M.star x)) = φ.toFun (M.mul (M.star b) x) := by
    rw [← her (M.mul b _), M.star_mul, M.star_star, ← cen _ (A.star_mem hb)]
  refine ⟨{
    toFun := P.proj
    range_mem := P.proj_mem
    idemp := fun a ha => check a a ha fun _ _ => rfl
    map_add := ?_
    map_smul := ?_
    bimod_left := ?_
    bimod_right := ?_
    preserves_star := ?_ }, ?_, fun _ => rfl⟩
  · intro x y
    apply check _ _ (A.add_mem (P.proj_mem _) (P.proj_mem _))
    intro b hb
    rw [M.left_distrib, M.left_distrib, φ.map_add, φ.map_add, t x b hb, t y b hb]
  · intro r x
    apply check _ _ (A.smul_mem r (P.proj_mem _))
    intro b hb
    rw [M.smul_mul_right, M.smul_mul_right, φ.map_smul, φ.map_smul, t x b hb]
  · intro a x ha
    apply check _ _ (A.mul_mem ha (P.proj_mem _))
    intro b hb
    rw [← M.mul_assoc, ← M.mul_assoc, t x _ (A.mul_mem hb ha)]
  · intro x a ha
    apply check _ _ (A.mul_mem (P.proj_mem _) ha)
    intro b hb
    rw [← M.mul_assoc, ← M.mul_assoc, ← cen a ha, ← cen a ha (M.mul b (P.proj x)),
      ← M.mul_assoc, ← M.mul_assoc, t x _ (A.mul_mem ha hb)]
  · intro x
    apply check _ _ (A.star_mem (P.proj_mem _))
    intro b hb
    rw [flip x b hb, flip _ b hb, t x _ (A.star_mem hb)]
  · intro x
    simpa only [M.one_mul] using t x _ A.one_mem

lemma diagonal : IsMasa diagSub := by
  constructor
  · intro x y hx hy
    simp only [mat2Alg, mat2Mul, hx.1, hx.2, hy.1, hy.2, Rat.mul_zero, Rat.mul_comm]
  · intro x h
    have e := h (Mat2.mk 1 0 0 0) ⟨rfl, rfl⟩
    simp only [mat2Alg, mat2Mul, Mat2.mk.injEq, Rat.zero_mul, Rat.mul_zero,
      Rat.one_mul, Rat.mul_one, Rat.add_zero] at e
    exact ⟨e.2.1, e.2.2.1.symm⟩

lemma symmetric : IsMasa symOffSub := by
  constructor
  · intro x y hx hy
    simp only [mat2Alg, mat2Mul, hx.1, hx.2, hy.1, hy.2, Rat.mul_comm, Rat.add_comm]
  · intro x h
    have e := h (Mat2.mk 0 1 1 0) ⟨rfl, rfl⟩
    simp only [mat2Alg, mat2Mul, Mat2.mk.injEq, Rat.zero_mul, Rat.mul_zero,
      Rat.one_mul, Rat.mul_one, Rat.add_zero, Rat.zero_add] at e
    exact ⟨e.2.1.symm, e.1.symm⟩

def diagE : CondExp mat2Alg diagSub where
  toFun := fun x => Mat2.mk x.a 0 0 x.d
  range_mem := fun _ => ⟨rfl, rfl⟩
  idemp := by
    intro x h
    change Mat2.mk x.a 0 0 x.d = x
    have t : Mat2.mk x.a x.b x.c x.d = x := rfl
    simp only [h.1, h.2] at t
    exact t
  map_add := by intros; simp only [mat2Alg, mat2Add, Rat.add_zero]
  map_smul := fun (r : Rat) x => by simp only [mat2Alg, mat2Smul, Rat.mul_zero]
  bimod_left := by
    intro a x h
    simp only [mat2Alg, mat2Mul, h.1, h.2, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  bimod_right := by
    intro x a h
    simp only [mat2Alg, mat2Mul, h.1, h.2, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  preserves_star := fun _ => rfl

lemma mlc (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

lemma twice (x : Rat) : 1 / 2 * x + 1 / 2 * x = x := by
  rw [← Rat.add_mul, show (1 / 2 + 1 / 2 : Rat) = 1 by
    rw [Rat.div_def, ← Rat.add_mul, show (1 + 1 : Rat) = 2 from (Rat.natCast_add 1 1).symm,
      Rat.mul_inv_cancel 2 (by decide)], Rat.one_mul]

def avg (x y : Rat) := 1 / 2 * x + 1 / 2 * y

def symE : CondExp mat2Alg symOffSub where
  toFun := fun x => Mat2.mk (avg x.a x.d) (avg x.b x.c) (avg x.b x.c) (avg x.a x.d)
  range_mem := fun _ => ⟨rfl, rfl⟩
  idemp := by
    intro x h
    change Mat2.mk (avg x.a x.d) (avg x.b x.c) (avg x.b x.c) (avg x.a x.d) = x
    have t : Mat2.mk x.a x.b x.c x.d = x := rfl
    simp only [avg, h.1, h.2, twice] at t ⊢
    exact t
  map_add := by
    intros
    simp only [mat2Alg, mat2Add, avg, Rat.mul_add, Rat.add_assoc, Rat.add_left_comm]
  map_smul := fun (r : Rat) x => by
    simp only [mat2Alg, mat2Smul, avg, Rat.mul_add, mlc]
  bimod_left := by
    intro a x h
    simp only [mat2Alg, mat2Mul, avg, h.1, h.2, Rat.mul_add, Rat.add_mul,
      Rat.mul_assoc, Rat.mul_comm, mlc, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
  bimod_right := by
    intro x a h
    simp only [mat2Alg, mat2Mul, avg, h.1, h.2, Rat.mul_add, Rat.add_mul,
      Rat.mul_assoc, Rat.mul_comm, mlc, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
  preserves_star := by
    intro x
    simp only [mat2Alg, mat2Star, avg, Rat.add_comm]

lemma trPres : PreservesState symE trState := by
  intro x
  change (1 / 2 : Rat) * (avg x.a x.d + avg x.a x.d) = 1 / 2 * (x.a + x.d)
  unfold avg
  rw [← Rat.mul_add, twice]

lemma nz (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro e
  apply ha
  exact (Rat.div_mul_cancel hb).symm.trans ((congrArg (fun z => z * b) e).trans (Rat.zero_mul b))

lemma trStateFaith : IsFaithful trState := by
  intro x h
  have ha := h (Mat2.mk 1 0 0 0)
  have hb := h (Mat2.mk 0 1 0 0)
  have hc := h (Mat2.mk 0 0 1 0)
  have hd := h (Mat2.mk 0 0 0 1)
  simp only [trState, mat2Alg, mat2Star, mat2Mul, ratRing, Rat.zero_mul,
    Rat.one_mul, Rat.add_zero, Rat.zero_add, Rat.mul_eq_zero] at ha hb hc hd
  change x = mat2Zero
  have t : Mat2.mk x.a x.b x.c x.d = x := rfl
  rw [ha.resolve_left (nz _ _ (by decide) (by decide)), hb.resolve_left (nz _ _ (by decide) (by decide)),
    hc.resolve_left (nz _ _ (by decide) (by decide)), hd.resolve_left (nz _ _ (by decide) (by decide))] at t
  exact t.symm

lemma powersStateFaith : IsFaithful powersState := by
  intro x h
  have ha := h (Mat2.mk 1 0 0 0)
  have hb := h (Mat2.mk 0 1 0 0)
  have hc := h (Mat2.mk 0 0 1 0)
  have hd := h (Mat2.mk 0 0 0 1)
  simp only [powersState, mat2Alg, mat2Star, mat2Mul, ratRing, Rat.zero_mul, Rat.mul_zero,
    Rat.one_mul, Rat.add_zero, Rat.zero_add, Rat.mul_eq_zero] at ha hb hc hd
  change x = mat2Zero
  have t : Mat2.mk x.a x.b x.c x.d = x := rfl
  rw [ha.resolve_left (nz _ _ (by decide) (by decide)), hb.resolve_left (nz _ _ (by decide) (by decide)),
    hc.resolve_left (nz _ _ (by decide) (by decide)), hd.resolve_left (nz _ _ (by decide) (by decide))] at t
  exact t.symm

lemma traceLaw : IsTracial trState := by
  intro x y
  simp only [trState, mat2Alg, mat2Mul, Rat.mul_comm, Rat.add_assoc,
    Rat.add_left_comm]
  rfl

lemma bad : ∃ a, symOffSub.mem a ∧ ¬ symOffSub.mem (powersModAut.toFun a) := by
  refine ⟨Mat2.mk 0 1 1 0, ⟨rfl, rfl⟩, fun h => ?_⟩
  have e : (1 / 2 : Rat) * 1 = 2 * 1 := h.2
  rw [Rat.mul_one, Rat.mul_one] at e
  have t : (1 / 2 : Rat) * 2 = 1 := Rat.div_mul_cancel (by decide)
  rw [e, show (2 * 2 : Rat) = 4 from (Rat.natCast_mul 2 2).symm] at t
  exact (by decide : (4 : Rat) ≠ 1) t

end OMA.Aux_mo_79821

open OMA.S_mo_79821 OMA.Aux_mo_79821

theorem OMA.solution : type_of% @OMA.S_mo_79821.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M A ab
    refine ⟨?_, extendState ab⟩
    intro f hf
    refine ⟨uniq hf, central ab, ?_⟩
    intro s
    refine ⟨fixed hf s, ?_⟩
    intro E hp
    refine ⟨fun a ha => (fixed hf s a).mp (central ab E hp a ha), ?_⟩
    intro x
    apply sep (restr hf hp) (E.range_mem _) (E.range_mem _)
    intro b hb
    rw [test hp _ b hb, test hp x b hb, ← s.kms, central ab E hp b hb x]
  · intro R M f hf ht
    exact ⟨fun s x => (fixed hf s x).mp (ht x), fun _ _ a _ => ht a⟩
  · intro R M A f _ hf ho her cen P
    obtain ⟨E, hp, he⟩ := project ho her cen P
    exact ⟨E, hp, he, fun F hg => uniq hf F E hg hp⟩
  · have hp : PreservesState diagE powersState := fun _ => rfl
    obtain ⟨a, ha, hn⟩ := bad
    have nc : ¬ InCentralizer powersState a := fun h =>
      hn (((fixed powersStateFaith powersModAut a).mp h).symm ▸ ha)
    refine ⟨diagonal, symmetric, trStateFaith, traceLaw, ⟨diagE, fun _ => rfl⟩,
      ⟨symE, trPres⟩, powersStateFaith, fun h => nc (h a), central diagonal.1 diagE hp,
      ⟨diagE, ?_, hp⟩, bad, ?_⟩
    · intro x hx
      apply powersStateFaith
      intro y
      rw [← hp, hx, fzero]
    · rintro ⟨E, he⟩
      exact nc (central symmetric.1 E he a ha)
