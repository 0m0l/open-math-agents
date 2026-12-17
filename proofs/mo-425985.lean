import OMAStatements.S_mo_425985
import Mathlib.Logic.Function.Basic

open OMA.S_mo_425985

namespace TateProof

lemma az (G : AbGrp) (x : G.carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

lemma cancel (G : AbGrp) (x y : G.carrier)
    (h : G.zero = G.add x (G.neg y)) : x = y := by
  have e := congrArg (fun z => G.add z y) h
  rw [G.zero_add, G.add_assoc, G.add_comm (G.neg y), G.add_neg_cancel, az] at e
  exact e.symm

variable (M : MixedComplex) {i j l : Int}

lemma cz (h : i = j) : mCast M h (M.obj i).zero = (M.obj j).zero := by
  cases h
  rfl

lemma cc (h : i = j) (g : j = l) (x : (M.obj i).carrier) :
    mCast M g (mCast M h x) = mCast M (h.trans g) x := by
  cases h
  rfl

lemma dc (h : i = j) (x : (M.obj i).carrier) :
    M.d j (mCast M h x) = mCast M (congrArg (· - 1) h) (M.d i x) := by
  cases h
  rfl

lemma bc (h : i = j) (x : (M.obj i).carrier) :
    M.B j (mCast M h x) = mCast M (congrArg (· + 1) h) (M.B i x) := by
  cases h
  rfl

lemma cross (x : (M.obj i).carrier) (h : i + 1 - 1 = j) (g : i - 1 + 1 = j) :
    (M.obj j).add (mCast M h (M.d _ (M.B i x)))
      (mCast M g (M.B _ (M.d i x))) = (M.obj j).zero := by
  have e : j = i := by omega
  revert h g
  rw [e]
  intro h g
  exact M.dB_anticomm i x

lemma square (n : Int) (x : TateChain M n) :
    tateDiff M (n - 1) (tateDiff M n x) = tateZero M _ := by
  funext k
  simp only [tateDiff, tateZero, M.d_add, M.B_add, dc, bc, cc,
    M.d_sq, M.B_sq, cz, AbGrp.zero_add, az, cross]

lemma dz (n : Int) : M.d n (M.obj n).zero = (M.obj (n-1)).zero := by
  have a := M.d_add n (M.obj n).zero (M.obj n).zero
  rw [AbGrp.zero_add] at a
  have b := congrArg (fun z => (M.obj (n-1)).add z
    ((M.obj _).neg (M.d n (M.obj n).zero))) a
  rw [AbGrp.add_assoc, AbGrp.add_neg_cancel, az] at b
  exact b.symm

variable (ht : HasTrivialAction M)
include ht

lemma diff (n : Int) (x : TateChain M n) (k : Int) :
    tateDiff M n x k = mCast M (show n + 2*k - 1 = n - 1 + 2*k by omega)
      (M.d _ (x k)) := by
  unfold HasTrivialAction at ht
  simp only [tateDiff, ht, cz, az]

lemma coord (n : Int) (x : TateChain M n) (k : Int)
    (h : tateDiff M n x k = (M.obj (n - 1 + 2*k)).zero) :
    M.d _ (x k) = (M.obj (n + 2*k - 1)).zero := by
  rw [diff M ht] at h
  have e := congrArg (mCast M (show n - 1 + 2*k = n + 2*k - 1 by omega)) h
  rw [cc, cz] at e
  exact e

lemma liftCycle (n p : Int) (x : TateChain M n) (hx : IsSpecCycle M n p 1 x) :
    ∃ y : TateChain M n, InFilt M n p y ∧
      InFilt M n (p + 1) (tateAdd M n x (tateNeg M n y)) ∧
      tateDiff M n y = tateZero M _ ∧ ∀ r, IsSpecCycle M n p r y := by
  let y : TateChain M n := fun k => if k < p + 1 then x k else (M.obj _).zero
  have fy : InFilt M n p y := by
    intro k hk
    exact (if_pos (show k < p + 1 by omega)).trans (hx.1 k hk)
  have dy : tateDiff M n y = tateZero M _ := by
    funext k
    by_cases h : k < p + 1
    · rw [diff M ht]
      simp only [y, if_pos h, coord M ht n x k (hx.2 k h), cz, tateZero]
    · rw [diff M ht]
      simp only [y, if_neg h, dz, cz, tateZero]
  refine ⟨y, fy, ?_, dy, fun r => ⟨fy, ?_⟩⟩
  · intro k hk
    simp only [tateAdd, tateNeg, y, if_pos hk, AbGrp.add_neg_cancel]
  · rw [dy]
    exact fun _ _ => rfl

omit ht in
def spike (n k : Int) (x : (M.obj (n + 2*k)).carrier) : TateChain M n :=
  fun j => if h : j = k then mCast M (by rw [h]) x else (M.obj _).zero

omit ht in
lemma atSpike (n k : Int) (x : (M.obj (n + 2*k)).carrier) :
    spike M n k x k = x := by
  unfold spike
  rw [dif_pos rfl]
  rfl

lemma surj (n k : Int) :
    ∃ π : TateHomology M n → ChainHomology M (n + 2*k), Function.Surjective π := by
  let f : TateCycle M n → ChainCycle M (n + 2*k) :=
    fun x => ⟨x.val k, coord M ht n x.val k (congrFun x.property k)⟩
  have respect : ∀ x y, TateHomRel M n x y →
      Quot.mk (ChainHomRel M (n + 2*k)) (f x) = Quot.mk _ (f y) := by
    rintro x y ⟨b, hb⟩
    apply Quot.sound
    refine ⟨mCast M (show n+1+2*k = n+2*k+1 by omega) (b k), ?_⟩
    have e := congrFun hb k
    simp only [diff M ht, cc, tateAdd, tateNeg] at e
    rw [dc, cc]
    exact e
  refine ⟨Quot.lift (fun x => Quot.mk _ (f x)) respect, ?_⟩
  intro c
  induction c using Quot.inductionOn with
  | _ x =>
    have h : tateDiff M n (spike M n k x.val) = tateZero M _ := by
      funext j
      rw [diff M ht]
      by_cases e : j = k
      · subst j
        rw [atSpike, x.property, cz]
        rfl
      · simp only [spike, dif_neg e, dz, cz, tateZero]
    refine ⟨Quot.mk _ ⟨_, h⟩, ?_⟩
    change Quot.mk _ (f ⟨_, h⟩) = Quot.mk _ x
    exact congrArg (Quot.mk _) (Subtype.ext (atSpike M n k x.val))

omit ht

variable (A : AbGrp)

lemma emD (n : Int) (x : TateChain (emMixed A) n) :
    tateDiff (emMixed A) n x = tateZero _ _ := by
  funext k
  rw [diff _ (show HasTrivialAction (emMixed A) from fun _ _ => rfl)]
  exact cz (emMixed A) _

def rep (n : Int) : TateHomology (emMixed A) n → TateChain (emMixed A) n :=
  Quot.lift (fun x : TateCycle (emMixed A) n => x.val) (by
    rintro x y ⟨b, hb⟩
    rw [emD] at hb
    funext j
    have e := congrFun hb j
    simp only [tateZero, cz, tateAdd, tateNeg] at e
    exact cancel _ _ _ e)

lemma uniqueOff (i : Int) (hi : i ≠ 0) (x y : ((emMixed A).obj i).carrier) :
    x = y := by
  revert x y
  change ∀ x y : (emObj A i).carrier, x = y
  unfold emObj
  rw [if_neg hi]
  exact fun x y => Subsingleton.elim (α := Unit) x y

lemma even (k : Int) :
    ∃ (f : TateHomology (emMixed A) (2*k) → A.carrier)
      (g : A.carrier → TateHomology (emMixed A) (2*k)),
      (∀ a, f (g a) = a) ∧ ∀ c, g (f c) = c := by
  let E := emMixed A
  have h : 2*k + 2*(-k) = 0 := by omega
  let s : A.carrier → TateChain E (2*k) :=
    fun a => spike E (2*k) (-k) (mCast E h.symm a)
  refine ⟨fun c => mCast E h (rep A _ c (-k)),
    fun a => Quot.mk _ ⟨s a, emD A _ _⟩, ?_, ?_⟩
  · intro a
    change mCast E h (s a (-k)) = a
    unfold s
    rw [atSpike]
    exact cc E h.symm h a
  · intro c
    induction c using Quot.inductionOn with
    | _ x =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      funext j
      change s (mCast E h (x.val (-k))) j = x.val j
      by_cases hj : j = -k
      · subst j
        unfold s
        rw [atSpike, cc]
        rfl
      · exact uniqueOff A _ (by omega) _ _

lemma odd (k : Int) (c : TateHomology (emMixed A) (2*k+1)) :
    c = tateHomZero _ _ := by
  induction c using Quot.inductionOn with
  | _ x =>
    unfold tateHomZero
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    funext j
    exact uniqueOff A _ (by omega) _ _

def pair : AbGrp where
  carrier := Int × Int
  zero := (0,0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  add_comm x y := Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_assoc x y z := Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add x := Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_neg_cancel x := by simp; omega

def constant (_n : Int) := pair

lemma constantZero {i j : Int} (h : i = j) :
    (h ▸ (constant i).zero : (constant j).carrier) = (constant j).zero := by
  cases h
  rfl

def free : MixedComplex where
  obj := constant
  d _ _ := (0,0)
  d_add _ _ _ := rfl
  d_sq _ _ := rfl
  B _ x := (0,x.1)
  B_add _ _ _ := rfl
  B_sq _ _ := rfl
  dB_anticomm n x := by
    exact congrArg₂ (constant n).add (constantZero (Int.add_sub_cancel n 1))
      (constantZero (Int.sub_add_cancel n 1))

lemma fc (h : i = j) (x : (free.obj i).carrier) : mCast free h x = (show pair.carrier from x) := by
  cases h
  rfl

lemma fd (n : Int) (x : TateChain free n) (k : Int) :
    tateDiff free n x k = (0, (x (k-1)).1) := by
  unfold tateDiff
  rw [fc, fc]
  exact pair.zero_add _

def readChain : ChainHomology free 0 → pair.carrier :=
  Quot.lift (fun x : ChainCycle free 0 => x.val) (by
    rintro x y ⟨b, hb⟩
    rw [fc] at hb
    exact cancel pair _ _ hb)

lemma nonzero : ∃ c : ChainHomology free 0, c ≠ chainHomZero free 0 := by
  refine ⟨Quot.mk _ ⟨(1,0), rfl⟩, fun h => ?_⟩
  have e := congrArg readChain h
  exact (by decide : ((1,0) : Int × Int) ≠ (0,0)) e

lemma acyclic (n : Int) (c : TateHomology free n) : c = tateHomZero free n := by
  induction c using Quot.inductionOn with
  | _ x =>
    unfold tateHomZero
    apply Quot.sound
    refine ⟨fun j => ((x.val (j+1)).2, 0), ?_⟩
    funext k
    have e := congrFun x.property (k+1)
    rw [fd, Int.add_sub_cancel] at e
    have a : (x.val k).1 = 0 := congrArg Prod.snd e
    erw [fd, fc]
    change ((0, (x.val (k-1+1)).2) : Int × Int) =
      ((x.val k).1 + -0, (x.val k).2 + -0)
    erw [Int.sub_add_cancel, a]
    simp

end TateProof

open TateProof

theorem OMA.solution : type_of% @OMA.S_mo_425985.main := by
  refine ⟨square, fun M h => ⟨liftCycle M h, ?_⟩,
    fun A k => ⟨even A k, odd A k⟩, free, ?_, nonzero, acyclic⟩
  · intro n k
    obtain ⟨π, hp⟩ := surj M h n k
    exact ⟨π, fun c => Classical.choose (hp c), fun c => Classical.choose_spec (hp c),
      fun j _ _ => ⟨fun _ => chainHomZero M (n + 2*j), rfl⟩⟩
  · intro h
    exact (by decide : ((0,1) : Int × Int) ≠ (0,0)) (h 0 (1,0))
