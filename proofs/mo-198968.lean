import OMAStatements.S_mo_198968
import Mathlib

open OMA.S_mo_198968

namespace Rigidity

variable {R : Type} [CommRing R] {L : LieAlg R}

abbrev groupOf (K : LieAlg R) : AddGroup K.carrier :=
  letI : Add K.carrier := ⟨K.add⟩
  letI : Neg K.carrier := ⟨K.neg⟩
  letI : Zero K.carrier := ⟨K.zero⟩
  AddGroup.ofRightAxioms K.add_assoc K.add_zero K.add_neg_cancel

abbrev modGroup (M : LieMod L) : AddGroup M.carrier :=
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  letI : Zero M.carrier := ⟨M.zero⟩
  AddGroup.ofRightAxioms M.add_assoc M.add_zero M.add_neg_cancel

lemma agree {S : L.carrier → Prop} (gen : LieGen L S)
    {B : Type} [AddGroup B] (f g : L.carrier → B)
    (hf : ∀ x y, f (L.add x y) = f x + f y)
    (hg : ∀ x y, g (L.add x y) = g x + g y)
    (hs : ∀ r x, f x = g x → f (L.smul r x) = g (L.smul r x))
    (hb : ∀ x y, f x = g x → f y = g y → f (L.bracket x y) = g (L.bracket x y))
    (h : ∀ s, S s → f s = g s) : ∀ x, f x = g x := by
  have z : f L.zero = g L.zero := by
    have aux (p : L.carrier → B) (hp : ∀ x y, p (L.add x y) = p x + p y) :
        p L.zero = 0 := by
      apply add_left_cancel (a := p L.zero)
      rw [← hp, L.add_zero, add_zero]
    exact (aux f hf).trans (aux g hg).symm
  refine gen { mem := fun x => f x = g x
               zero_mem := z
               add_mem := ?_
               neg_mem := ?_
               smul_mem := fun r {x} => hs r x
               bracket_mem := fun {x y} => hb x y } h
  · intro x y hx hy
    rw [hf, hg, hx, hy]
  · intro x hx
    apply add_left_cancel (a := f x)
    rw [← hf, hx, ← hg, L.add_neg_cancel, z]

lemma inner (M : LieMod L) (m : M.carrier) : IsCE1 M (fun x => M.act x m) :=
  ⟨fun x y => M.act_add_L x y m, fun r x => M.act_smul_L r x m,
   fun x y => M.act_bracket x y m⟩

lemma ceAgree (M : LieMod L) {S : L.carrier → Prop} (gen : LieGen L S)
    (f g : L.carrier → M.carrier) (hf : IsCE1 M f) (hg : IsCE1 M g)
    (h : ∀ s, S s → f s = g s) : ∀ x, f x = g x := by
  let _ := modGroup M
  apply agree gen f g hf.1 hg.1 _ _ h
  · intro r x hx
    rw [hf.2.1, hg.2.1, hx]
  · intro x y hx hy
    rw [hf.2.2, hg.2.2, hx, hy]

abbrev V := ℤ × ℤ × ℤ

def cross (x y : V) : V :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1, x.2.2 * y.1 - x.1 * y.2.2,
   x.1 * y.2.1 - x.2.1 * y.1)

def rot : LieAlg ℤ where
  carrier := V
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  bracket := cross
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ
  bracket_add_L := by intros; ext <;> simp [cross] <;> ring
  bracket_add_R := by intros; ext <;> simp [cross] <;> ring
  bracket_smul_L := by intros; ext <;> simp [cross] <;> ring
  bracket_smul_R := by intros; ext <;> simp [cross] <;> ring
  bracket_self := by intros; ext <;> simp [cross] <;> ring
  jacobi := by intros; ext <;> simp [cross] <;> ring

def adj : LieMod rot where
  carrier := V
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  act := cross
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ
  act_add_L := rot.bracket_add_L
  act_add_R := rot.bracket_add_R
  act_smul_L := rot.bracket_smul_L
  act_smul_R := rot.bracket_smul_R
  act_bracket := by
    change ∀ x y m : V, cross (cross x y) m = cross x (cross y m) + -cross y (cross x m)
    intros
    ext <;> simp [cross] <;> ring

def a : V := (1,0,0)
def b : V := (0,1,0)
def c : V := (0,0,1)

lemma deriv (d : V → V) (hd : IsCE1 adj d) : IsCE1Coboundary adj d := by
  have law : ∀ x y : V, d (cross x y) = cross x (d y) + -cross y (d x) := hd.2.2
  have h₁ := law b c
  have h₂ := law c a
  have h₃ := law a b
  rw [show cross b c = a by rfl] at h₁
  rw [show cross c a = b by rfl] at h₂
  rw [show cross a b = c by rfl] at h₃
  let m : V := (-(d b).2.2, (d a).2.2, -(d a).2.1)
  have basis : d a = cross a m ∧ d b = cross b m ∧ d c = cross c m := by
    simp [m, a, b, c, cross, Prod.ext_iff] at h₁ h₂ h₃ ⊢
    omega
  refine ⟨m, ?_⟩
  have add : ∀ x y : V, d (x + y) = d x + d y := hd.1
  have sm : ∀ (r : ℤ) (x : V), d (r • x) = r • d x := hd.2.1
  change ∀ x : V, d x = cross x m
  intro x
  have decomp : x.1 • a + x.2.1 • b + x.2.2 • c = x := by
    ext <;> simp [a,b,c]
  conv => lhs; rw [← decomp]
  rw [add, add, sm, sm, sm, basis.1, basis.2.1, basis.2.2]
  ext <;> simp [a,b,c,cross] <;> ring

abbrev Seq := ℕ → ℤ

def seqAlg : LieAlg ℤ where
  carrier := Seq
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  bracket := fun _ _ => 0
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ
  bracket_add_L := by intros; simp
  bracket_add_R := by intros; simp
  bracket_smul_L := by intros; simp
  bracket_smul_R := by intros; simp
  bracket_self := by intros; rfl
  jacobi := by intros; simp

def filt : SeparatedFilt seqAlg where
  inBall k x := ∀ n : ℕ, n < k → (x : Seq) n = 0
  zero_inBall := by intros; rfl
  neg_inBall := by
    intro k x hx n hn
    change -(x : Seq) n = 0
    rw [hx n hn, neg_zero]
  add_inBall := by
    intro k x y hx hy n hn
    change (x : Seq) n + (y : Seq) n = 0
    rw [hx n hn, hy n hn, add_zero]
  mono := fun h hx n hn => hx n (lt_of_lt_of_le hn h)
  separated := by
    intro x hx
    exact funext fun n => hx (n+1) n (Nat.lt_succ_self n)

def finiteSeq : LieSubalg seqAlg where
  mem x := ∃ k : ℕ, ∀ n ≥ k, (x : Seq) n = 0
  zero_mem := ⟨0, fun _ _ => rfl⟩
  add_mem := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨max i j, fun n hn => ?_⟩
    change (x : Seq) n + (y : Seq) n = 0
    rw [hi n (le_trans (le_max_left _ _) hn), hj n (le_trans (le_max_right _ _) hn), add_zero]
  neg_mem := by
    rintro x ⟨i, hi⟩
    refine ⟨i, fun n hn => ?_⟩
    change -(x : Seq) n = 0
    rw [hi n hn, neg_zero]
  smul_mem := by
    rintro r x ⟨i, hi⟩
    refine ⟨i, fun n hn => ?_⟩
    change r • (x : Seq) n = 0
    rw [hi n hn, smul_zero]
  bracket_mem := fun _ _ => ⟨0, fun _ _ => rfl⟩

lemma dense : IsDense filt finiteSeq.mem := by
  intro x k
  refine ⟨fun n => if n < k then (x : Seq) n else 0, ⟨k, ?_⟩, ?_⟩
  · intro n hn
    exact if_neg (Nat.not_lt.mpr hn)
  · intro n hn
    change (x : Seq) n + -(if n < k then (x : Seq) n else 0) = 0
    rw [if_pos hn, add_neg_cancel]

def unitSeq (i : ℕ) : Seq := fun n => if n = i then 1 else 0

end Rigidity

open Rigidity

theorem OMA.solution : type_of% @OMA.S_mo_198968.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R inst L K S gen f g hf hg h
    let _ := groupOf K
    apply agree gen f g hf.1 hg.1 _ _ h
    · intro r x hx
      rw [hf.2.1, hg.2.1, hx]
    · intro x y hx hy
      rw [hf.2.2, hg.2.2, hx, hy]
  · intro R inst L M S gen
    refine ⟨?_, ceAgree M gen⟩
    intro m h
    have z (x : L.carrier) : M.act x M.zero = M.zero := by
      let _ := modGroup M
      apply add_left_cancel (a := M.act x M.zero)
      change M.add _ _ = M.add _ _
      rw [← M.act_add_R, M.add_zero, M.add_zero]
    intro x
    exact (ceAgree M gen _ _ (inner M m) (inner M M.zero)
      (fun s hs => (h s hs).trans (z s).symm) x).trans (z x)
  · rintro R inst L M d ⟨m, hm⟩
    rw [funext hm]
    exact inner M m
  · exact ⟨rot, adj, a, b, c, id, id, by change a ≠ (0 : V); decide, rfl, rfl, rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, deriv⟩
  · intro R inst L K F G S hd f g hf hg cf cg h x
    let _ := groupOf K
    apply sub_eq_zero.mp
    apply G.separated
    intro k
    obtain ⟨i, hi⟩ := cf k
    obtain ⟨j, hj⟩ := cg k
    obtain ⟨s, hs, ht⟩ := hd x (max i j)
    let t := L.add x (L.neg s)
    have ht' : L.add t s = x := by
      unfold t
      rw [L.add_assoc, L.add_comm (L.neg s), L.add_neg_cancel, L.add_zero]
    have eq : f t - g t = f x - g x := by
      have p : f t + f s = f x := (hf t s).symm.trans (congrArg f ht')
      have q : g t + g s = g x := (hg t s).symm.trans (congrArg g ht')
      rw [← p, ← q, h s hs, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev,
        add_assoc, ← add_assoc (g s), add_neg_cancel, zero_add]
    rw [← eq, sub_eq_add_neg]
    exact G.add_inBall k (hi t (F.mono (le_max_left _ _) ht))
      (G.neg_inBall k (hj t (F.mono (le_max_right _ _) ht)))
  · refine ⟨seqAlg, seqAlg, filt, filt, finiteSeq, unitSeq, unitSeq 0,
      dense, ⟨fun _ => 1, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      exact one_ne_zero (hk k le_rfl)
    · intro eq
      have bad : (1 : ℤ) = 0 := congrFun eq 0
      exact one_ne_zero bad
    · intro i
      refine ⟨i+1, fun n hn => ?_⟩
      exact if_neg (Nat.ne_of_gt hn)
    · rintro ⟨p, hp, he⟩
      obtain ⟨m, hm⟩ := hp 1
      have small : filt.inBall m (unitSeq m) := fun n hn => if_neg (Nat.ne_of_lt hn)
      have hu := hm (unitSeq m) small
      rw [he] at hu
      have bad : (1 : ℤ) = 0 := hu 0 (by decide)
      exact one_ne_zero bad
