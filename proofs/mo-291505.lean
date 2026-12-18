import OMAStatements.S_mo_291505
import Mathlib
-- Credit: @pankajarm
-- Proof written from scratch: all identities are reduced to finite-sum reindexing in a ring.

namespace OMA.X291505
open OMA.S_mo_291505
open Finset

universe u

theorem cr_add_zero (A : CommRingObj.{u}) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem cr_right_distrib (A : CommRingObj.{u}) (a b c : A.Carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c, A.mul_comm c]

theorem cr_mul_zero (A : CommRingObj.{u}) (a : A.Carrier) : A.mul a A.zero = A.zero := by
  have h := A.left_distrib a A.zero A.zero
  rw [A.zero_add] at h
  have h2 := congrArg (fun x => A.add (A.neg (A.mul a A.zero)) x) h
  simp only [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

theorem cr_mul_one (A : CommRingObj.{u}) (a : A.Carrier) : A.mul a A.one = a := by
  rw [A.mul_comm]; exact A.one_mul a

theorem cr_zero_mul (A : CommRingObj.{u}) (a : A.Carrier) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm]; exact cr_mul_zero A a

instance crAdd (A : CommRingObj.{u}) : Add A.Carrier := ⟨A.add⟩
instance crZero (A : CommRingObj.{u}) : Zero A.Carrier := ⟨A.zero⟩
instance crNeg (A : CommRingObj.{u}) : Neg A.Carrier := ⟨A.neg⟩
instance crMul (A : CommRingObj.{u}) : Mul A.Carrier := ⟨A.mul⟩
instance crOne (A : CommRingObj.{u}) : One A.Carrier := ⟨A.one⟩

instance crInst (A : CommRingObj.{u}) : CommRing A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := cr_add_zero A
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := cr_mul_one A
  left_distrib := A.left_distrib
  right_distrib := cr_right_distrib A
  zero_mul := cr_zero_mul A
  mul_zero := cr_mul_zero A
  mul_comm := A.mul_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem cr_add (A : CommRingObj.{u}) (a b : A.Carrier) : A.add a b = a + b := rfl
@[simp] theorem cr_mul (A : CommRingObj.{u}) (a b : A.Carrier) : A.mul a b = a * b := rfl
@[simp] theorem cr_neg (A : CommRingObj.{u}) (a : A.Carrier) : A.neg a = -a := rfl
@[simp] theorem cr_zero (A : CommRingObj.{u}) : A.zero = (0 : A.Carrier) := rfl
@[simp] theorem cr_one (A : CommRingObj.{u}) : A.one = (1 : A.Carrier) := rfl

theorem finSum_eq (A : CommRingObj.{u}) (f : ℕ → A.Carrier) (n : ℕ) :
    finSum A f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem altSign_eq (A : CommRingObj.{u}) (m : ℕ) (x : A.Carrier) :
    altSign A m x = (-1) ^ m * x := by
  unfold altSign
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]
  · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]; simp

def resHom {I : Type u} (F : CoverPresheaf I) {S T : I → Prop} (h : ∀ i, S i → T i) :
    (F.sec S).Carrier →+* (F.sec T).Carrier where
  toFun := F.res h
  map_one' := F.res_one h
  map_mul' := F.res_mul h
  map_zero' := F.res_zero h
  map_add' := F.res_add h

theorem res_sum {I : Type u} (F : CoverPresheaf I) {S T : I → Prop} (h : ∀ i, S i → T i)
    (s : Finset ℕ) (g : ℕ → (F.sec S).Carrier) :
    F.res h (∑ k ∈ s, g k) = ∑ k ∈ s, F.res h (g k) :=
  map_sum (resHom F h) g s

theorem res_mul' {I : Type u} (F : CoverPresheaf I) {S T : I → Prop} (h : ∀ i, S i → T i)
    (x y : (F.sec S).Carrier) : F.res h (x * y) = F.res h x * F.res h y := F.res_mul h x y

theorem res_sign {I : Type u} (F : CoverPresheaf I) {S T : I → Prop} (h : ∀ i, S i → T i)
    (m : ℕ) : F.res h ((-1) ^ m) = (-1) ^ m :=
  by
    have := map_pow (resHom F h) (-1) m
    rw [map_neg, map_one] at this
    exact this

def cl (N x : ℕ) : Fin (N + 1) := ⟨min x N, by omega⟩

@[simp] theorem cl_val (N x : ℕ) : (cl N x).val = min x N := rfl

theorem cl_fin {N : ℕ} (x : Fin (N + 1)) : cl N x.val = x := by
  apply Fin.ext; simp only [cl_val]; omega

def E {I : Type u} (F : CoverPresheaf I) {m N : ℕ} (α : CechCochain F m)
    (σ : Fin (N + 1) → I) (f : ℕ → ℕ) : (F.sec (coverSupp σ)).Carrier :=
  reindexRes F σ (fun r => cl N (f r.val)) (α (fun r => σ (cl N (f r.val))))

theorem reindex_congr {I : Type u} (F : CoverPresheaf I) {m N : ℕ} (α : CechCochain F m)
    (σ : Fin (N + 1) → I) (θ1 θ2 : Fin (m + 1) → Fin (N + 1)) (h : θ1 = θ2) :
    reindexRes F σ θ1 (α (fun r => σ (θ1 r))) = reindexRes F σ θ2 (α (fun r => σ (θ2 r))) := by
  subst h; rfl

theorem res_congr' {I : Type u} (F : CoverPresheaf I) {m : ℕ} (α : CechCochain F m)
    {T : I → Prop} (τ1 τ2 : Fin (m + 1) → I) (h : τ1 = τ2)
    (h1 : ∀ i, coverSupp τ1 i → T i) (h2 : ∀ i, coverSupp τ2 i → T i) :
    F.res h1 (α τ1) = F.res h2 (α τ2) := by
  subst h; rfl

theorem E_congr {I : Type u} (F : CoverPresheaf I) {m N : ℕ} (α : CechCochain F m)
    (σ : Fin (N + 1) → I) (f g : ℕ → ℕ) (h : ∀ r < m + 1, min (f r) N = min (g r) N) :
    E F α σ f = E F α σ g := by
  unfold E
  apply reindex_congr
  funext r
  apply Fin.ext
  simp only [cl_val]
  exact h r r.isLt

theorem E_res {I : Type u} (F : CoverPresheaf I) {m M N : ℕ} (α : CechCochain F m)
    (σ : Fin (N + 1) → I) (θ : Fin (M + 1) → Fin (N + 1)) (f : ℕ → ℕ) :
    reindexRes F σ θ (E F α (fun r => σ (θ r)) f) =
      E F α σ (fun r => (θ (cl M (f r))).val) := by
  unfold E reindexRes
  rw [F.res_comp]
  apply res_congr'
  funext r
  rw [cl_fin]

theorem reindexRes_sum {I : Type u} (F : CoverPresheaf I) {m n : ℕ} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1)) (s : Finset ℕ) (g : ℕ → _) :
    reindexRes F σ θ (∑ k ∈ s, g k) = ∑ k ∈ s, reindexRes F σ θ (g k) :=
  res_sum F _ s g

theorem reindexRes_mul {I : Type u} (F : CoverPresheaf I) {m n : ℕ} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1)) (x y) :
    reindexRes F σ θ (x * y) = reindexRes F σ θ x * reindexRes F σ θ y :=
  F.res_mul _ x y

theorem reindexRes_sign {I : Type u} (F : CoverPresheaf I) {m n : ℕ} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1)) (k : ℕ) :
    reindexRes F σ θ ((-1) ^ k) = (-1) ^ k :=
  res_sign F _ k

theorem reindexRes_one {I : Type u} (F : CoverPresheaf I) {m n : ℕ} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1)) :
    reindexRes F σ θ 1 = 1 :=
  F.res_one _

theorem diff_eq {I : Type u} (F : CoverPresheaf I) (p : ℕ) (α : CechCochain F p)
    (σ : Fin (p + 1 + 1) → I) :
    cechDiff F p α σ = ∑ k ∈ range (p + 2), (-1) ^ k *
      E F α σ (fun r => if r < k then r else r + 1) := by
  unfold cechDiff
  rw [finSum_eq]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [dif_pos hk, altSign_eq]
  congr 1
  unfold E
  apply reindex_congr
  funext r
  apply Fin.ext
  simp only [faceIdx, cl_val]
  split_ifs <;> simp <;> omega

theorem cup_eq {I : Type u} (F : CoverPresheaf I) (p q : ℕ) (α : CechCochain F p)
    (β : CechCochain F q) (σ : Fin (p + q + 1) → I) :
    cechCup F p q α β σ = E F α σ (fun r => r) * E F β σ (fun r => p + r) := by
  unfold cechCup
  congr 1
  · unfold E
    apply reindex_congr
    funext r
    apply Fin.ext
    simp only [frontIdx, cl_val]
    omega
  · unfold E
    apply reindex_congr
    funext r
    apply Fin.ext
    simp only [backIdx, cl_val]
    omega

theorem cup1_eq {I : Type u} (F : CoverPresheaf I) (p q : ℕ) (α : CechCochain F (p + 1))
    (β : CechCochain F (q + 1)) (σ : Fin (p + q + 1 + 1) → I) :
    cechCup1 F p q α β σ = ∑ s ∈ range (p + 1), (-1) ^ ((p + 1 - s) * (q + 2)) *
      (E F α σ (fun r => if r ≤ s then r else r + q) * E F β σ (fun r => s + r)) := by
  unfold cechCup1
  rw [finSum_eq]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [dif_pos hs, altSign_eq]
  congr 2
  · unfold E
    apply reindex_congr
    funext r
    apply Fin.ext
    simp only [cup1OuterIdx, cl_val]
    split_ifs <;> simp <;> omega
  · unfold E
    apply reindex_congr
    funext r
    apply Fin.ext
    simp only [cup1InnerIdx, cl_val]
    omega

theorem cast_E {I : Type u} (F : CoverPresheaf I) {m n : ℕ} (h : m = n) (X : CechCochain F m)
    (σ : Fin (n + 1) → I) :
    reindexRes F σ (castIdx h) (X (fun k => σ (castIdx h k))) = E F X σ (fun r => r) := by
  unfold E
  apply reindex_congr
  funext r
  apply Fin.ext
  simp only [castIdx, cl_val]
  omega

theorem E_id {I : Type u} (F : CoverPresheaf I) {N : ℕ} (α : CechCochain F N)
    (σ : Fin (N + 1) → I) : E F α σ (fun r => r) = α σ := by
  unfold E
  have : (fun r : Fin (N + 1) => cl N r.val) = id := by funext r; exact cl_fin r
  rw [reindex_congr F α σ _ id this]
  exact F.res_id _

theorem E_one {I : Type u} (F : CoverPresheaf I) {N : ℕ} (σ : Fin (N + 1) → I) (f : ℕ → ℕ) :
    E F (cechOne F) σ f = 1 := by
  unfold E cechOne reindexRes
  exact F.res_one _

theorem E_unfold {I : Type u} (F : CoverPresheaf I) {m N : ℕ} (α : CechCochain F m)
    (σ : Fin (N + 1) → I) (f : ℕ → ℕ) :
    E F α σ f = reindexRes F σ (fun r => cl N (f r.val)) (α (fun r => σ (cl N (f r.val)))) := rfl

theorem E_diff {I : Type u} (F : CoverPresheaf I) {N : ℕ} (p : ℕ) (α : CechCochain F p)
    (σ : Fin (N + 1) → I) (f : ℕ → ℕ) :
    E F (cechDiff F p α) σ f = ∑ k ∈ range (p + 2), (-1) ^ k *
      E F α σ (fun r => min (f (min (if r < k then r else r + 1) (p + 1))) N) := by
  rw [E_unfold, diff_eq, reindexRes_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [reindexRes_mul, reindexRes_sign, E_res]
  rfl

theorem E_cup {I : Type u} (F : CoverPresheaf I) {N : ℕ} (p q : ℕ) (α : CechCochain F p)
    (β : CechCochain F q) (σ : Fin (N + 1) → I) (f : ℕ → ℕ) :
    E F (cechCup F p q α β) σ f =
      E F α σ (fun r => min (f (min r (p + q))) N) *
      E F β σ (fun r => min (f (min (p + r) (p + q))) N) := by
  rw [E_unfold, cup_eq, reindexRes_mul, E_res, E_res]
  rfl

theorem E_cup1 {I : Type u} (F : CoverPresheaf I) {N : ℕ} (p q : ℕ) (α : CechCochain F (p + 1))
    (β : CechCochain F (q + 1)) (σ : Fin (N + 1) → I) (f : ℕ → ℕ) :
    E F (cechCup1 F p q α β) σ f = ∑ s ∈ range (p + 1), (-1) ^ ((p + 1 - s) * (q + 2)) *
      (E F α σ (fun r => min (f (min (if r ≤ s then r else r + q) (p + q + 1))) N) *
       E F β σ (fun r => min (f (min (s + r) (p + q + 1))) N)) := by
  rw [E_unfold, cup1_eq, reindexRes_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [reindexRes_mul, reindexRes_sign, reindexRes_mul, E_res, E_res]
  rfl

end OMA.X291505

namespace OMA.X291505
open OMA.S_mo_291505
open Finset

universe u

theorem sgn_mod {R : Type*} [CommRing R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1) ^ b := by
  rw [← Nat.mod_add_div a 2, ← Nat.mod_add_div b 2, pow_add, pow_add, pow_mul, pow_mul, h]
  simp

theorem sgn_cancel {R : Type*} [CommRing R] (a b c d : ℕ) (X Y : R) (h : X = Y)
    (hp : (a + b) % 2 ≠ (c + d) % 2) :
    (-1) ^ a * ((-1) ^ b * X) + (-1) ^ c * ((-1) ^ d * Y) = 0 := by
  subst h
  have e : (-1) ^ a * ((-1) ^ b * X) + (-1) ^ c * ((-1) ^ d * X) =
      ((-1 : R) ^ ((a + b) % 2) + (-1) ^ ((c + d) % 2)) * X := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← add_mul,
      sgn_mod (show (a + b) % 2 = (a + b) % 2 % 2 by omega),
      sgn_mod (show (c + d) % 2 = (c + d) % 2 % 2 by omega)]
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one (a + b) with h1 | h1
  · rw [h1, show (c + d) % 2 = 1 by omega]; ring
  · rw [h1, show (c + d) % 2 = 0 by omega]; ring

theorem p1a {I : Type u} (F : CoverPresheaf I) (p : ℕ) (α : CechCochain F p)
    (σ : Fin (p + 1 + 1 + 1) → I) :
    cechDiff F (p + 1) (cechDiff F p α) σ = 0 := by
  rw [diff_eq]
  simp only [E_diff, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun x _ => if x.1 ≤ x.2 then (x.2 + 1, x.1) else (x.2, x.1 - 1)) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    dsimp only
    split_ifs with h
    · apply sgn_cancel
      · apply E_congr
        intro r hr
        split_ifs <;> omega
      · omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      apply sgn_cancel
      · apply E_congr
        intro r hr
        split_ifs <;> omega
      · omega
  · rintro ⟨j, k⟩ _ _
    dsimp only
    split_ifs with h
    · intro e; simp only [Prod.mk.injEq] at e; omega
    · intro e; simp only [Prod.mk.injEq] at e; omega
  · rintro ⟨j, k⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    dsimp only
    split_ifs with h <;> simp only [Finset.mem_product, Finset.mem_range] <;> omega
  · rintro ⟨j, k⟩ hx
    by_cases h : j ≤ k
    · have h2 : ¬ (k + 1 ≤ j) := by omega
      simp [h, h2]
    · have h2 : k ≤ j - 1 := by omega
      simp [h, h2]
      omega

theorem p1b {I : Type u} (F : CoverPresheaf I) (p q r : ℕ) (α : CechCochain F p)
    (β : CechCochain F q) (γ : CechCochain F r) (σ : Fin (p + q + r + 1) → I) :
    cechCup F (p + q) r (cechCup F p q α β) γ σ =
      reindexRes F σ (castIdx (Nat.add_assoc p q r).symm)
        (cechCup F p (q + r) α (cechCup F q r β γ)
          (fun k => σ (castIdx (Nat.add_assoc p q r).symm k))) := by
  rw [cast_E, cup_eq, E_cup, E_cup, E_cup, mul_assoc]
  congr 1
  · apply E_congr; intro r hr; omega
  · congr 1 <;> apply E_congr <;> intro r hr <;> omega

theorem p1c {I : Type u} (F : CoverPresheaf I) (p : ℕ) (α : CechCochain F p)
    (σ : Fin (0 + p + 1) → I) :
    cechCup F 0 p (cechOne F) α σ =
      reindexRes F σ (castIdx (Nat.zero_add p).symm)
        (α (fun k => σ (castIdx (Nat.zero_add p).symm k))) := by
  rw [cast_E, cup_eq, E_one, one_mul]
  apply E_congr; intro r hr; omega

theorem p1d {I : Type u} (F : CoverPresheaf I) (p : ℕ) (α : CechCochain F p)
    (σ : Fin (p + 0 + 1) → I) :
    cechCup F p 0 α (cechOne F) σ = α σ := by
  rw [cup_eq, E_one, mul_one]
  exact E_id F α σ

theorem leib_comb {R : Type*} [CommRing R] (p q : ℕ) (f a b : ℕ → R) (X Y : R)
    (h1 : ∀ k < p + 1, f k = a k * Y)
    (h2 : ∀ i < q + 1, f (p + 1 + i) = (-1) ^ p * (X * b (i + 1)))
    (h3 : a (p + 1) * Y + (-1) ^ p * (X * b 0) = 0) :
    ∑ k ∈ range (p + q + 2), f k =
      (∑ k ∈ range (p + 2), a k) * Y + (-1) ^ p * (X * ∑ k ∈ range (q + 2), b k) := by
  rw [show p + q + 2 = (p + 1) + (q + 1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ a, Finset.sum_range_succ' b, add_mul, Finset.sum_mul, mul_add, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => h1 k (Finset.mem_range.mp hk)),
    Finset.sum_congr rfl (fun k hk => h2 k (Finset.mem_range.mp hk))]
  linear_combination (-1 : R) * h3

theorem shA {R : Type*} [CommRing R] (x a a' b b' : R) (ha : a = a') (hb : b = b') :
    x * (a * b) = (x * a') * b' := by subst ha hb; ring

theorem shB {R : Type*} [CommRing R] (x y z a a' b b' : R) (hx : x = y * z) (ha : a = a')
    (hb : b = b') : x * (a * b) = y * (a' * (z * b')) := by subst hx ha hb; ring

theorem shC {R : Type*} [CommRing R] (p : ℕ) (a a' b b' : R) (ha : a = a') (hb : b = b') :
    ((-1) ^ (p + 1) * a) * b + (-1) ^ p * (a' * ((-1) ^ 0 * b')) = 0 := by
  subst ha hb; ring

theorem p1e {I : Type u} (F : CoverPresheaf I) (p q : ℕ) (α : CechCochain F p)
    (β : CechCochain F q) (σ : Fin (p + q + 2) → I) :
    cechDiff F (p + q) (cechCup F p q α β) σ =
      (F.sec (coverSupp σ)).add
        (reindexRes F σ (castIdx (by omega : p + 1 + q = p + q + 1))
          (cechCup F (p + 1) q (cechDiff F p α) β
            (fun k => σ (castIdx (by omega : p + 1 + q = p + q + 1) k))))
        (altSign (F.sec (coverSupp σ)) p
          (cechCup F p (q + 1) α (cechDiff F q β) σ)) := by
  rw [diff_eq, cast_E, cup_eq, E_cup, E_diff, E_diff, cr_add, altSign_eq]
  simp only [E_cup]
  apply leib_comb
  · intro k hk
    apply shA <;> apply E_congr <;> intro r hr <;> (try split_ifs) <;> omega
  · intro k hk
    apply shB
    · ring
    · apply E_congr; intro r hr; (try split_ifs) <;> omega
    · apply E_congr; intro r hr; (try split_ifs) <;> omega
  · apply shC <;> apply E_congr <;> intro r hr <;> (try split_ifs) <;> omega

end OMA.X291505

namespace OMA.X291505
open OMA.S_mo_291505
open Finset

universe u

theorem p2 (R : CommRingObj.{u}) (h : R.one ≠ R.zero) :
    ∃ (α β : CechCochain (constPresheaf (ULift.{u} Bool) R) 1)
      (σ : Fin 3 → ULift.{u} Bool),
      cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 α β σ ≠
        R.neg (cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 β α σ) := by
  refine ⟨fun σ => if (σ 0).down = false ∧ (σ 1).down = true then R.one else R.zero,
    fun σ => if (σ 0).down = true ∧ (σ 1).down = false then R.one else R.zero,
    fun i => ⟨if i.val = 1 then true else false⟩, ?_⟩
  simp only [cr_one, cr_zero] at h
  simp [cechCup, reindexRes, constPresheaf, frontIdx, backIdx]
  exact h

theorem E_castX {I : Type u} (F : CoverPresheaf I) {m n N : ℕ} (h : m = n)
    (Y : CechCochain F m) (σ : Fin (N + 1) → I) (f : ℕ → ℕ) :
    E F (fun τ => reindexRes F τ (castIdx h) (Y (fun k => τ (castIdx h k)))) σ f =
      E F Y σ (fun r => min (f (min r n)) N) := by
  have e : (fun τ : Fin (n + 1) → I => reindexRes F τ (castIdx h) (Y (fun k => τ (castIdx h k))))
      = fun τ => E F Y τ (fun r => r) := by
    funext τ; exact cast_E F h Y τ
  rw [e, E_unfold, E_res]
  rfl

theorem hirsch_comb {R : Type*} [CommRing R] (p q : ℕ) (L M K : ℕ → R) (X Y c : R)
    (h1 : ∀ s < p + 1, L s = c * (K s * Y))
    (h2 : ∀ i < q + 1, L (p + 1 + i) = X * M i) :
    ∑ s ∈ range (p + q + 1 + 1), L s =
      X * ∑ i ∈ range (q + 1), M i + c * ((∑ s ∈ range (p + 1), K s) * Y) := by
  rw [show p + q + 1 + 1 = (p + 1) + (q + 1) by omega, Finset.sum_range_add, add_comm,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => h1 k (Finset.mem_range.mp hk)),
    Finset.sum_congr rfl (fun k hk => h2 k (Finset.mem_range.mp hk))]

theorem shH1 {R : Type*} [CommRing R] (e c e2 a a' b b' g g' : R) (he : e = c * e2)
    (ha : a = a') (hb : b = b') (hg : g = g') :
    e * ((a * b) * g) = c * ((e2 * (a' * g')) * b') := by subst he ha hb hg; ring

theorem shH2 {R : Type*} [CommRing R] (e e1 a a' b b' g g' : R) (he : e = e1)
    (ha : a = a') (hb : b = b') (hg : g = g') :
    e * ((a * b) * g) = a' * (e1 * (b' * g')) := by subst he ha hb hg; ring

theorem p4 {I : Type u} (F : CoverPresheaf I) (p q r : ℕ)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (γ : CechCochain F (r + 1))
    (σ : Fin (p + q + r + 3) → I) :
    reindexRes F σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2))
        (cechCup1 F (p + q + 1) r
          (fun τ => reindexRes F τ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2))
            (cechCup F (p + 1) (q + 1) α β
              (fun k => τ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) k))))
          γ
          (fun k => σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2) k))) =
      (F.sec (coverSupp σ)).add
        (reindexRes F σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2))
          (cechCup F (p + 1) (q + r + 1) α (cechCup1 F q r β γ)
            (fun k => σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2) k))))
        (altSign (F.sec (coverSupp σ)) ((q + 1) * (r + 2))
          (reindexRes F σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2))
            (cechCup F (p + r + 1) (q + 1) (cechCup1 F p r α γ) β
              (fun k => σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2) k))))) := by
  rw [cast_E, cast_E, cast_E, E_cup1, E_cup, E_cup, E_cup1, E_cup1, cr_add, altSign_eq]
  simp only [E_castX, E_cup]
  apply hirsch_comb
  · intro s hs
    apply shH1
    · rw [← pow_add, ← add_mul]; congr 2; omega
    all_goals apply E_congr; intro r' hr'; (try split_ifs) <;> omega
  · intro i hi
    apply shH2
    · congr 2; omega
    all_goals apply E_congr; intro r' hr'; (try split_ifs) <;> omega

end OMA.X291505

namespace OMA.X291505
open OMA.S_mo_291505
open Finset

universe u

theorem p3_comb {R : Type*} [CommRing R] (p q : ℕ) (D : ℕ → ℕ → R) (eG : ℕ → R)
    (A : ℕ → ℕ → R) (B : ℕ → R) (eH : ℕ → R) (A' : ℕ → R) (B' : ℕ → ℕ → R) (ab ba : R)
    (h1 : ∀ s < p + 1, ∀ k < s + 1,
      (-1) ^ k * D k s = eG (s + 1) * ((-1) ^ k * A (s + 1) k * B (s + 1)))
    (h2 : ∀ s < p + 1, ∀ i < q + 1,
      (-1) ^ (s + 1 + i) * D (s + 1 + i) s =
        (-1) ^ (p + 1) * (eH s * (A' s * ((-1) ^ (i + 1) * B' s (i + 1)))))
    (h3 : ∀ s < p + 1, ∀ i < p + 1 - s,
      (-1) ^ (s + q + 2 + i) * D (s + q + 2 + i) s =
        eG s * ((-1) ^ (s + 2 + i) * A s (s + 2 + i) * B s))
    (h4 : ∀ s < p + 1, eG s * ((-1) ^ (s + 1) * A s (s + 1) * B s) +
      (-1) ^ (p + 1) * (eH s * (A' s * ((-1) ^ (q + 2) * B' s (q + 2)))) = 0)
    (h5 : eG (p + 1) * ((-1) ^ (p + 2) * A (p + 1) (p + 2) * B (p + 1)) =
      -((-1) ^ (p + q + 1) * ab))
    (h6 : ∀ s < p + 1, eG (s + 1) * ((-1) ^ (s + 1) * A (s + 1) (s + 1) * B (s + 1)) +
      (-1) ^ (p + 1) * (eH s * (A' s * ((-1) ^ 0 * B' s 0))) = 0)
    (h7 : eG 0 * ((-1) ^ 0 * A 0 0 * B 0) = (-1) ^ (p + q + 1) * ((-1) ^ ((p + 1) * (q + 1)) * ba)) :
    ∑ k ∈ range (p + q + 1 + 2), (-1) ^ k * ∑ s ∈ range (p + 1), D k s +
      -(∑ s ∈ range (p + 1 + 1), eG s * ((∑ j ∈ range (p + 1 + 2), (-1) ^ j * A s j) * B s)) +
      -((-1) ^ (p + 1) * ∑ s ∈ range (p + 1),
          eH s * (A' s * ∑ j ∈ range (q + 1 + 2), (-1) ^ j * B' s j)) =
    (-1) ^ (p + q + 1) * (ab + -((-1) ^ ((p + 1) * (q + 1)) * ba)) := by
  have hD : ∑ k ∈ range (p + q + 1 + 2), (-1) ^ k * ∑ s ∈ range (p + 1), D k s =
      ∑ s ∈ range (p + 1), ∑ k ∈ range (s + 1),
          eG (s + 1) * ((-1) ^ k * A (s + 1) k * B (s + 1)) +
      ∑ s ∈ range (p + 1), ∑ i ∈ range (q + 1),
          (-1) ^ (p + 1) * (eH s * (A' s * ((-1) ^ (i + 1) * B' s (i + 1)))) +
      ∑ s ∈ range (p + 1), ∑ i ∈ range (p + 1 - s),
          eG s * ((-1) ^ (s + 2 + i) * A s (s + 2 + i) * B s) := by
    have e0 : ∑ k ∈ range (p + q + 1 + 2), (-1) ^ k * ∑ s ∈ range (p + 1), D k s =
        ∑ s ∈ range (p + 1), ∑ k ∈ range (p + q + 1 + 2), (-1) ^ k * D k s := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    rw [e0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    rw [show p + q + 1 + 2 = (s + 1) + ((q + 1) + (p + 1 - s)) by omega, Finset.sum_range_add _ (s + 1),
      Finset.sum_range_add _ (q + 1), ← add_assoc]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl (fun k hk => h1 s hs k (Finset.mem_range.mp hk))
    · exact Finset.sum_congr rfl (fun i hi => h2 s hs i (Finset.mem_range.mp hi))
    · apply Finset.sum_congr rfl
      intro i hi
      rw [show s + 1 + (q + 1 + i) = s + q + 2 + i by omega]
      exact h3 s hs i (Finset.mem_range.mp hi)
  have hG : ∑ s ∈ range (p + 1 + 1), eG s * ((∑ j ∈ range (p + 1 + 2), (-1) ^ j * A s j) * B s) =
      ∑ s ∈ range (p + 1 + 1), ∑ j ∈ range s, eG s * ((-1) ^ j * A s j * B s) +
      ∑ s ∈ range (p + 1 + 1), eG s * ((-1) ^ s * A s s * B s) +
      ∑ s ∈ range (p + 1 + 1), eG s * ((-1) ^ (s + 1) * A s (s + 1) * B s) +
      ∑ s ∈ range (p + 1 + 1), ∑ i ∈ range (p + 1 - s),
          eG s * ((-1) ^ (s + 2 + i) * A s (s + 2 + i) * B s) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.sum_mul, Finset.mul_sum,
      show p + 1 + 2 = (s + 1 + 1) + (p + 1 - s) by omega, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ]
  have hH : ∑ s ∈ range (p + 1), eH s * (A' s * ∑ j ∈ range (q + 1 + 2), (-1) ^ j * B' s j) =
      ∑ s ∈ range (p + 1), eH s * (A' s * ((-1) ^ 0 * B' s 0)) +
      ∑ s ∈ range (p + 1), ∑ i ∈ range (q + 1), eH s * (A' s * ((-1) ^ (i + 1) * B' s (i + 1))) +
      ∑ s ∈ range (p + 1), eH s * (A' s * ((-1) ^ (q + 2) * B' s (q + 2))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum, Finset.mul_sum, show q + 1 + 2 = (q + 2) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  have fa : ∑ s ∈ range (p + 1 + 1), ∑ j ∈ range s, eG s * ((-1) ^ j * A s j * B s) =
      ∑ s ∈ range (p + 1), ∑ k ∈ range (s + 1),
          eG (s + 1) * ((-1) ^ k * A (s + 1) k * B (s + 1)) := by
    rw [Finset.sum_range_succ']
    simp
  have fb : ∑ s ∈ range (p + 1 + 1), eG s * ((-1) ^ s * A s s * B s) =
      ∑ s ∈ range (p + 1), eG (s + 1) * ((-1) ^ (s + 1) * A (s + 1) (s + 1) * B (s + 1)) +
      eG 0 * ((-1) ^ 0 * A 0 0 * B 0) := Finset.sum_range_succ' _ _
  have fc : ∑ s ∈ range (p + 1 + 1), eG s * ((-1) ^ (s + 1) * A s (s + 1) * B s) =
      ∑ s ∈ range (p + 1), eG s * ((-1) ^ (s + 1) * A s (s + 1) * B s) +
      eG (p + 1) * ((-1) ^ (p + 2) * A (p + 1) (p + 2) * B (p + 1)) := Finset.sum_range_succ _ _
  have fd : ∑ s ∈ range (p + 1 + 1), ∑ i ∈ range (p + 1 - s),
          eG s * ((-1) ^ (s + 2 + i) * A s (s + 2 + i) * B s) =
      ∑ s ∈ range (p + 1), ∑ i ∈ range (p + 1 - s),
          eG s * ((-1) ^ (s + 2 + i) * A s (s + 2 + i) * B s) := by
    rw [Finset.sum_range_succ]
    simp
  have fDc : ∑ s ∈ range (p + 1), ∑ i ∈ range (q + 1),
          (-1) ^ (p + 1) * (eH s * (A' s * ((-1) ^ (i + 1) * B' s (i + 1)))) =
      (-1) ^ (p + 1) * ∑ s ∈ range (p + 1), ∑ i ∈ range (q + 1),
          eH s * (A' s * ((-1) ^ (i + 1) * B' s (i + 1))) := by
    simp only [Finset.mul_sum]
  have f4 : ∑ s ∈ range (p + 1), eG s * ((-1) ^ (s + 1) * A s (s + 1) * B s) +
      (-1) ^ (p + 1) * ∑ s ∈ range (p + 1), eH s * (A' s * ((-1) ^ (q + 2) * B' s (q + 2))) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun s hs => h4 s (Finset.mem_range.mp hs))
  have f6 : ∑ s ∈ range (p + 1), eG (s + 1) * ((-1) ^ (s + 1) * A (s + 1) (s + 1) * B (s + 1)) +
      (-1) ^ (p + 1) * ∑ s ∈ range (p + 1), eH s * (A' s * ((-1) ^ 0 * B' s 0)) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun s hs => h6 s (Finset.mem_range.mp hs))
  rw [hD, hG, hH]
  linear_combination (-1 : R) * fa - fd + fDc - fb - fc - f4 - f6 - h7 - h5

end OMA.X291505

namespace OMA.X291505
open OMA.S_mo_291505
open Finset

universe u

theorem s31 {R : Type*} [CommRing R] (x y z w : ℕ) (a a' b b' : R)
    (hs : (x + y) % 2 = (z + w) % 2) (ha : a = a') (hb : b = b') :
    (-1) ^ x * ((-1) ^ y * (a * b)) = (-1) ^ z * (((-1) ^ w * a') * b') := by
  subst ha hb
  have : (-1 : R) ^ (x + y) = (-1) ^ (z + w) := sgn_mod hs
  rw [pow_add, pow_add] at this
  linear_combination (a * b) * this

theorem s32 {R : Type*} [CommRing R] (x y c z w : ℕ) (a a' b b' : R)
    (hs : (x + y) % 2 = (c + z + w) % 2) (ha : a = a') (hb : b = b') :
    (-1) ^ x * ((-1) ^ y * (a * b)) = (-1) ^ c * ((-1) ^ z * (a' * ((-1) ^ w * b'))) := by
  subst ha hb
  have : (-1 : R) ^ (x + y) = (-1) ^ (c + z + w) := sgn_mod hs
  rw [pow_add, pow_add, pow_add] at this
  linear_combination (a * b) * this

theorem s34 {R : Type*} [CommRing R] (z w c y v : ℕ) (a a' b b' : R)
    (hs : (z + w + 1) % 2 = (c + y + v) % 2) (ha : a = a') (hb : b = b') :
    (-1) ^ z * (((-1) ^ w * a) * b) + (-1) ^ c * ((-1) ^ y * (a' * ((-1) ^ v * b'))) = 0 := by
  subst ha hb
  have : (-1 : R) ^ (z + w + 1) = (-1) ^ (c + y + v) := sgn_mod hs
  rw [pow_add, pow_add, pow_add, pow_add] at this
  linear_combination (-(a * b)) * this

theorem s35 {R : Type*} [CommRing R] (z w c : ℕ) (a a' b b' : R)
    (hs : (z + w) % 2 = (c + 1) % 2) (ha : a = a') (hb : b = b') :
    (-1) ^ z * (((-1) ^ w * a) * b) = -((-1) ^ c * (a' * b')) := by
  subst ha hb
  have : (-1 : R) ^ (z + w) = (-1) ^ (c + 1) := sgn_mod hs
  rw [pow_add, pow_add] at this
  linear_combination (a * b) * this

theorem s37 {R : Type*} [CommRing R] (z w c d : ℕ) (a a' b b' : R)
    (hs : (z + w) % 2 = (c + d) % 2) (ha : a = a') (hb : b = b') :
    (-1) ^ z * (((-1) ^ w * a) * b) = (-1) ^ c * ((-1) ^ d * (b' * a')) := by
  subst ha hb
  have : (-1 : R) ^ (z + w) = (-1) ^ (c + d) := sgn_mod hs
  rw [pow_add, pow_add] at this
  linear_combination (a * b) * this

theorem p3 {I : Type u} (F : CoverPresheaf I) (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (σ : Fin (p + q + 3) → I) :
      let A := F.sec (coverSupp σ)
      let d_u1 := cechDiff F (p + q + 1) (cechCup1 F p q α β) σ
      let da_u1 := reindexRes F σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2))
        (cechCup1 F (p + 1) q (cechDiff F (p + 1) α) β
          (fun k => σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2) k)))
      let a_u1_db := cechCup1 F p (q + 1) α (cechDiff F (q + 1) β) σ
      let ab := reindexRes F σ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2))
        (cechCup F (p + 1) (q + 1) α β
          (fun k => σ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) k)))
      let ba := reindexRes F σ (castIdx (by omega : (q + 1) + (p + 1) = p + q + 2))
        (cechCup F (q + 1) (p + 1) β α
          (fun k => σ (castIdx (by omega : (q + 1) + (p + 1) = p + q + 2) k)))
      A.add (A.add d_u1 (A.neg da_u1)) (A.neg (altSign A (p + 1) a_u1_db)) =
        altSign A (p + q + 1) (A.add ab (A.neg (altSign A ((p + 1) * (q + 1)) ba))) := by
  intro A d_u1 da_u1 a_u1_db ab ba
  simp only [A, d_u1, da_u1, a_u1_db, ab, ba, cr_add, cr_neg, altSign_eq]
  rw [diff_eq, cast_E, cast_E, cast_E, cup1_eq, E_cup1, E_cup, E_cup]
  simp only [E_cup1, E_diff]
  apply p3_comb
  · intro s hs k hk
    apply s31
    · rw [show p + 1 + 1 - (s + 1) = p + 1 - s by omega]; omega
    all_goals apply E_congr; intro r hr; (try split_ifs) <;> omega
  · intro s hs i hi
    apply s32
    · generalize hm : p + 1 - s = m
      have : m + s = p + 1 := by omega
      ring_nf; omega
    all_goals apply E_congr; intro r hr; (try split_ifs) <;> omega
  · intro s hs i hi
    apply s31
    · rw [show p + 1 + 1 - s = p + 1 - s + 1 by omega]
      generalize hm : p + 1 - s = m
      have : m + s = p + 1 := by omega
      ring_nf; omega
    all_goals apply E_congr; intro r hr; (try split_ifs) <;> omega
  · intro s hs
    apply s34
    · rw [show p + 1 + 1 - s = p + 1 - s + 1 by omega]
      generalize hm : p + 1 - s = m
      have : m + s = p + 1 := by omega
      ring_nf; omega
    all_goals apply E_congr; intro r hr; (try split_ifs) <;> omega
  · apply s35
    · rw [show p + 1 + 1 - (p + 1) = 1 by omega]
      ring_nf; omega
    all_goals apply E_congr; intro r hr; (try split_ifs) <;> omega
  · intro s hs
    apply s34
    · rw [show p + 1 + 1 - (s + 1) = p + 1 - s by omega]
      generalize hm : p + 1 - s = m
      have : m + s = p + 1 := by omega
      ring_nf; omega
    all_goals apply E_congr; intro r hr; (try split_ifs) <;> omega
  · apply s37
    · rw [show p + 1 + 1 - 0 = p + 2 by omega]
      ring_nf; omega
    all_goals apply E_congr; intro r hr; (try split_ifs) <;> omega

end OMA.X291505

namespace OMA.X291505
open OMA.S_mo_291505

universe u

theorem solAux : type_of% @OMA.S_mo_291505.main.{u} := by
  refine ⟨fun I F => ⟨fun p α σ => p1a F p α σ, fun p q r α β γ σ => p1b F p q r α β γ σ,
    fun p α σ => p1c F p α σ, fun p α σ => p1d F p α σ,
    fun p q α β σ => p1e F p q α β σ⟩, fun R h => p2 R h,
    fun I F p q α β σ => p3 F p q α β σ, fun I F p q r α β γ σ => p4 F p q r α β γ σ⟩

end OMA.X291505

theorem OMA.solution : type_of% @OMA.S_mo_291505.main := OMA.X291505.solAux

