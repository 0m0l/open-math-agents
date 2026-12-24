import OMAStatements.S_mo_265462
import Mathlib.Init

namespace OMA.P_mo_265462

open OMA.S_mo_265462

/-! ## Section 1: Basic Rat and sumFin algebra -/

local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private lemma rat_add_zero (a : Rat) : a + 0 = a := Rat.add_zero a
private lemma rat_zero_add (a : Rat) : 0 + a = a := Rat.zero_add a
private lemma rat_mul_zero (a : Rat) : a * 0 = 0 := Rat.mul_zero a
private lemma rat_zero_mul (a : Rat) : 0 * a = 0 := Rat.zero_mul a
private lemma rat_mul_one (a : Rat) : a * 1 = a := Rat.mul_one a
private lemma rat_one_mul (a : Rat) : 1 * a = a := Rat.one_mul a
private lemma rat_sub_eq_add_neg (a b : Rat) : a - b = a + (-b) := Rat.sub_eq_add_neg a b
private lemma rat_neg_mul (a b : Rat) : (-a) * b = -(a * b) := Rat.neg_mul a b
private lemma rat_mul_neg (a b : Rat) : a * (-b) = -(a * b) := Rat.mul_neg a b
private lemma rat_add_mul (a b c : Rat) : (a + b) * c = a * c + b * c := Rat.add_mul a b c

private lemma rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [rat_sub_eq_add_neg, Rat.mul_add, rat_mul_neg, ← rat_sub_eq_add_neg]

private lemma rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [rat_sub_eq_add_neg, rat_add_mul, rat_neg_mul, ← rat_sub_eq_add_neg]

private lemma rat_neg_add (a b : Rat) : -(a + b) = (-a) + (-b) := by
  have h1 : (a + b) + ((-a) + (-b)) = 0 := by
    have h2 : (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by ac_rfl
    rw [h2, ← rat_sub_eq_add_neg, ← rat_sub_eq_add_neg, Rat.sub_self, Rat.sub_self, rat_add_zero]
  have h2 : (-(a + b)) + ((a + b) + ((-a) + (-b))) = (-(a + b)) + 0 := congrArg (-(a + b) + ·) h1
  rw [← Rat.add_assoc, Rat.add_comm (-(a + b)) (a + b), ← rat_sub_eq_add_neg, Rat.sub_self,
      rat_zero_add, rat_add_zero] at h2
  exact h2.symm

private lemma rat_sub_eq_zero_iff (a b : Rat) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
    rw [rat_sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-b) b, ← rat_sub_eq_add_neg,
        Rat.sub_self, rat_add_zero, rat_zero_add] at h1
    exact h1
  · intro h; rw [h, Rat.sub_self]

private lemma rat_sub_add_cancel (a b : Rat) : (a - b) + b = a := by
  rw [rat_sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-b) b, ← rat_sub_eq_add_neg,
      Rat.sub_self, rat_add_zero]

private lemma sumFin_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private lemma sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih, rat_add_zero]

private lemma sumFin_add {n : Nat} (f g : Fin n → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp only [sumFin, rat_add_zero]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ac_rfl

private lemma sumFin_neg {n : Nat} (f : Fin n → Rat) :
    sumFin n (fun i => -f i) = -sumFin n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), rat_neg_add]

private lemma sumFin_sub {n : Nat} (f g : Fin n → Rat) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + (-g i)) := by
    funext i; exact rat_sub_eq_add_neg (f i) (g i)
  rw [h1, sumFin_add, sumFin_neg, ← rat_sub_eq_add_neg]

private lemma sumFin_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Rat.mul_add]

private lemma sumFin_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), rat_add_mul]

private lemma sumFin_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

private lemma sumFin_single_eq {n : Nat} (k : Fin n) (v : Rat) :
    sumFin n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k = ⟨n, Nat.lt_succ_self n⟩
    · subst hk
      have h0 : ∀ i : Fin n, (if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq
          have : i.val = n := congrArg Fin.val heq
          omega
        rw [if_neg hne]
      rw [sumFin_congr h0, sumFin_zero, if_pos rfl, rat_zero_add]
    · have hlt : k.val < n := by
        have hne : k.val ≠ n := fun hv => hk (Fin.ext hv)
        have := k.isLt; omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have h1 : ∀ i : Fin n, (if i.castSucc = k then v else 0) = (if i = k' then v else 0) := by
        intro i
        by_cases hi : i = k'
        · rw [if_pos hi, hi, hcast, if_pos rfl]
        · have hne : i.castSucc ≠ k := by
            intro heq
            exact hi (Fin.ext (by simpa [k'] using congrArg Fin.val heq))
          rw [if_neg hne, if_neg hi]
      have hne2 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := fun heq => hk heq.symm
      rw [sumFin_congr h1, ih k', if_neg hne2, rat_add_zero]

private lemma sumFin_single_fun {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => if i = k then f i else 0) = f k := by
  have h : ∀ i : Fin n, (if i = k then f i else 0) = (if i = k then f k else 0) := by
    intro i; by_cases hi : i = k <;> simp [hi]
  rw [sumFin_congr h, sumFin_single_eq]

private lemma sumFin_single_fun' {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => if k = i then f i else 0) = f k := by
  have h : ∀ i : Fin n, (if k = i then f i else 0) = (if i = k then f k else 0) := by
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · have hi' : k ≠ i := fun h => hi h.symm
      rw [if_neg hi', if_neg hi]
  rw [sumFin_congr h, sumFin_single_eq]

private lemma sumFin_ite_mul_left {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => (if k = i then (1 : Rat) else 0) * f i) = f k := by
  have h : ∀ i : Fin n, (if k = i then (1 : Rat) else 0) * f i = (if k = i then f i else 0) := by
    intro i
    by_cases hi : k = i
    · rw [if_pos hi, if_pos hi, rat_one_mul]
    · rw [if_neg hi, if_neg hi, rat_zero_mul]
  rw [sumFin_congr h, sumFin_single_fun']

private lemma sumFin_ite_mul_left' {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => (if i = k then (1 : Rat) else 0) * f i) = f k := by
  have h : ∀ i : Fin n, (if i = k then (1 : Rat) else 0) * f i = (if i = k then f i else 0) := by
    intro i
    by_cases hi : i = k
    · rw [if_pos hi, if_pos hi, rat_one_mul]
    · rw [if_neg hi, if_neg hi, rat_zero_mul]
  rw [sumFin_congr h, sumFin_single_fun]

private lemma sumFin_ite_mul_right {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => f i * (if k = i then (1 : Rat) else 0)) = f k := by
  have h : ∀ i : Fin n, f i * (if k = i then (1 : Rat) else 0) = (if k = i then f i else 0) := by
    intro i
    by_cases hi : k = i
    · rw [if_pos hi, if_pos hi, rat_mul_one]
    · rw [if_neg hi, if_neg hi, rat_mul_zero]
  rw [sumFin_congr h, sumFin_single_fun']

private lemma sumFin_ite_mul_right' {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    sumFin n (fun i => f i * (if i = k then (1 : Rat) else 0)) = f k := by
  have h : ∀ i : Fin n, f i * (if i = k then (1 : Rat) else 0) = (if i = k then f i else 0) := by
    intro i
    by_cases hi : i = k
    · rw [if_pos hi, if_pos hi, rat_mul_one]
    · rw [if_neg hi, if_neg hi, rat_mul_zero]
  rw [sumFin_congr h, sumFin_single_fun]

private def idMat (n : Nat) : Fin n → Fin n → Rat := fun a b => if a = b then 1 else 0

private lemma applyLin_id {n : Nat} (v : Fin n → Rat) : applyLin (idMat n) v = v := by
  funext a; simp only [applyLin, idMat]; exact sumFin_ite_mul_left a v

private lemma compMat_id_left {m n : Nat} (f : Fin n → Fin m → Rat) :
    compMat (idMat n) f = f := by
  funext a k; simp only [compMat, idMat]; exact sumFin_ite_mul_left a (fun b => f b k)

private lemma compMat_id_right {m n : Nat} (f : Fin n → Fin m → Rat) :
    compMat f (idMat m) = f := by
  funext a k; simp only [compMat, idMat]; exact sumFin_ite_mul_right' k (fun b => f a b)

private lemma applyLin_zero {m n : Nat} (M : Fin n → Fin m → Rat) :
    applyLin M (fun _ => 0) = fun _ => 0 := by
  funext a; simp only [applyLin]
  rw [sumFin_congr (fun k => rat_mul_zero (M a k)), sumFin_zero]

private lemma applyLin_sub {m n : Nat} (M : Fin n → Fin m → Rat) (u v : Fin m → Rat) :
    applyLin M (fun k => u k - v k) = fun a => applyLin M u a - applyLin M v a := by
  funext a; simp only [applyLin]
  rw [sumFin_congr (fun k => rat_mul_sub (M a k) (u k) (v k)), sumFin_sub]

private lemma applyLin_smul {m n : Nat} (M : Fin n → Fin m → Rat) (c : Rat) (u : Fin m → Rat) :
    applyLin M (fun k => c * u k) = fun a => c * applyLin M u a := by
  funext a; simp only [applyLin]
  rw [sumFin_congr (fun k => by ac_rfl : ∀ k, M a k * (c * u k) = c * (M a k * u k)),
      sumFin_mul_left]

private lemma applyLin_compMat {l m n : Nat} (g : Fin n → Fin m → Rat)
    (f : Fin m → Fin l → Rat) (v : Fin l → Rat) :
    applyLin (compMat g f) v = applyLin g (applyLin f v) := by
  funext a
  simp only [applyLin, compMat]
  rw [sumFin_congr (fun k => (sumFin_mul_right _ _).symm), sumFin_swap]
  apply sumFin_congr; intro b
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro k
  ac_rfl

private lemma compMat_assoc {k l m n : Nat}
    (h : Fin n → Fin m → Rat) (g : Fin m → Fin l → Rat) (f : Fin l → Fin k → Rat) :
    compMat (compMat h g) f = compMat h (compMat g f) := by
  funext a x
  simp only [compMat]
  rw [sumFin_congr (fun b => (sumFin_mul_right _ _).symm), sumFin_swap]
  apply sumFin_congr; intro c
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro b
  ac_rfl

private lemma applyLin_stdBasis {m n : Nat} (M : Fin n → Fin m → Rat) (k : Fin m) :
    applyLin M (fun i => if i = k then 1 else 0) = fun a => M a k := by
  funext a
  simp only [applyLin]
  exact sumFin_ite_mul_right' k (fun i => M a i)

private lemma mat_ext_applyLin {m n : Nat} (M₁ M₂ : Fin n → Fin m → Rat)
    (h : ∀ v : Fin m → Rat, applyLin M₁ v = applyLin M₂ v) : M₁ = M₂ := by
  funext a k
  have hk := congrFun (h (fun i => if i = k then 1 else 0)) a
  rw [applyLin_stdBasis, applyLin_stdBasis] at hk
  exact hk

private lemma isCoalgHom_id {n : Nat} (C : FinCoalgData n) : IsCoalgHom C C (idMat n) := by
  constructor
  · intro k a b
    simp only [idMat]
    rw [sumFin_ite_mul_right' k (fun c => C.Δ c a b)]
    symm
    have h1 : ∀ i : Fin n,
        sumFin n (fun j => C.Δ k i j * (if a = i then (1 : Rat) else 0) * (if b = j then 1 else 0)) =
        C.Δ k i b * (if a = i then 1 else 0) := by
      intro i
      exact sumFin_ite_mul_right b (fun j => C.Δ k i j * (if a = i then 1 else 0))
    rw [sumFin_congr h1]
    exact sumFin_ite_mul_right a (fun i => C.Δ k i b)
  · intro k
    simp only [idMat]
    exact sumFin_ite_mul_right' k C.ε

private lemma isCoalgHom_comp {l m n : Nat}
    {T : FinCoalgData l} {D : FinCoalgData m} {C : FinCoalgData n}
    {g : Fin n → Fin m → Rat} {f : Fin m → Fin l → Rat}
    (hg : IsCoalgHom D C g) (hf : IsCoalgHom T D f) :
    IsCoalgHom T C (compMat g f) := by
  constructor
  · intro k a b
    simp only [compMat]
    have hL : sumFin n (fun c => C.Δ c a b * sumFin m (fun d => g c d * f d k)) =
        sumFin m (fun d => sumFin n (fun c => C.Δ c a b * g c d) * f d k) := by
      rw [sumFin_congr (fun c => (sumFin_mul_left _ _).symm), sumFin_swap]
      apply sumFin_congr; intro d
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro c; ac_rfl
    rw [hL, sumFin_congr (fun d => by rw [hg.1 d a b])]
    have hM : sumFin m (fun d =>
          sumFin m (fun i => sumFin m (fun j => D.Δ d i j * g a i * g b j)) * f d k) =
        sumFin m (fun i => sumFin m (fun j =>
          sumFin m (fun d => D.Δ d i j * f d k) * g a i * g b j)) := by
      rw [sumFin_congr (fun d => (sumFin_mul_right _ _).symm), sumFin_swap]
      apply sumFin_congr; intro i
      rw [sumFin_congr (fun d => (sumFin_mul_right _ _).symm), sumFin_swap]
      apply sumFin_congr; intro j
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr; intro d; ac_rfl
    rw [hM, sumFin_congr (fun i => sumFin_congr (fun j => by rw [hf.1 k i j]))]
    symm
    have hR1 : ∀ u v : Fin l,
        T.Δ k u v * sumFin m (fun i => g a i * f i u) * sumFin m (fun j => g b j * f j v) =
        sumFin m (fun i => sumFin m (fun j => T.Δ k u v * f i u * f j v * g a i * g b j)) := by
      intro u v
      rw [← sumFin_mul_left (T.Δ k u v) (fun i => g a i * f i u)]
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j; ac_rfl
    rw [sumFin_congr (fun u => sumFin_congr (fun v => hR1 u v))]
    rw [sumFin_congr (fun u => sumFin_swap _), sumFin_swap]
    apply sumFin_congr; intro i
    rw [sumFin_congr (fun u => sumFin_swap _), sumFin_swap]
    apply sumFin_congr; intro j
    rw [← sumFin_mul_right, ← sumFin_mul_right]
    apply sumFin_congr; intro u
    rw [← sumFin_mul_right, ← sumFin_mul_right]
  · intro k
    simp only [compMat]
    rw [sumFin_congr (fun c => (sumFin_mul_left _ _).symm), sumFin_swap]
    have h1 : ∀ d : Fin m, sumFin n (fun c => C.ε c * (g c d * f d k)) = D.ε d * f d k := by
      intro d
      rw [← hg.2 d, ← sumFin_mul_right]
      apply sumFin_congr; intro c; ac_rfl
    rw [sumFin_congr h1]
    exact hf.2 k

/-! ## Section 2: Finite-Dimensional Linear Algebra over Rat -/

private lemma exists_right_inv {m n : Nat} (f : Fin n → Fin m → Rat) (hsurj : IsSurj f) :
    ∃ s : Fin m → Fin n → Rat, compMat f s = idMat n := by
  have hex : ∀ b : Fin n, ∃ v : Fin m → Rat, applyLin f v = (fun a => if a = b then 1 else 0) :=
    fun b => hsurj (fun a => if a = b then 1 else 0)
  refine ⟨fun k b => Classical.choose (hex b) k, ?_⟩
  funext a b
  exact congrFun (Classical.choose_spec (hex b)) a

private def IsSubspace {m : Nat} (W : (Fin m → Rat) → Prop) : Prop :=
  W (fun _ => 0) ∧
  (∀ u v, W u → W v → W (fun i => u i + v i)) ∧
  (∀ c u, W u → W (fun i => c * u i))

private lemma IsSubspace.sub {m : Nat} {W : (Fin m → Rat) → Prop} (hW : IsSubspace W)
    {u v : Fin m → Rat} (hu : W u) (hv : W v) : W (fun i => u i - v i) := by
  have hneg : W (fun i => (-1 : Rat) * v i) := hW.2.2 (-1) v hv
  have hsum := hW.2.1 u (fun i => (-1 : Rat) * v i) hu hneg
  have heq : (fun i => u i + (-1 : Rat) * v i) = (fun i => u i - v i) := by
    funext i
    rw [rat_neg_mul, rat_one_mul, ← rat_sub_eq_add_neg]
  rw [heq] at hsum
  exact hsum

private def snocVec {m : Nat} (u : Fin m → Rat) (c : Rat) : Fin (m + 1) → Rat :=
  fun i => if h : i.val < m then u ⟨i.val, h⟩ else c

private def initVec {m : Nat} (v : Fin (m + 1) → Rat) : Fin m → Rat :=
  fun i => v i.castSucc

private lemma snocVec_init_last {m : Nat} (v : Fin (m + 1) → Rat) :
    snocVec (initVec v) (v ⟨m, Nat.lt_succ_self m⟩) = v := by
  funext i
  simp only [snocVec, initVec]
  by_cases h : i.val < m
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]
    have hi := i.isLt
    have hm : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
    rw [hm]

private theorem exists_quotient_proj :
    ∀ (m : Nat) (W : (Fin m → Rat) → Prop), IsSubspace W →
      ∃ (q : Nat) (π : Fin q → Fin m → Rat) (σ : Fin m → Fin q → Rat),
        compMat π σ = idMat q ∧
        (∀ v : Fin m → Rat, applyLin π v = (fun _ => 0) ↔ W v)
  | 0, W, hW => by
    refine ⟨0, fun a => Fin.elim0 a, fun i => Fin.elim0 i, ?_, ?_⟩
    · funext a; exact Fin.elim0 a
    · intro v
      have hv : v = fun _ => 0 := by funext i; exact Fin.elim0 i
      rw [hv]
      exact ⟨fun _ => hW.1, fun _ => by funext a; exact Fin.elim0 a⟩
  | m + 1, W, hW => by
    let W' : (Fin m → Rat) → Prop := fun u => W (snocVec u 0)
    have hW' : IsSubspace W' := by
      refine ⟨?_, ?_, ?_⟩
      · have h0 : snocVec (fun _ : Fin m => (0 : Rat)) 0 = fun _ => 0 := by
          funext i; simp only [snocVec]; split <;> rfl
        rw [show W' (fun _ => 0) ↔ W (snocVec (fun _ => 0) 0) from Iff.rfl, h0]
        exact hW.1
      · intro u v hu hv
        have hadd : snocVec (fun i => u i + v i) 0 =
            fun i => snocVec u 0 i + snocVec v 0 i := by
          funext i; simp only [snocVec]; split
          · rfl
          · exact (rat_add_zero 0).symm
        rw [show W' (fun i => u i + v i) ↔ W (snocVec (fun i => u i + v i) 0) from Iff.rfl, hadd]
        exact hW.2.1 _ _ hu hv
      · intro c u hu
        have hsmul : snocVec (fun i => c * u i) 0 = fun i => c * snocVec u 0 i := by
          funext i; simp only [snocVec]; split
          · rfl
          · exact (rat_mul_zero c).symm
        rw [show W' (fun i => c * u i) ↔ W (snocVec (fun i => c * u i) 0) from Iff.rfl, hsmul]
        exact hW.2.2 c _ hu
    obtain ⟨q', π', σ', hsec', hker'⟩ := exists_quotient_proj m W' hW'
    by_cases hex : ∃ u : Fin m → Rat, W (snocVec u 1)
    · obtain ⟨u, hu⟩ := hex
      let π : Fin q' → Fin (m + 1) → Rat :=
        fun a i => if h : i.val < m then π' a ⟨i.val, h⟩ else -(applyLin π' u a)
      let σ : Fin (m + 1) → Fin q' → Rat :=
        fun i b => if h : i.val < m then σ' ⟨i.val, h⟩ b else 0
      refine ⟨q', π, σ, ?_, ?_⟩
      · funext a b
        simp only [compMat, sumFin]
        have hlast : π a ⟨m, Nat.lt_succ_self m⟩ * σ ⟨m, Nat.lt_succ_self m⟩ b = 0 := by
          simp only [σ, Nat.lt_irrefl, ↓reduceDIte, rat_mul_zero]
        rw [hlast, rat_add_zero]
        have hpre : ∀ i : Fin m, π a i.castSucc * σ i.castSucc b = π' a i * σ' i b := by
          intro i; simp only [π, σ, Fin.val_castSucc, i.isLt, ↓reduceDIte]
        rw [sumFin_congr hpre]
        exact congrFun (congrFun hsec' a) b
      · intro v
        let vl : Rat := v ⟨m, Nat.lt_succ_self m⟩
        let d : Fin m → Rat := fun i => initVec v i - vl * u i
        have hpi_v : applyLin π v = applyLin π' d := by
          funext a
          simp only [applyLin, sumFin]
          have hpre : ∀ i : Fin m, π a i.castSucc * v i.castSucc = π' a i * initVec v i := by
            intro i; simp only [π, initVec, Fin.val_castSucc, i.isLt, ↓reduceDIte]
          have hlast : π a ⟨m, Nat.lt_succ_self m⟩ * v ⟨m, Nat.lt_succ_self m⟩ =
              -(vl * applyLin π' u a) := by
            simp only [π, Nat.lt_irrefl, ↓reduceDIte]
            rw [rat_neg_mul, Rat.mul_comm]
          rw [sumFin_congr hpre, hlast, ← rat_sub_eq_add_neg]
          have hd : applyLin π' d a = applyLin π' (initVec v) a - vl * applyLin π' u a := by
            have h1 := congrFun (applyLin_sub π' (initVec v) (fun i => vl * u i)) a
            have h2 := congrFun (applyLin_smul π' vl u) a
            rw [h1, h2]
          exact hd.symm
        have hdecomp : snocVec d 0 = fun i => v i - vl * snocVec u 1 i := by
          funext i
          simp only [snocVec, d, initVec]
          by_cases h : i.val < m
          · rw [dif_pos h, dif_pos h]; rfl
          · rw [dif_neg h, dif_neg h]
            have hi := i.isLt
            have hm : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
            rw [hm, rat_mul_one, Rat.sub_self]
        rw [hpi_v, hker' d]
        show W (snocVec d 0) ↔ W v
        rw [hdecomp]
        constructor
        · intro hsub
          have hsc : W (fun i => vl * snocVec u 1 i) := hW.2.2 vl _ hu
          have hadd := hW.2.1 _ _ hsub hsc
          have heq : (fun i => (v i - vl * snocVec u 1 i) + vl * snocVec u 1 i) = v := by
            funext i; exact rat_sub_add_cancel _ _
          rw [heq] at hadd
          exact hadd
        · intro hv
          exact hW.sub hv (hW.2.2 vl _ hu)
    · let π : Fin (q' + 1) → Fin (m + 1) → Rat :=
        fun a i =>
          if ha : a.val < q' then
            if hi : i.val < m then π' ⟨a.val, ha⟩ ⟨i.val, hi⟩ else 0
          else
            if i.val < m then 0 else 1
      let σ : Fin (m + 1) → Fin (q' + 1) → Rat :=
        fun i b =>
          if hb : b.val < q' then
            if hi : i.val < m then σ' ⟨i.val, hi⟩ ⟨b.val, hb⟩ else 0
          else
            if i.val < m then 0 else 1
      refine ⟨q' + 1, π, σ, ?_, ?_⟩
      · funext a b
        simp only [compMat, idMat, sumFin]
        by_cases ha : a.val < q'
        · by_cases hb : b.val < q'
          · have hlast : π a ⟨m, Nat.lt_succ_self m⟩ * σ ⟨m, Nat.lt_succ_self m⟩ b = 0 := by
              simp only [π, σ, ha, hb, Nat.lt_irrefl, ↓reduceDIte, rat_mul_zero]
            rw [hlast, rat_add_zero]
            have hpre : ∀ i : Fin m,
                π a i.castSucc * σ i.castSucc b = π' ⟨a.val, ha⟩ i * σ' i ⟨b.val, hb⟩ := by
              intro i; simp only [π, σ, ha, hb, Fin.val_castSucc, i.isLt, ↓reduceDIte]
            rw [sumFin_congr hpre]
            have hsec_ab : sumFin m (fun i => π' ⟨a.val, ha⟩ i * σ' i ⟨b.val, hb⟩) =
                idMat q' ⟨a.val, ha⟩ ⟨b.val, hb⟩ :=
              congrFun (congrFun hsec' ⟨a.val, ha⟩) ⟨b.val, hb⟩
            rw [hsec_ab]
            simp only [idMat]
            by_cases hab : a = b
            · have hab' : (⟨a.val, ha⟩ : Fin q') = ⟨b.val, hb⟩ :=
                Fin.ext (congrArg (Fin.val : Fin (q' + 1) → Nat) hab)
              rw [if_pos hab', if_pos hab]
            · have hab' : (⟨a.val, ha⟩ : Fin q') ≠ ⟨b.val, hb⟩ :=
                fun heq => hab (Fin.ext (congrArg (Fin.val : Fin q' → Nat) heq))
              rw [if_neg hab', if_neg hab]
          · have hlast : π a ⟨m, Nat.lt_succ_self m⟩ * σ ⟨m, Nat.lt_succ_self m⟩ b = 0 := by
              simp only [π, σ, ha, hb, Nat.lt_irrefl, ↓reduceDIte, rat_zero_mul]
            have hpre : ∀ i : Fin m, π a i.castSucc * σ i.castSucc b = 0 := by
              intro i; simp only [π, σ, ha, hb, Fin.val_castSucc, i.isLt, ↓reduceDIte, ↓reduceIte,
                rat_mul_zero]
            have hne : a ≠ b := fun heq => hb (heq ▸ ha)
            rw [sumFin_congr hpre, sumFin_zero, hlast, rat_add_zero, if_neg hne]
        · by_cases hb : b.val < q'
          · have hlast : π a ⟨m, Nat.lt_succ_self m⟩ * σ ⟨m, Nat.lt_succ_self m⟩ b = 0 := by
              simp only [π, σ, ha, hb, Nat.lt_irrefl, ↓reduceDIte, rat_mul_zero]
            have hpre : ∀ i : Fin m, π a i.castSucc * σ i.castSucc b = 0 := by
              intro i; simp only [π, σ, ha, hb, Fin.val_castSucc, i.isLt, ↓reduceDIte, ↓reduceIte,
                rat_zero_mul]
            have hne : a ≠ b := fun heq => ha (heq ▸ hb)
            rw [sumFin_congr hpre, sumFin_zero, hlast, rat_add_zero, if_neg hne]
          · have hlast : π a ⟨m, Nat.lt_succ_self m⟩ * σ ⟨m, Nat.lt_succ_self m⟩ b = 1 := by
              simp only [π, σ, ha, hb, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, rat_mul_one]
            have hpre : ∀ i : Fin m, π a i.castSucc * σ i.castSucc b = 0 := by
              intro i; simp only [π, σ, ha, hb, Fin.val_castSucc, i.isLt, ↓reduceDIte, ↓reduceIte,
                rat_zero_mul]
            have ha' := a.isLt; have hb' := b.isLt
            have heq : a = b := Fin.ext (by omega)
            rw [sumFin_congr hpre, sumFin_zero, hlast, rat_zero_add, if_pos heq]
      · intro v
        have hpi_init : ∀ a : Fin q', applyLin π v a.castSucc = applyLin π' (initVec v) a := by
          intro a
          simp only [applyLin, sumFin]
          have hlast : π a.castSucc ⟨m, Nat.lt_succ_self m⟩ * v ⟨m, Nat.lt_succ_self m⟩ = 0 := by
            simp only [π, Fin.val_castSucc, a.isLt, Nat.lt_irrefl, ↓reduceDIte, rat_zero_mul]
          have hpre : ∀ i : Fin m,
              π a.castSucc i.castSucc * v i.castSucc = π' a i * initVec v i := by
            intro i; simp only [π, initVec, Fin.val_castSucc, a.isLt, i.isLt, ↓reduceDIte]
          rw [sumFin_congr hpre, hlast, rat_add_zero]
        have hpi_last : applyLin π v ⟨q', Nat.lt_succ_self q'⟩ = v ⟨m, Nat.lt_succ_self m⟩ := by
          simp only [applyLin, sumFin]
          have hpre : ∀ i : Fin m, π ⟨q', Nat.lt_succ_self q'⟩ i.castSucc * v i.castSucc = 0 := by
            intro i
            simp only [π, Nat.lt_irrefl, Fin.val_castSucc, i.isLt, ↓reduceDIte, ↓reduceIte,
              rat_zero_mul]
          have hlast : π ⟨q', Nat.lt_succ_self q'⟩ ⟨m, Nat.lt_succ_self m⟩ *
              v ⟨m, Nat.lt_succ_self m⟩ = v ⟨m, Nat.lt_succ_self m⟩ := by
            simp only [π, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, rat_one_mul]
          rw [sumFin_congr hpre, sumFin_zero, hlast, rat_zero_add]
        constructor
        · intro h0
          have hvl : v ⟨m, Nat.lt_succ_self m⟩ = 0 := by
            rw [← hpi_last]; exact congrFun h0 ⟨q', Nat.lt_succ_self q'⟩
          have hinit0 : applyLin π' (initVec v) = fun _ => 0 := by
            funext a; rw [← hpi_init a]; exact congrFun h0 a.castSucc
          have hWin : W (snocVec (initVec v) 0) := (hker' (initVec v)).mp hinit0
          rw [← hvl, snocVec_init_last] at hWin
          exact hWin
        · intro hv
          have hvl : v ⟨m, Nat.lt_succ_self m⟩ = 0 := by
            by_cases hne : v ⟨m, Nat.lt_succ_self m⟩ = 0
            · exact hne
            · exfalso; apply hex
              refine ⟨fun i => (v ⟨m, Nat.lt_succ_self m⟩)⁻¹ * initVec v i, ?_⟩
              have hsc := hW.2.2 (v ⟨m, Nat.lt_succ_self m⟩)⁻¹ v hv
              have heq : (fun i => (v ⟨m, Nat.lt_succ_self m⟩)⁻¹ * v i) =
                  snocVec (fun i => (v ⟨m, Nat.lt_succ_self m⟩)⁻¹ * initVec v i) 1 := by
                funext i
                simp only [snocVec, initVec]
                by_cases hi : i.val < m
                · rw [dif_pos hi]; rfl
                · rw [dif_neg hi]
                  have hi' := i.isLt
                  have hm : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
                  rw [hm, Rat.mul_comm, Rat.mul_inv_cancel _ hne]
              rw [heq] at hsc
              exact hsc
          have hWin : W' (initVec v) := by
            show W (snocVec (initVec v) 0)
            rw [← hvl, snocVec_init_last]; exact hv
          have hinit0 : applyLin π' (initVec v) = fun _ => 0 := (hker' (initVec v)).mpr hWin
          funext a
          by_cases ha : a.val < q'
          · have ha' : a = (⟨a.val, ha⟩ : Fin q').castSucc := Fin.ext rfl
            rw [ha', hpi_init ⟨a.val, ha⟩, hinit0]
          · have ha_lt := a.isLt
            have ha' : a = ⟨q', Nat.lt_succ_self q'⟩ := Fin.ext (show a.val = q' by omega)
            rw [ha', hpi_last, hvl]

/-! ## Section 3: Part 1a & Part 1b (Kernel Pair, Coideal I_f, Quotient Coalgebra, Regular Epimorphisms) -/

private lemma pairMap_inCotensor {l m n : Nat}
    {T : FinCoalgData l} {D : FinCoalgData m}
    {f : Fin n → Fin m → Rat} {g h : Fin m → Fin l → Rat}
    (hT : IsCoalg T) (hg : IsCoalgHom T D g) (hh : IsCoalgHom T D h)
    (heq : compMat f g = compMat f h) (t : Fin l) :
    InCotensor D f (pairMap T g h t) := by
  intro i a j
  have hLHS :
      sumFin m (fun p => sumFin m (fun r => pairMap T g h t p j * D.Δ p i r * f a r)) =
      sumFin l (fun x => sumFin l (fun y => sumFin l (fun v =>
        sumFin l (fun u => T.Δ t u v * T.Δ u x y) * g i x * compMat f g a y * h j v))) := by
    simp only [pairMap]
    rw [sumFin_swap]
    have h1 : ∀ r : Fin m,
        sumFin m (fun p => sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g p u * h j v)) *
          D.Δ p i r * f a r) =
        sumFin l (fun u => sumFin l (fun v =>
          T.Δ t u v * sumFin m (fun p => D.Δ p i r * g p u) * h j v * f a r)) := by
      intro r
      have h1a : ∀ p : Fin m,
          sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g p u * h j v)) * D.Δ p i r * f a r =
          sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g p u * h j v * D.Δ p i r * f a r)) := by
        intro p
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro u
        rw [← sumFin_mul_right, ← sumFin_mul_right]
      rw [sumFin_congr h1a, sumFin_swap]
      apply sumFin_congr; intro u
      rw [sumFin_swap]
      apply sumFin_congr; intro v
      symm
      rw [← sumFin_mul_left (T.Δ t u v), ← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr; intro p; ac_rfl
    rw [sumFin_congr h1]
    rw [sumFin_congr (fun r => sumFin_congr (fun u => sumFin_congr (fun v => by
      rw [hg.1 u i r])))]
    rw [sumFin_swap]
    have h2 : ∀ u : Fin l,
        sumFin m (fun r => sumFin l (fun v =>
          T.Δ t u v * sumFin l (fun x => sumFin l (fun y => T.Δ u x y * g i x * g r y)) *
            h j v * f a r)) =
        sumFin l (fun x => sumFin l (fun y => sumFin l (fun v =>
          T.Δ t u v * T.Δ u x y * g i x * compMat f g a y * h j v))) := by
      intro u
      rw [sumFin_swap]
      have h2' : ∀ v : Fin l,
          sumFin m (fun r =>
            T.Δ t u v * sumFin l (fun x => sumFin l (fun y => T.Δ u x y * g i x * g r y)) *
              h j v * f a r) =
          sumFin l (fun x => sumFin l (fun y =>
            T.Δ t u v * T.Δ u x y * g i x * compMat f g a y * h j v)) := by
        intro v
        have h2a : ∀ r : Fin m,
            T.Δ t u v * sumFin l (fun x => sumFin l (fun y => T.Δ u x y * g i x * g r y)) *
              h j v * f a r =
            sumFin l (fun x => sumFin l (fun y =>
              T.Δ t u v * (T.Δ u x y * g i x * g r y) * h j v * f a r)) := by
          intro r
          rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right]
          apply sumFin_congr; intro x
          rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right]
        rw [sumFin_congr h2a, sumFin_swap]
        apply sumFin_congr; intro x
        rw [sumFin_swap]
        apply sumFin_congr; intro y
        simp only [compMat]
        rw [← sumFin_mul_left, ← sumFin_mul_right]
        apply sumFin_congr; intro r; ac_rfl
      rw [sumFin_congr h2', sumFin_swap]
      apply sumFin_congr; intro x
      exact sumFin_swap _
    rw [sumFin_congr h2, sumFin_swap]
    apply sumFin_congr; intro x
    rw [sumFin_swap]
    apply sumFin_congr; intro y
    rw [sumFin_swap]
    apply sumFin_congr; intro v
    rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
  have hRHS :
      sumFin m (fun q => sumFin m (fun s => pairMap T g h t i q * D.Δ q s j * f a s)) =
      sumFin l (fun x => sumFin l (fun y => sumFin l (fun v =>
        sumFin l (fun u => T.Δ t x u * T.Δ u y v) * g i x * compMat f h a y * h j v))) := by
    simp only [pairMap]
    rw [sumFin_swap]
    have h1 : ∀ s : Fin m,
        sumFin m (fun q => sumFin l (fun x => sumFin l (fun u => T.Δ t x u * g i x * h q u)) *
          D.Δ q s j * f a s) =
        sumFin l (fun x => sumFin l (fun u =>
          T.Δ t x u * g i x * sumFin m (fun q => D.Δ q s j * h q u) * f a s)) := by
      intro s
      have h1a : ∀ q : Fin m,
          sumFin l (fun x => sumFin l (fun u => T.Δ t x u * g i x * h q u)) * D.Δ q s j * f a s =
          sumFin l (fun x => sumFin l (fun u => T.Δ t x u * g i x * h q u * D.Δ q s j * f a s)) := by
        intro q
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro x
        rw [← sumFin_mul_right, ← sumFin_mul_right]
      rw [sumFin_congr h1a, sumFin_swap]
      apply sumFin_congr; intro x
      rw [sumFin_swap]
      apply sumFin_congr; intro u
      symm
      rw [← sumFin_mul_left (T.Δ t x u * g i x), ← sumFin_mul_right]
      apply sumFin_congr; intro q; ac_rfl
    rw [sumFin_congr h1]
    rw [sumFin_congr (fun s => sumFin_congr (fun x => sumFin_congr (fun u => by
      rw [hh.1 u s j])))]
    rw [sumFin_swap]
    apply sumFin_congr; intro x
    rw [sumFin_swap]
    have h2 : ∀ u : Fin l,
        sumFin m (fun s =>
          T.Δ t x u * g i x * sumFin l (fun y => sumFin l (fun v => T.Δ u y v * h s y * h j v)) *
            f a s) =
        sumFin l (fun y => sumFin l (fun v =>
          T.Δ t x u * T.Δ u y v * g i x * compMat f h a y * h j v)) := by
      intro u
      have h2a : ∀ s : Fin m,
          T.Δ t x u * g i x * sumFin l (fun y => sumFin l (fun v => T.Δ u y v * h s y * h j v)) *
            f a s =
          sumFin l (fun y => sumFin l (fun v =>
            T.Δ t x u * g i x * (T.Δ u y v * h s y * h j v) * f a s)) := by
        intro s
        rw [← sumFin_mul_left, ← sumFin_mul_right]
        apply sumFin_congr; intro y
        rw [← sumFin_mul_left, ← sumFin_mul_right]
      rw [sumFin_congr h2a, sumFin_swap]
      apply sumFin_congr; intro y
      rw [sumFin_swap]
      apply sumFin_congr; intro v
      simp only [compMat]
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro s; ac_rfl
    rw [sumFin_congr h2, sumFin_swap]
    apply sumFin_congr; intro y
    rw [sumFin_swap]
    apply sumFin_congr; intro v
    rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
  rw [hLHS, hRHS, heq]
  apply sumFin_congr; intro x
  apply sumFin_congr; intro y
  apply sumFin_congr; intro v
  rw [hT.1 t x y v]

private lemma pi1_pairMap {l m : Nat}
    {T : FinCoalgData l} {D : FinCoalgData m}
    {g h : Fin m → Fin l → Rat}
    (hT : IsCoalg T) (hh : IsCoalgHom T D h) (t : Fin l) :
    pi1 D (pairMap T g h t) = fun i => g i t := by
  funext i
  simp only [pi1, pairMap]
  rw [sumFin_congr (fun j => (sumFin_mul_right _ _).symm), sumFin_swap]
  have h1 : ∀ u : Fin l,
      sumFin m (fun j => sumFin l (fun v => T.Δ t u v * g i u * h j v) * D.ε j) =
      g i u * sumFin l (fun v => T.Δ t u v * T.ε v) := by
    intro u
    rw [sumFin_congr (fun j => (sumFin_mul_right _ _).symm), sumFin_swap]
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro v
    rw [← hh.2 v, ← sumFin_mul_left, ← sumFin_mul_left]
    apply sumFin_congr; intro j; ac_rfl
  rw [sumFin_congr h1]
  rw [sumFin_congr (fun u => by rw [hT.2.2 t u])]
  exact sumFin_ite_mul_right t (fun u => g i u)

private lemma pi2_pairMap {l m : Nat}
    {T : FinCoalgData l} {D : FinCoalgData m}
    {g h : Fin m → Fin l → Rat}
    (hT : IsCoalg T) (hg : IsCoalgHom T D g) (t : Fin l) :
    pi2 D (pairMap T g h t) = fun j => h j t := by
  funext j
  simp only [pi2, pairMap]
  rw [sumFin_congr (fun i => (sumFin_mul_left _ _).symm), sumFin_swap]
  have h1 : ∀ u : Fin l,
      sumFin m (fun i => D.ε i * sumFin l (fun v => T.Δ t u v * g i u * h j v)) =
      sumFin l (fun v => T.ε u * T.Δ t u v * h j v) := by
    intro u
    rw [sumFin_congr (fun i => (sumFin_mul_left _ _).symm), sumFin_swap]
    apply sumFin_congr; intro v
    rw [← hg.2 u, ← sumFin_mul_right, ← sumFin_mul_right]
    apply sumFin_congr; intro i; ac_rfl
  rw [sumFin_congr h1, sumFin_swap]
  rw [sumFin_congr (fun v => by rw [sumFin_mul_right, hT.2.1 t v])]
  exact sumFin_ite_mul_left t (fun v => h j v)

private lemma inCotensor_equalizes_f {m n : Nat}
    {D : FinCoalgData m} {f : Fin n → Fin m → Rat}
    (hD : IsCoalg D) {z : Fin m → Fin m → Rat} (hz : InCotensor D f z) :
    applyLin f (pi1 D z) = applyLin f (pi2 D z) := by
  funext a
  have hsum :
      sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j *
        sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)))) =
      sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j *
        sumFin m (fun q => sumFin m (fun s => z i q * D.Δ q s j * f a s)))) :=
    sumFin_congr (fun i => sumFin_congr (fun j => congrArg (D.ε i * D.ε j * ·) (hz i a j)))
  have hL :
      sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j *
        sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)))) =
      applyLin f (pi1 D z) a := by
    have h1 : ∀ i j : Fin m,
        D.ε i * D.ε j * sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)) =
        sumFin m (fun p => sumFin m (fun r => D.ε i * D.ε j * (z p j * D.Δ p i r * f a r))) := by
      intro i j
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro p
      rw [← sumFin_mul_left]
    rw [sumFin_congr (fun i => sumFin_congr (fun j => h1 i j))]
    rw [sumFin_congr (fun i => sumFin_swap _), sumFin_swap]
    have hstep : ∀ p : Fin m,
        sumFin m (fun i => sumFin m (fun j => sumFin m (fun r =>
          D.ε i * D.ε j * (z p j * D.Δ p i r * f a r)))) =
        f a p * pi1 D z p := by
      intro p
      rw [sumFin_congr (fun i => sumFin_swap _), sumFin_swap]
      have hr : ∀ r : Fin m,
          sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j * (z p j * D.Δ p i r * f a r))) =
          (if p = r then (1 : Rat) else 0) * (f a r * pi1 D z p) := by
        intro r
        rw [← hD.2.1 p r, ← sumFin_mul_right]
        apply sumFin_congr; intro i
        simp only [pi1]
        rw [← sumFin_mul_left, ← sumFin_mul_left]
        apply sumFin_congr; intro j; ac_rfl
      rw [sumFin_congr hr]
      exact sumFin_ite_mul_left p (fun r => f a r * pi1 D z p)
    rw [sumFin_congr hstep]; rfl
  have hR :
      sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j *
        sumFin m (fun q => sumFin m (fun s => z i q * D.Δ q s j * f a s)))) =
      applyLin f (pi2 D z) a := by
    have h1 : ∀ i j : Fin m,
        D.ε i * D.ε j * sumFin m (fun q => sumFin m (fun s => z i q * D.Δ q s j * f a s)) =
        sumFin m (fun q => sumFin m (fun s => D.ε i * D.ε j * (z i q * D.Δ q s j * f a s))) := by
      intro i j
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro q
      rw [← sumFin_mul_left]
    rw [sumFin_congr (fun i => sumFin_congr (fun j => h1 i j))]
    rw [sumFin_congr (fun i => sumFin_swap _), sumFin_swap]
    have hstep : ∀ q : Fin m,
        sumFin m (fun i => sumFin m (fun j => sumFin m (fun s =>
          D.ε i * D.ε j * (z i q * D.Δ q s j * f a s)))) =
        f a q * pi2 D z q := by
      intro q
      rw [sumFin_congr (fun i => sumFin_swap _), sumFin_swap]
      have hs : ∀ s : Fin m,
          sumFin m (fun i => sumFin m (fun j => D.ε i * D.ε j * (z i q * D.Δ q s j * f a s))) =
          (if q = s then (1 : Rat) else 0) * (f a s * pi2 D z q) := by
        intro s
        rw [← hD.2.2 q s, ← sumFin_mul_right, sumFin_swap]
        apply sumFin_congr; intro j
        simp only [pi2]
        rw [← sumFin_mul_left, ← sumFin_mul_left]
        apply sumFin_congr; intro i; ac_rfl
      rw [sumFin_congr hs]
      exact sumFin_ite_mul_left q (fun s => f a s * pi2 D z q)
    rw [sumFin_congr hstep]; rfl
  rw [← hL, ← hR]
  exact hsum

private lemma inCotensorDiff_inKer {m n : Nat}
    {D : FinCoalgData m} {f : Fin n → Fin m → Rat}
    (hD : IsCoalg D) {v : Fin m → Rat} (hv : InCotensorDiff D f v) :
    InKer f v := by
  obtain ⟨z, hz, rfl⟩ := hv
  funext a
  change applyLin f (fun i => pi1 D z i - pi2 D z i) a = 0
  rw [congrFun (applyLin_sub f (pi1 D z) (pi2 D z)) a, inCotensor_equalizes_f hD hz, Rat.sub_self]

private lemma isSubspace_inCotensorDiff {m n : Nat} (D : FinCoalgData m)
    (f : Fin n → Fin m → Rat) : IsSubspace (InCotensorDiff D f) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro i a j
      rw [sumFin_congr (fun p => by
            rw [sumFin_congr (fun r => by rw [rat_zero_mul, rat_zero_mul]), sumFin_zero]),
          sumFin_zero]
      symm
      rw [sumFin_congr (fun q => by
            rw [sumFin_congr (fun s => by rw [rat_zero_mul, rat_zero_mul]), sumFin_zero]),
          sumFin_zero]
    · funext i
      simp only [piDiff, pi1, pi2]
      rw [sumFin_congr (fun j => rat_zero_mul _), sumFin_zero,
          sumFin_congr (fun j => rat_mul_zero _), sumFin_zero, Rat.sub_self]
  · intro u v ⟨z₁, hz₁, hu⟩ ⟨z₂, hz₂, hv⟩
    refine ⟨fun i j => z₁ i j + z₂ i j, ?_, ?_⟩
    · intro i a j
      have hL : sumFin m (fun p => sumFin m (fun r => (z₁ p j + z₂ p j) * D.Δ p i r * f a r)) =
          sumFin m (fun p => sumFin m (fun r => z₁ p j * D.Δ p i r * f a r)) +
          sumFin m (fun p => sumFin m (fun r => z₂ p j * D.Δ p i r * f a r)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro p
        rw [← sumFin_add]
        apply sumFin_congr; intro r
        rw [rat_add_mul, rat_add_mul]
      have hR : sumFin m (fun q => sumFin m (fun s => (z₁ i q + z₂ i q) * D.Δ q s j * f a s)) =
          sumFin m (fun q => sumFin m (fun s => z₁ i q * D.Δ q s j * f a s)) +
          sumFin m (fun q => sumFin m (fun s => z₂ i q * D.Δ q s j * f a s)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro q
        rw [← sumFin_add]
        apply sumFin_congr; intro s
        rw [rat_add_mul, rat_add_mul]
      rw [hL, hR, hz₁ i a j, hz₂ i a j]
    · funext i
      rw [← hu, ← hv]
      simp only [piDiff, pi1, pi2]
      have h1 : sumFin m (fun j => (z₁ i j + z₂ i j) * D.ε j) =
          sumFin m (fun j => z₁ i j * D.ε j) + sumFin m (fun j => z₂ i j * D.ε j) := by
        rw [← sumFin_add]; exact sumFin_congr (fun j => rat_add_mul _ _ _)
      have h2 : sumFin m (fun j => D.ε j * (z₁ j i + z₂ j i)) =
          sumFin m (fun j => D.ε j * z₁ j i) + sumFin m (fun j => D.ε j * z₂ j i) := by
        rw [← sumFin_add]; exact sumFin_congr (fun j => Rat.mul_add _ _ _)
      rw [h1, h2, rat_sub_eq_add_neg, rat_sub_eq_add_neg, rat_sub_eq_add_neg, rat_neg_add]
      ac_rfl
  · intro c u ⟨z, hz, hu⟩
    refine ⟨fun i j => c * z i j, ?_, ?_⟩
    · intro i a j
      have hL : sumFin m (fun p => sumFin m (fun r => c * z p j * D.Δ p i r * f a r)) =
          c * sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro p
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro r; ac_rfl
      have hR : sumFin m (fun q => sumFin m (fun s => c * z i q * D.Δ q s j * f a s)) =
          c * sumFin m (fun q => sumFin m (fun s => z i q * D.Δ q s j * f a s)) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro q
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro s; ac_rfl
      rw [hL, hR, hz i a j]
    · funext i
      rw [← hu]
      simp only [piDiff, pi1, pi2]
      have h1 : sumFin m (fun j => c * z i j * D.ε j) = c * sumFin m (fun j => z i j * D.ε j) := by
        rw [← sumFin_mul_left]; exact sumFin_congr (fun j => by ac_rfl)
      have h2 : sumFin m (fun j => D.ε j * (c * z j i)) = c * sumFin m (fun j => D.ε j * z j i) := by
        rw [← sumFin_mul_left]; exact sumFin_congr (fun j => by ac_rfl)
      rw [h1, h2, rat_mul_sub]

private lemma coideal_eps {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    {w : Fin m → Rat} (hw : InCotensorDiff D f w) :
    sumFin m (fun k => D.ε k * w k) = 0 := by
  obtain ⟨z, _, rfl⟩ := hw
  simp only [piDiff, pi1, pi2]
  rw [sumFin_congr (fun k => rat_mul_sub _ _ _), sumFin_sub]
  have heq : sumFin m (fun k => D.ε k * sumFin m (fun j => z k j * D.ε j)) =
      sumFin m (fun k => D.ε k * sumFin m (fun i => D.ε i * z i k)) := by
    rw [sumFin_congr (fun k => (sumFin_mul_left _ _).symm), sumFin_swap]
    apply sumFin_congr; intro j
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro k; ac_rfl
  rw [heq, Rat.sub_self]

private lemma coideal_delta {m n q : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    (hD : IsCoalg D) (hDcc : IsCocomm D)
    (π : Fin q → Fin m → Rat) (hπ : ∀ v, InCotensorDiff D f v → applyLin π v = fun _ => 0)
    {w : Fin m → Rat} (hw : InCotensorDiff D f w) (a b : Fin q) :
    sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => w k * D.Δ k i j * π a i * π b j))) = 0 := by
  obtain ⟨z, hz, rfl⟩ := hw
  have hz1 : ∀ j0 : Fin m, InCotensor D f (fun i j => sumFin m (fun p => z p j * D.Δ p i j0)) := by
    intro j0 i a' j
    have hL :
        sumFin m (fun u => sumFin m (fun r =>
          sumFin m (fun p => z p j * D.Δ p u j0) * D.Δ u i r * f a' r)) =
        sumFin m (fun x => D.Δ x i j0 *
          sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p x r * f a' r))) := by
      have h1 : ∀ u r : Fin m,
          sumFin m (fun p => z p j * D.Δ p u j0) * D.Δ u i r * f a' r =
          sumFin m (fun p => z p j * D.Δ p u j0 * D.Δ u i r * f a' r) := by
        intro u r; rw [← sumFin_mul_right, ← sumFin_mul_right]
      rw [sumFin_congr (fun u => sumFin_congr (fun r => h1 u r))]
      rw [sumFin_congr (fun u => sumFin_swap _), sumFin_swap]
      rw [sumFin_congr (fun p => sumFin_swap _)]
      have hco : ∀ p r : Fin m,
          sumFin m (fun u => z p j * D.Δ p u j0 * D.Δ u i r * f a' r) =
          sumFin m (fun x => D.Δ x i j0 * (z p j * D.Δ p x r * f a' r)) := by
        intro p r
        have hco1 : sumFin m (fun u => D.Δ p u j0 * D.Δ u i r) =
            sumFin m (fun x => D.Δ p x r * D.Δ x i j0) := by
          rw [hD.1 p i r j0]
          rw [sumFin_congr (fun u => by rw [hDcc u r j0]), ← hD.1 p i j0 r]
        calc sumFin m (fun u => z p j * D.Δ p u j0 * D.Δ u i r * f a' r)
            = z p j * sumFin m (fun u => D.Δ p u j0 * D.Δ u i r) * f a' r := by
              rw [← sumFin_mul_left, ← sumFin_mul_right]
              apply sumFin_congr; intro u; ac_rfl
          _ = z p j * sumFin m (fun x => D.Δ p x r * D.Δ x i j0) * f a' r := by rw [hco1]
          _ = sumFin m (fun x => D.Δ x i j0 * (z p j * D.Δ p x r * f a' r)) := by
              rw [← sumFin_mul_left, ← sumFin_mul_right]
              apply sumFin_congr; intro x; ac_rfl
      rw [sumFin_congr (fun p => sumFin_congr (fun r => hco p r))]
      rw [sumFin_congr (fun p => sumFin_swap _), sumFin_swap]
      apply sumFin_congr; intro x
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro p
      rw [← sumFin_mul_left]
    have hR :
        sumFin m (fun q' => sumFin m (fun s =>
          sumFin m (fun p => z p q' * D.Δ p i j0) * D.Δ q' s j * f a' s)) =
        sumFin m (fun x => D.Δ x i j0 *
          sumFin m (fun q' => sumFin m (fun s => z x q' * D.Δ q' s j * f a' s))) := by
      have h1 : ∀ q' s : Fin m,
          sumFin m (fun p => z p q' * D.Δ p i j0) * D.Δ q' s j * f a' s =
          sumFin m (fun p => z p q' * D.Δ p i j0 * D.Δ q' s j * f a' s) := by
        intro q' s; rw [← sumFin_mul_right, ← sumFin_mul_right]
      rw [sumFin_congr (fun q' => sumFin_congr (fun s => h1 q' s))]
      rw [sumFin_congr (fun q' => sumFin_swap _), sumFin_swap]
      apply sumFin_congr; intro x
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro q'
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro s; ac_rfl
    rw [hL, hR]
    exact sumFin_congr (fun x => congrArg (D.Δ x i j0 * ·) (hz x a' j))
  have hz2 : ∀ i0 : Fin m, InCotensor D f (fun i j => sumFin m (fun q' => z i q' * D.Δ q' i0 j)) := by
    intro i0 i a' j
    have hL :
        sumFin m (fun p => sumFin m (fun r =>
          sumFin m (fun q' => z p q' * D.Δ q' i0 j) * D.Δ p i r * f a' r)) =
        sumFin m (fun x => D.Δ x i0 j *
          sumFin m (fun p => sumFin m (fun r => z p x * D.Δ p i r * f a' r))) := by
      have h1 : ∀ p r : Fin m,
          sumFin m (fun q' => z p q' * D.Δ q' i0 j) * D.Δ p i r * f a' r =
          sumFin m (fun q' => z p q' * D.Δ q' i0 j * D.Δ p i r * f a' r) := by
        intro p r; rw [← sumFin_mul_right, ← sumFin_mul_right]
      rw [sumFin_congr (fun p => sumFin_congr (fun r => h1 p r))]
      rw [sumFin_congr (fun p => sumFin_swap _), sumFin_swap]
      apply sumFin_congr; intro x
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro p
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro r; ac_rfl
    have hR :
        sumFin m (fun u => sumFin m (fun s =>
          sumFin m (fun q' => z i q' * D.Δ q' i0 u) * D.Δ u s j * f a' s)) =
        sumFin m (fun x => D.Δ x i0 j *
          sumFin m (fun q' => sumFin m (fun s => z i q' * D.Δ q' s x * f a' s))) := by
      have h1 : ∀ u s : Fin m,
          sumFin m (fun q' => z i q' * D.Δ q' i0 u) * D.Δ u s j * f a' s =
          sumFin m (fun q' => z i q' * D.Δ q' i0 u * D.Δ u s j * f a' s) := by
        intro u s; rw [← sumFin_mul_right, ← sumFin_mul_right]
      rw [sumFin_congr (fun u => sumFin_congr (fun s => h1 u s))]
      rw [sumFin_congr (fun u => sumFin_swap _), sumFin_swap]
      rw [sumFin_congr (fun q' => sumFin_swap _)]
      have hco : ∀ q' s : Fin m,
          sumFin m (fun u => z i q' * D.Δ q' i0 u * D.Δ u s j * f a' s) =
          sumFin m (fun x => D.Δ x i0 j * (z i q' * D.Δ q' s x * f a' s)) := by
        intro q' s
        have hco1 : sumFin m (fun u => D.Δ q' i0 u * D.Δ u s j) =
            sumFin m (fun x => D.Δ q' s x * D.Δ x i0 j) := by
          rw [← hD.1 q' i0 s j, sumFin_congr (fun u => by rw [hDcc u i0 s]), hD.1 q' s i0 j]
        calc sumFin m (fun u => z i q' * D.Δ q' i0 u * D.Δ u s j * f a' s)
            = z i q' * sumFin m (fun u => D.Δ q' i0 u * D.Δ u s j) * f a' s := by
              rw [← sumFin_mul_left, ← sumFin_mul_right]
              apply sumFin_congr; intro u; ac_rfl
          _ = z i q' * sumFin m (fun x => D.Δ q' s x * D.Δ x i0 j) * f a' s := by rw [hco1]
          _ = sumFin m (fun x => D.Δ x i0 j * (z i q' * D.Δ q' s x * f a' s)) := by
              rw [← sumFin_mul_left, ← sumFin_mul_right]
              apply sumFin_congr; intro x; ac_rfl
      rw [sumFin_congr (fun q' => sumFin_congr (fun s => hco q' s))]
      rw [sumFin_congr (fun q' => sumFin_swap _), sumFin_swap]
      apply sumFin_congr; intro x
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro q'
      rw [← sumFin_mul_left]
    rw [hL, hR]
    exact sumFin_congr (fun x => congrArg (D.Δ x i0 j * ·) (hz i a' x))
  have hbridge1 : ∀ j0 : Fin m,
      sumFin m (fun i => sumFin m (fun k => pi1 D z k * D.Δ k i j0) * π a i) =
      sumFin m (fun i => z j0 i * π a i) := by
    intro j0
    have h0 := congrFun (hπ _ ⟨_, hz1 j0, rfl⟩) a
    simp only [applyLin, piDiff, pi1, pi2] at h0
    rw [sumFin_congr (fun i => rat_mul_sub _ _ _), sumFin_sub, rat_sub_eq_zero_iff] at h0
    have hL : sumFin m (fun i => π a i * sumFin m (fun j => sumFin m (fun p => z p j * D.Δ p i j0) * D.ε j)) =
        sumFin m (fun i => sumFin m (fun k => pi1 D z k * D.Δ k i j0) * π a i) := by
      apply sumFin_congr; intro i
      rw [Rat.mul_comm]
      congr 1
      rw [sumFin_congr (fun j => (sumFin_mul_right _ _).symm), sumFin_swap]
      apply sumFin_congr; intro k
      simp only [pi1]
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro j; ac_rfl
    have hR : sumFin m (fun i => π a i * sumFin m (fun r => D.ε r * sumFin m (fun p => z p i * D.Δ p r j0))) =
        sumFin m (fun i => z j0 i * π a i) := by
      apply sumFin_congr; intro i
      rw [Rat.mul_comm]
      congr 1
      rw [sumFin_congr (fun r => (sumFin_mul_left _ _).symm), sumFin_swap]
      have hp : ∀ p : Fin m, sumFin m (fun r => D.ε r * (z p i * D.Δ p r j0)) =
          z p i * (if p = j0 then 1 else 0) := by
        intro p
        rw [← hD.2.1 p j0, ← sumFin_mul_left]
        apply sumFin_congr; intro r; ac_rfl
      rw [sumFin_congr hp]
      exact sumFin_ite_mul_right' j0 (fun p => z p i)
    rw [← hL, ← hR]; exact h0
  have hbridge2 : ∀ i0 : Fin m,
      sumFin m (fun j => z j i0 * π b j) =
      sumFin m (fun j => sumFin m (fun k => pi2 D z k * D.Δ k i0 j) * π b j) := by
    intro i0
    have h0 := congrFun (hπ _ ⟨_, hz2 i0, rfl⟩) b
    simp only [applyLin, piDiff, pi1, pi2] at h0
    rw [sumFin_congr (fun j => rat_mul_sub _ _ _), sumFin_sub, rat_sub_eq_zero_iff] at h0
    have hL : sumFin m (fun j => π b j * sumFin m (fun r => sumFin m (fun q' => z j q' * D.Δ q' i0 r) * D.ε r)) =
        sumFin m (fun j => z j i0 * π b j) := by
      apply sumFin_congr; intro j
      rw [Rat.mul_comm]
      congr 1
      rw [sumFin_congr (fun r => (sumFin_mul_right _ _).symm), sumFin_swap]
      have hq : ∀ q' : Fin m, sumFin m (fun r => z j q' * D.Δ q' i0 r * D.ε r) =
          z j q' * (if q' = i0 then 1 else 0) := by
        intro q'
        rw [← hD.2.2 q' i0, ← sumFin_mul_left]
        apply sumFin_congr; intro r; ac_rfl
      rw [sumFin_congr hq]
      exact sumFin_ite_mul_right' i0 (fun q' => z j q')
    have hR : sumFin m (fun j => π b j * sumFin m (fun i => D.ε i * sumFin m (fun q' => z i q' * D.Δ q' i0 j))) =
        sumFin m (fun j => sumFin m (fun k => pi2 D z k * D.Δ k i0 j) * π b j) := by
      apply sumFin_congr; intro j
      rw [Rat.mul_comm]
      congr 1
      rw [sumFin_congr (fun i => (sumFin_mul_left _ _).symm), sumFin_swap]
      apply sumFin_congr; intro k
      simp only [pi2]
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro i; ac_rfl
    rw [← hL, ← hR]; exact h0
  rw [sumFin_congr (fun k => sumFin_congr (fun i => sumFin_congr (fun j => by
    simp only [piDiff]
    rw [rat_sub_mul, rat_sub_mul, rat_sub_mul])))]
  rw [sumFin_congr (fun k => sumFin_congr (fun i => sumFin_sub _ _)),
      sumFin_congr (fun k => sumFin_sub _ _), sumFin_sub, rat_sub_eq_zero_iff]
  have hT1 :
      sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => pi1 D z k * D.Δ k i j * π a i * π b j))) =
      sumFin m (fun j => sumFin m (fun i => z j i * π a i) * π b j) := by
    rw [sumFin_swap]
    rw [sumFin_congr (fun i => sumFin_swap _), sumFin_swap]
    apply sumFin_congr; intro j
    rw [← hbridge1 j, ← sumFin_mul_right]
    apply sumFin_congr; intro i
    rw [← sumFin_mul_right, ← sumFin_mul_right]
  have hT2 :
      sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => pi2 D z k * D.Δ k i j * π a i * π b j))) =
      sumFin m (fun i => sumFin m (fun j => z j i * π b j) * π a i) := by
    rw [sumFin_swap]
    apply sumFin_congr; intro i
    rw [hbridge2 i, ← sumFin_mul_right]
    rw [sumFin_swap]
    apply sumFin_congr; intro j
    rw [← sumFin_mul_right, ← sumFin_mul_right]
    apply sumFin_congr; intro k; ac_rfl
  rw [hT1, hT2]
  rw [sumFin_congr (fun j => (sumFin_mul_right _ _).symm), sumFin_swap]
  apply sumFin_congr; intro i
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro j; ac_rfl

private lemma quotient_coalg_exists {m n : Nat} (D : FinCoalgData m) (f : Fin n → Fin m → Rat)
    (hD : IsCoalg D) (hDcc : IsCocomm D) :
    ∃ (q : Nat) (Q : FinCoalgData q) (π : Fin q → Fin m → Rat) (σ : Fin m → Fin q → Rat),
      IsCoalg Q ∧ IsCocomm Q ∧ IsCoalgHom D Q π ∧
      compMat π σ = idMat q ∧
      (∀ v : Fin m → Rat, applyLin π v = (fun _ => 0) ↔ InCotensorDiff D f v) := by
  obtain ⟨q, π, σ, hsec, hker⟩ := exists_quotient_proj m (InCotensorDiff D f) (isSubspace_inCotensorDiff D f)
  let Q : FinCoalgData q := {
    Δ := fun c a b =>
      sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => σ k c * D.Δ k i j * π a i * π b j)))
    ε := fun c => sumFin m (fun k => D.ε k * σ k c)
  }
  have hpi_vanish : ∀ v, InCotensorDiff D f v → applyLin π v = fun _ => 0 :=
    fun v hv => (hker v).mpr hv
  have hdiff_in : ∀ k : Fin m,
      InCotensorDiff D f (fun r => (if r = k then (1 : Rat) else 0) - compMat σ π r k) := by
    intro k
    rw [← hker]
    funext a
    rw [congrFun (applyLin_sub π _ _) a, congrFun (applyLin_stdBasis π k) a]
    have hcomp : applyLin π (fun r => compMat σ π r k) a = π a k := by
      have h1 : applyLin π (fun r => compMat σ π r k) a = compMat (compMat π σ) π a k := by
        simp only [applyLin, compMat]
        rw [sumFin_congr (fun r => (sumFin_mul_left _ _).symm), sumFin_swap]
        apply sumFin_congr; intro b
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro r; ac_rfl
      rw [h1, hsec, compMat_id_left]
    rw [hcomp, Rat.sub_self]
  have hhom : IsCoalgHom D Q π := by
    constructor
    · intro k a b
      have h0 := coideal_delta D f hD hDcc π hpi_vanish (hdiff_in k) a b
      rw [sumFin_congr (fun r => sumFin_congr (fun i => sumFin_congr (fun j => by
            rw [rat_sub_mul, rat_sub_mul, rat_sub_mul]))),
          sumFin_congr (fun r => sumFin_congr (fun i => sumFin_sub _ _)),
          sumFin_congr (fun r => sumFin_sub _ _), sumFin_sub, rat_sub_eq_zero_iff] at h0
      have hL :
          sumFin m (fun r => sumFin m (fun i => sumFin m (fun j =>
            (if r = k then (1 : Rat) else 0) * D.Δ r i j * π a i * π b j))) =
          sumFin m (fun i => sumFin m (fun j => D.Δ k i j * π a i * π b j)) := by
        have h1 : ∀ r : Fin m,
            sumFin m (fun i => sumFin m (fun j =>
              (if r = k then (1 : Rat) else 0) * D.Δ r i j * π a i * π b j)) =
            (if r = k then (1 : Rat) else 0) *
              sumFin m (fun i => sumFin m (fun j => D.Δ r i j * π a i * π b j)) := by
          intro r
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro i
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro j; ac_rfl
        rw [sumFin_congr h1]
        exact sumFin_ite_mul_left' k _
      have hR :
          sumFin m (fun r => sumFin m (fun i => sumFin m (fun j =>
            compMat σ π r k * D.Δ r i j * π a i * π b j))) =
          sumFin q (fun c => Q.Δ c a b * π c k) := by
        simp only [Q, compMat]
        have h1 : ∀ r i j : Fin m,
            sumFin q (fun c => σ r c * π c k) * D.Δ r i j * π a i * π b j =
            sumFin q (fun c => σ r c * π c k * D.Δ r i j * π a i * π b j) := by
          intro r i j; rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
        rw [sumFin_congr (fun r => sumFin_congr (fun i => sumFin_congr (fun j => h1 r i j)))]
        rw [sumFin_congr (fun r => sumFin_congr (fun i => sumFin_swap _))]
        rw [sumFin_congr (fun r => sumFin_swap _), sumFin_swap]
        apply sumFin_congr; intro c
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro r
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro j; ac_rfl
      rw [← hR, ← hL]; exact h0.symm
    · intro k
      have h0 := coideal_eps D f (hdiff_in k)
      rw [sumFin_congr (fun r => rat_mul_sub _ _ _), sumFin_sub, rat_sub_eq_zero_iff] at h0
      have hL : sumFin m (fun r => D.ε r * (if r = k then (1 : Rat) else 0)) = D.ε k :=
        sumFin_ite_mul_right' k D.ε
      have hR : sumFin m (fun r => D.ε r * compMat σ π r k) = sumFin q (fun c => Q.ε c * π c k) := by
        simp only [Q, compMat]
        rw [sumFin_congr (fun r => (sumFin_mul_left _ _).symm), sumFin_swap]
        apply sumFin_congr; intro c
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro r; ac_rfl
      rw [← hR, ← hL]; exact h0.symm
  have hQcc : IsCocomm Q := by
    intro c a b
    simp only [Q]
    apply sumFin_congr; intro k
    rw [sumFin_swap]
    apply sumFin_congr; intro j
    apply sumFin_congr; intro i
    rw [hDcc k j i]; ac_rfl
  have hQ_counit_left : ∀ c b : Fin q,
      sumFin q (fun a => Q.ε a * Q.Δ c a b) = if c = b then 1 else 0 := by
    intro c b
    have h1 : sumFin q (fun a => Q.ε a * Q.Δ c a b) =
        sumFin m (fun k => σ k c * sumFin m (fun i => sumFin m (fun j =>
          D.Δ k i j * sumFin q (fun a => Q.ε a * π a i) * π b j))) := by
      have ha : ∀ a : Fin q,
          Q.ε a * Q.Δ c a b =
          sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
            Q.ε a * (σ k c * D.Δ k i j * π a i * π b j)))) := by
        intro a; simp only [Q]
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro k
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_left]
      rw [sumFin_congr ha, sumFin_swap]
      apply sumFin_congr; intro k
      rw [sumFin_swap, ← sumFin_mul_left]
      apply sumFin_congr; intro i
      rw [sumFin_swap, ← sumFin_mul_left]
      apply sumFin_congr; intro j
      rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_left]
      apply sumFin_congr; intro a; ac_rfl
    rw [h1, sumFin_congr (fun k => congrArg (σ k c * ·)
      (sumFin_congr (fun i => sumFin_congr (fun j => by rw [hhom.2 i]))))]
    have h2 : sumFin m (fun k => σ k c * sumFin m (fun i => sumFin m (fun j =>
          D.Δ k i j * D.ε i * π b j))) = compMat π σ b c := by
      have h3 : ∀ k : Fin m,
          sumFin m (fun i => sumFin m (fun j => D.Δ k i j * D.ε i * π b j)) = π b k := by
        intro k
        rw [sumFin_swap]
        have hj : ∀ j : Fin m, sumFin m (fun i => D.Δ k i j * D.ε i * π b j) =
            (if k = j then (1 : Rat) else 0) * π b j := by
          intro j
          rw [← hD.2.1 k j, ← sumFin_mul_right]
          apply sumFin_congr; intro i; ac_rfl
        rw [sumFin_congr hj]
        exact sumFin_ite_mul_left k (fun j => π b j)
      rw [sumFin_congr (fun k => congrArg (σ k c * ·) (h3 k))]
      simp only [compMat]
      exact sumFin_congr (fun k => Rat.mul_comm _ _)
    rw [h2, hsec]; simp only [idMat]
    by_cases hcb : c = b
    · rw [if_pos hcb, if_pos hcb.symm]
    · have hbc : b ≠ c := fun h => hcb h.symm
      rw [if_neg hbc, if_neg hcb]
  have hQ : IsCoalg Q := by
    refine ⟨?_, hQ_counit_left, ?_⟩
    · intro c a b d
      have hL : sumFin q (fun p => Q.Δ c p d * Q.Δ p a b) =
          sumFin m (fun k => σ k c * sumFin m (fun i => sumFin m (fun j => sumFin m (fun l =>
            sumFin m (fun r => D.Δ k r l * D.Δ r i j) * π a i * π b j * π d l)))) := by
        have hstep : sumFin q (fun p => Q.Δ c p d * Q.Δ p a b) =
            sumFin m (fun k => σ k c * sumFin m (fun r => sumFin m (fun l =>
              D.Δ k r l * sumFin q (fun p => Q.Δ p a b * π p r) * π d l))) := by
          have hp : ∀ p : Fin q,
              Q.Δ c p d * Q.Δ p a b =
              sumFin m (fun k => sumFin m (fun r => sumFin m (fun l =>
                σ k c * D.Δ k r l * π p r * π d l * Q.Δ p a b))) := by
            intro p; simp only [Q]
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro k
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro r
            rw [← sumFin_mul_right]
          rw [sumFin_congr hp, sumFin_swap]
          apply sumFin_congr; intro k
          rw [sumFin_swap, ← sumFin_mul_left]
          apply sumFin_congr; intro r
          rw [sumFin_swap, ← sumFin_mul_left]
          apply sumFin_congr; intro l
          rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_left]
          apply sumFin_congr; intro p; ac_rfl
        rw [hstep]
        apply sumFin_congr; intro k
        congr 1
        rw [sumFin_congr (fun r => sumFin_congr (fun l => by rw [hhom.1 r a b]))]
        have hrl : ∀ r l : Fin m,
            D.Δ k r l * sumFin m (fun i => sumFin m (fun j => D.Δ r i j * π a i * π b j)) * π d l =
            sumFin m (fun i => sumFin m (fun j => D.Δ k r l * (D.Δ r i j * π a i * π b j) * π d l)) := by
          intro r l
          rw [← sumFin_mul_left, ← sumFin_mul_right]
          apply sumFin_congr; intro i
          rw [← sumFin_mul_left, ← sumFin_mul_right]
        rw [sumFin_congr (fun r => sumFin_congr (fun l => hrl r l))]
        rw [sumFin_congr (fun r => sumFin_swap _), sumFin_swap]
        apply sumFin_congr; intro i
        rw [sumFin_congr (fun r => sumFin_swap _), sumFin_swap]
        apply sumFin_congr; intro j
        rw [sumFin_swap]
        apply sumFin_congr; intro l
        rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro r; ac_rfl
      have hR : sumFin q (fun p => Q.Δ c a p * Q.Δ p b d) =
          sumFin m (fun k => σ k c * sumFin m (fun i => sumFin m (fun j => sumFin m (fun l =>
            sumFin m (fun r => D.Δ k i r * D.Δ r j l) * π a i * π b j * π d l)))) := by
        have hstep : sumFin q (fun p => Q.Δ c a p * Q.Δ p b d) =
            sumFin m (fun k => σ k c * sumFin m (fun i => sumFin m (fun r =>
              D.Δ k i r * π a i * sumFin q (fun p => Q.Δ p b d * π p r)))) := by
          have hp : ∀ p : Fin q,
              Q.Δ c a p * Q.Δ p b d =
              sumFin m (fun k => sumFin m (fun i => sumFin m (fun r =>
                σ k c * D.Δ k i r * π a i * π p r * Q.Δ p b d))) := by
            intro p; simp only [Q]
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro k
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro i
            rw [← sumFin_mul_right]
          rw [sumFin_congr hp, sumFin_swap]
          apply sumFin_congr; intro k
          rw [sumFin_swap, ← sumFin_mul_left]
          apply sumFin_congr; intro i
          rw [sumFin_swap, ← sumFin_mul_left]
          apply sumFin_congr; intro r
          rw [← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro p; ac_rfl
        rw [hstep]
        apply sumFin_congr; intro k
        congr 1
        apply sumFin_congr; intro i
        rw [sumFin_congr (fun r => by rw [hhom.1 r b d])]
        have hr : ∀ r : Fin m,
            D.Δ k i r * π a i * sumFin m (fun j => sumFin m (fun l => D.Δ r j l * π b j * π d l)) =
            sumFin m (fun j => sumFin m (fun l => D.Δ k i r * π a i * (D.Δ r j l * π b j * π d l))) := by
          intro r
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro j
          rw [← sumFin_mul_left]
        rw [sumFin_congr hr, sumFin_swap]
        apply sumFin_congr; intro j
        rw [sumFin_swap]
        apply sumFin_congr; intro l
        rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro r; ac_rfl
      rw [hL, hR]
      apply sumFin_congr; intro k
      congr 1
      apply sumFin_congr; intro i
      apply sumFin_congr; intro j
      apply sumFin_congr; intro l
      rw [hD.1 k i j l]
    · intro c a
      have h1 : sumFin q (fun b => Q.Δ c a b * Q.ε b) =
          sumFin q (fun b => Q.ε b * Q.Δ c b a) := by
        apply sumFin_congr; intro b
        rw [Rat.mul_comm, hQcc c a b]
      rw [h1]
      exact hQ_counit_left c a
  exact ⟨q, Q, π, σ, hQ, hQcc, hhom, hsec, hker⟩

private lemma factor_through_surj {m n p : Nat}
    {D : FinCoalgData m} {C : FinCoalgData n} {E : FinCoalgData p}
    {f : Fin n → Fin m → Rat} {g : Fin p → Fin m → Rat} {s : Fin m → Fin n → Rat}
    (hf : IsCoalgHom D C f) (hg : IsCoalgHom D E g)
    (hsec : compMat f s = idMat n)
    (hker : ∀ v : Fin m → Rat, InKer f v → applyLin g v = fun _ => 0) :
    IsCoalgHom C E (compMat g s) ∧ compMat (compMat g s) f = g := by
  have hcomp : compMat (compMat g s) f = g := by
    apply mat_ext_applyLin
    intro v
    have hv : InKer f (fun i => v i - applyLin (compMat s f) v i) := by
      unfold InKer
      rw [applyLin_sub, ← applyLin_compMat, ← compMat_assoc, hsec, compMat_id_left]
      funext a; exact Rat.sub_self
    have h0 := hker _ hv
    rw [applyLin_sub] at h0
    funext a
    have ha := congrFun h0 a
    rw [rat_sub_eq_zero_iff] at ha
    rw [compMat_assoc, applyLin_compMat g (compMat s f) v]
    exact ha.symm
  refine ⟨?_, hcomp⟩
  constructor
  · intro c a b
    have h1 : sumFin p (fun d => E.Δ d a b * compMat g s d c) =
        sumFin m (fun k => sumFin p (fun d => E.Δ d a b * g d k) * s k c) := by
      simp only [compMat]
      rw [sumFin_congr (fun d => (sumFin_mul_left _ _).symm), sumFin_swap]
      apply sumFin_congr; intro k
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro d; ac_rfl
    rw [h1, sumFin_congr (fun k => by rw [hg.1 k a b])]
    rw [sumFin_congr (fun k => by
      have hge : ∀ i, g a i = compMat (compMat g s) f a i := fun i => congrFun (congrFun hcomp.symm a) i
      have hge' : ∀ j, g b j = compMat (compMat g s) f b j := fun j => congrFun (congrFun hcomp.symm b) j
      rw [sumFin_congr (fun i => sumFin_congr (fun j => by rw [hge i, hge' j]))])]
    have h2 :
        sumFin m (fun k =>
          sumFin m (fun i => sumFin m (fun j =>
            D.Δ k i j * compMat (compMat g s) f a i * compMat (compMat g s) f b j)) * s k c) =
        sumFin n (fun u => sumFin n (fun v =>
          sumFin m (fun k =>
            sumFin m (fun i => sumFin m (fun j => D.Δ k i j * f u i * f v j)) * s k c) *
            compMat g s a u * compMat g s b v)) := by
      have h2a : ∀ k : Fin m,
          sumFin m (fun i => sumFin m (fun j =>
            D.Δ k i j * compMat (compMat g s) f a i * compMat (compMat g s) f b j)) * s k c =
          sumFin m (fun i => sumFin m (fun j => sumFin n (fun u => sumFin n (fun v =>
            D.Δ k i j * (compMat g s a u * f u i) * (compMat g s b v * f v j) * s k c)))) := by
        intro k
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro j
        change (D.Δ k i j * sumFin n (fun u => compMat g s a u * f u i) *
          sumFin n (fun v => compMat g s b v * f v j)) * s k c = _
        rw [← sumFin_mul_left (D.Δ k i j) (fun u => compMat g s a u * f u i)]
        rw [← sumFin_mul_right _ (sumFin n (fun v => compMat g s b v * f v j))]
        rw [← sumFin_mul_right _ (s k c)]
        apply sumFin_congr; intro u
        rw [← sumFin_mul_left (D.Δ k i j * (compMat g s a u * f u i))]
        rw [← sumFin_mul_right _ (s k c)]
      rw [sumFin_congr h2a]
      rw [sumFin_congr (fun k => sumFin_congr (fun i => sumFin_swap _))]
      rw [sumFin_congr (fun k => sumFin_swap _), sumFin_swap]
      apply sumFin_congr; intro u
      rw [sumFin_congr (fun k => sumFin_congr (fun i => sumFin_swap _))]
      rw [sumFin_congr (fun k => sumFin_swap _), sumFin_swap]
      apply sumFin_congr; intro v
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr; intro k
      rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr; intro i
      rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr; intro j; ac_rfl
    have h3 : ∀ u v : Fin n,
        sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => D.Δ k i j * f u i * f v j)) * s k c) =
        C.Δ c u v := by
      intro u v
      rw [sumFin_congr (fun k => by rw [← hf.1 k u v])]
      rw [sumFin_congr (fun k => (sumFin_mul_right _ _).symm), sumFin_swap]
      have h4 : ∀ d : Fin n, sumFin m (fun k => C.Δ d u v * f d k * s k c) =
          C.Δ d u v * compMat f s d c := by
        intro d; simp only [compMat]; rw [← sumFin_mul_left]
        exact sumFin_congr (fun k => by ac_rfl)
      rw [sumFin_congr h4, hsec]; simp only [idMat]
      exact sumFin_ite_mul_right' c (fun d => C.Δ d u v)
    rw [h2]
    exact sumFin_congr (fun u => sumFin_congr (fun v => by rw [h3 u v]))
  · intro c
    simp only [compMat]
    rw [sumFin_congr (fun d => (sumFin_mul_left _ _).symm), sumFin_swap]
    have h1 : ∀ k : Fin m, sumFin p (fun d => E.ε d * (g d k * s k c)) = D.ε k * s k c := by
      intro k
      rw [← hg.2 k, ← sumFin_mul_right]
      exact sumFin_congr (fun d => by ac_rfl)
    rw [sumFin_congr h1]
    have h2 : sumFin m (fun k => D.ε k * s k c) = C.ε c := by
      rw [sumFin_congr (fun k => by rw [← hf.2 k])]
      rw [sumFin_congr (fun k => (sumFin_mul_right _ _).symm), sumFin_swap]
      have h3 : ∀ d : Fin n, sumFin m (fun k => C.ε d * f d k * s k c) = C.ε d * compMat f s d c := by
        intro d; simp only [compMat]; rw [← sumFin_mul_left]
        exact sumFin_congr (fun k => by ac_rfl)
      rw [sumFin_congr h3, hsec]; simp only [idMat]
      exact sumFin_ite_mul_right' c C.ε
    exact h2

private theorem part1b_char {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat)
    (hD : IsCoalg D) (hC : IsCoalg C) (hDcc : IsCocomm D) (hCcc : IsCocomm C)
    (hf : IsCoalgHom D C f) :
    IsRegEpi D C f ↔ IsSurj f ∧ ∀ v : Fin m → Rat, InKer f v → InCotensorDiff D f v := by
  constructor
  · intro ⟨_, huniv⟩
    obtain ⟨q, Q, π, σ, hQ, hQcc, hπhom, hsec, hker⟩ := quotient_coalg_exists D f hD hDcc
    have hπ_eq : ∀ z, InCotensor D f z → applyLin π (pi1 D z) = applyLin π (pi2 D z) := by
      intro z hz
      have h0 : applyLin π (piDiff D z) = fun _ => 0 := (hker (piDiff D z)).mpr ⟨z, hz, rfl⟩
      funext a
      have ha := congrFun h0 a
      change applyLin π (fun i => pi1 D z i - pi2 D z i) a = 0 at ha
      rw [congrFun (applyLin_sub π (pi1 D z) (pi2 D z)) a, rat_sub_eq_zero_iff] at ha
      exact ha
    obtain ⟨h, hhom, hcomp, _⟩ := huniv q Q hQ hQcc π hπhom hπ_eq
    have hf_vanish : ∀ v, InKer π v → applyLin f v = fun _ => 0 := by
      intro v hv
      have hdiff : InCotensorDiff D f v := (hker v).mp hv
      exact inCotensorDiff_inKer hD hdiff
    obtain ⟨khom, kcomp⟩ := factor_through_surj hπhom hf hsec hf_vanish
    have hkh_comp : compMat (compMat (compMat f σ) h) f = f := by
      rw [compMat_assoc, hcomp, kcomp]
    have hf_eq : ∀ z, InCotensor D f z → applyLin f (pi1 D z) = applyLin f (pi2 D z) :=
      fun z hz => inCotensor_equalizes_f hD hz
    obtain ⟨u, _, _, hu_uniq⟩ := huniv n C hC hCcc f hf hf_eq
    have hid_u : idMat n = u := hu_uniq (idMat n) (isCoalgHom_id C) (compMat_id_left f)
    have hkh_u : compMat (compMat f σ) h = u :=
      hu_uniq _ (isCoalgHom_comp khom hhom) hkh_comp
    have hkh_id : compMat (compMat f σ) h = idMat n := hkh_u.trans hid_u.symm
    constructor
    · intro w
      refine ⟨applyLin σ (applyLin h w), ?_⟩
      rw [← applyLin_compMat, ← applyLin_compMat, hkh_id, applyLin_id]
    · intro v hv
      rw [← hker, ← hcomp, applyLin_compMat, hv, applyLin_zero]
  · intro ⟨hsurj, hsub⟩
    refine ⟨fun z hz => inCotensor_equalizes_f hD hz, ?_⟩
    intro p E _ _ g hg hgeq
    obtain ⟨s, hs⟩ := exists_right_inv f hsurj
    have hker_g : ∀ v : Fin m → Rat, InKer f v → applyLin g v = fun _ => 0 := by
      intro v hv
      obtain ⟨z, hz, rfl⟩ := hsub v hv
      funext a
      change applyLin g (fun i => pi1 D z i - pi2 D z i) a = 0
      rw [congrFun (applyLin_sub g (pi1 D z) (pi2 D z)) a, hgeq z hz, Rat.sub_self]
    obtain ⟨hhom, hcomp⟩ := factor_through_surj hf hg hs hker_g
    refine ⟨compMat g s, hhom, hcomp, ?_⟩
    intro h' _ h'comp
    calc h' = compMat h' (idMat n) := (compMat_id_right h').symm
      _ = compMat h' (compMat f s) := by rw [hs]
      _ = compMat (compMat h' f) s := (compMat_assoc h' f s).symm
      _ = compMat g s := by rw [h'comp]

/-! ## Section 4: Part 2 (Left C-Comodule Section Criterion) -/

private theorem part2_comodule_section {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) (s : Fin m → Fin n → Rat)
    (hD : IsCoalg D) (hC : IsCoalg C) (hDcc : IsCocomm D) (hCcc : IsCocomm C)
    (hf : IsCoalgHom D C f) (hsec : IsComoduleSection D C f s) :
    IsRegEpi D C f := by
  rw [part1b_char D C f hD hC hDcc hCcc hf]
  obtain ⟨hfs, heps, hcom⟩ := hsec
  constructor
  · intro w
    refine ⟨applyLin s w, ?_⟩
    rw [← applyLin_compMat, hfs]
    exact applyLin_id w
  · intro v hv
    let z : Fin m → Fin m → Rat := fun i j =>
      sumFin m (fun k => sumFin m (fun r => v k * D.Δ k i r * sumFin n (fun a => s j a * f a r)))
    refine ⟨z, ?_, ?_⟩
    · intro i a j
      have hL :
          sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)) =
          sumFin m (fun k => v k * sumFin m (fun y => sumFin m (fun t =>
            sumFin m (fun p => D.Δ k p t * D.Δ p i y) * f a y *
            sumFin n (fun c => s j c * f c t)))) := by
        simp only [z]
        have h1 : ∀ p y : Fin m,
            sumFin m (fun k => sumFin m (fun t => v k * D.Δ k p t * sumFin n (fun c => s j c * f c t))) *
              D.Δ p i y * f a y =
            sumFin m (fun k => sumFin m (fun t =>
              v k * D.Δ k p t * sumFin n (fun c => s j c * f c t) * D.Δ p i y * f a y)) := by
          intro p y
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          apply sumFin_congr; intro k
          rw [← sumFin_mul_right, ← sumFin_mul_right]
        rw [sumFin_congr (fun p => sumFin_congr (fun y => h1 p y))]
        rw [sumFin_congr (fun p => sumFin_swap _), sumFin_swap]
        apply sumFin_congr; intro k
        rw [sumFin_swap]
        symm
        rw [← sumFin_mul_left (v k)]
        apply sumFin_congr; intro y
        rw [← sumFin_mul_left (v k)]
        symm
        rw [sumFin_swap]
        apply sumFin_congr; intro t
        symm
        rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_left (v k)]
        apply sumFin_congr; intro p; ac_rfl
      have hR :
          sumFin m (fun q => sumFin m (fun u => z i q * D.Δ q u j * f a u)) =
          sumFin m (fun k => v k * sumFin m (fun y => sumFin m (fun t =>
            sumFin m (fun p => D.Δ k i p * D.Δ p y t) * f a y *
            sumFin n (fun c => s j c * f c t)))) := by
        have hstep1 :
            sumFin m (fun q => sumFin m (fun u => z i q * D.Δ q u j * f a u)) =
            sumFin m (fun k => sumFin m (fun r => v k * D.Δ k i r *
              sumFin n (fun c => sumFin n (fun b => C.Δ c a b * s j b) * f c r))) := by
          simp only [z]
          have h1 : ∀ q u : Fin m,
              sumFin m (fun k => sumFin m (fun r => v k * D.Δ k i r * sumFin n (fun c => s q c * f c r))) *
                D.Δ q u j * f a u =
              sumFin m (fun k => sumFin m (fun r => sumFin n (fun c =>
                v k * D.Δ k i r * (s q c * f c r) * D.Δ q u j * f a u))) := by
            intro q u
            rw [← sumFin_mul_right, ← sumFin_mul_right]
            apply sumFin_congr; intro k
            rw [← sumFin_mul_right, ← sumFin_mul_right]
            apply sumFin_congr; intro r
            rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right]
          rw [sumFin_congr (fun q => sumFin_congr (fun u => h1 q u))]
          rw [sumFin_congr (fun q => sumFin_swap _), sumFin_swap]
          apply sumFin_congr; intro k
          rw [sumFin_congr (fun q => sumFin_swap _), sumFin_swap]
          apply sumFin_congr; intro r
          rw [← sumFin_mul_left]
          rw [sumFin_congr (fun q => sumFin_swap _), sumFin_swap]
          apply sumFin_congr; intro c
          rw [← hcom c a j, ← sumFin_mul_right, ← sumFin_mul_left]
          apply sumFin_congr; intro q
          rw [← sumFin_mul_right, ← sumFin_mul_left]
          apply sumFin_congr; intro u; ac_rfl
        rw [hstep1]
        apply sumFin_congr; intro k
        rw [← sumFin_mul_left]
        have hstep2 :
            sumFin m (fun r => v k * D.Δ k i r *
              sumFin n (fun c => sumFin n (fun b => C.Δ c a b * s j b) * f c r)) =
            sumFin m (fun r => v k * D.Δ k i r *
              sumFin n (fun b => sumFin n (fun c => C.Δ c a b * f c r) * s j b)) := by
          apply sumFin_congr; intro r
          congr 1
          rw [sumFin_congr (fun c => (sumFin_mul_right _ _).symm), sumFin_swap]
          apply sumFin_congr; intro b
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro c; ac_rfl
        rw [hstep2, sumFin_congr (fun r => congrArg (v k * D.Δ k i r * ·)
          (sumFin_congr (fun b => congrArg (· * s j b) (hf.1 r a b))))]
        have hstep3 : ∀ r : Fin m,
            v k * D.Δ k i r *
              sumFin n (fun b => sumFin m (fun y => sumFin m (fun t => D.Δ r y t * f a y * f b t)) * s j b) =
            sumFin m (fun y => sumFin m (fun t => sumFin n (fun b =>
              v k * D.Δ k i r * (D.Δ r y t * f a y * f b t * s j b)))) := by
          intro r
          have h3a : ∀ b : Fin n,
              sumFin m (fun y => sumFin m (fun t => D.Δ r y t * f a y * f b t)) * s j b =
              sumFin m (fun y => sumFin m (fun t => D.Δ r y t * f a y * f b t * s j b)) := by
            intro b
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro y
            rw [← sumFin_mul_right]
          rw [sumFin_congr h3a, sumFin_swap]
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro y
          rw [sumFin_swap, ← sumFin_mul_left]
          apply sumFin_congr; intro t
          rw [← sumFin_mul_left]
        rw [sumFin_congr hstep3, sumFin_swap]
        apply sumFin_congr; intro y
        rw [sumFin_swap, ← sumFin_mul_left]
        apply sumFin_congr; intro t
        rw [sumFin_swap, ← sumFin_mul_left]
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro b
        rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_left]
        apply sumFin_congr; intro r; ac_rfl
      rw [hL, hR]
      apply sumFin_congr; intro k
      congr 1
      apply sumFin_congr; intro y
      apply sumFin_congr; intro t
      rw [hD.1 k i y t]
    · funext i
      simp only [piDiff]
      have hpi1 : pi1 D z i = v i := by
        simp only [pi1, z]
        rw [sumFin_congr (fun j => (sumFin_mul_right _ _).symm), sumFin_swap]
        have hk : ∀ k : Fin m,
            sumFin m (fun j =>
              sumFin m (fun r => v k * D.Δ k i r * sumFin n (fun a => s j a * f a r)) * D.ε j) =
            v k * (if k = i then 1 else 0) := by
          intro k
          rw [sumFin_congr (fun j => (sumFin_mul_right _ _).symm), sumFin_swap]
          rw [← hD.2.2 k i, ← sumFin_mul_left]
          apply sumFin_congr; intro r
          rw [← hf.2 r, ← sumFin_mul_left, ← sumFin_mul_left]
          have hj : ∀ j : Fin m,
              (v k * D.Δ k i r * sumFin n (fun a => s j a * f a r)) * D.ε j =
              sumFin n (fun a => v k * D.Δ k i r * (s j a * f a r) * D.ε j) := by
            intro j
            rw [← sumFin_mul_left, ← sumFin_mul_right]
          rw [sumFin_congr hj, sumFin_swap]
          apply sumFin_congr; intro a
          rw [← heps a, ← sumFin_mul_right, ← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro j; ac_rfl
        rw [sumFin_congr hk]
        exact sumFin_ite_mul_right' i v
      have hpi2 : pi2 D z i = 0 := by
        simp only [pi2, z]
        rw [sumFin_congr (fun j => (sumFin_mul_left _ _).symm), sumFin_swap]
        have hk : ∀ k : Fin m,
            sumFin m (fun j => D.ε j *
              sumFin m (fun r => v k * D.Δ k j r * sumFin n (fun a => s i a * f a r))) =
            v k * sumFin n (fun a => s i a * f a k) := by
          intro k
          rw [sumFin_congr (fun j => (sumFin_mul_left _ _).symm), sumFin_swap]
          have hr : ∀ r : Fin m,
              sumFin m (fun j => D.ε j * (v k * D.Δ k j r * sumFin n (fun a => s i a * f a r))) =
              (if k = r then (1 : Rat) else 0) * (v k * sumFin n (fun a => s i a * f a r)) := by
            intro r
            rw [← hD.2.1 k r, ← sumFin_mul_right]
            apply sumFin_congr; intro j; ac_rfl
          rw [sumFin_congr hr]
          exact sumFin_ite_mul_left k _
        rw [sumFin_congr hk]
        rw [sumFin_congr (fun k => (sumFin_mul_left _ _).symm), sumFin_swap]
        have ha : ∀ a : Fin n, sumFin m (fun k => v k * (s i a * f a k)) = 0 := by
          intro a
          have h1 : sumFin m (fun k => v k * (s i a * f a k)) = s i a * applyLin f v a := by
            simp only [applyLin]; rw [← sumFin_mul_left]
            apply sumFin_congr; intro k; ac_rfl
          rw [h1, hv, rat_mul_zero]
        rw [sumFin_congr ha, sumFin_zero]
      rw [hpi1, hpi2, rat_sub_eq_add_neg]
      change v i + 0 = v i
      exact rat_add_zero (v i)

/-! ## Section 5: Part 3 (Duality Obstruction from Commutative Algebra Equalizers) -/

private theorem part3_duality {m n : Nat} (D : FinCoalgData m)
    (f : Fin n → Fin m → Rat) (b : Fin m → Rat)
    (hDcc : IsCocomm D) (hb : InDualEq D f b)
    (w : Fin m → Rat) (hw : InCotensorDiff D f w) :
    pairDot b w = 0 := by
  obtain ⟨k, a, x, y, heq⟩ := hb
  obtain ⟨z, hz, rfl⟩ := hw
  have h1 : pairDot b (piDiff D z) =
      sumFin m (fun i => sumFin m (fun j => (b i * D.ε j - D.ε i * b j) * z i j)) := by
    simp only [pairDot, piDiff, pi1, pi2]
    rw [sumFin_congr (fun i => rat_mul_sub _ _ _), sumFin_sub]
    rw [sumFin_congr (fun i => sumFin_congr (fun j => rat_sub_mul _ _ _)),
        sumFin_congr (fun i => sumFin_sub _ _), sumFin_sub]
    congr 1
    · apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j; ac_rfl
    · rw [sumFin_swap]
      apply sumFin_congr; intro j
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro i; ac_rfl
  rw [h1, sumFin_congr (fun i => sumFin_congr (fun j => by rw [heq i j]))]
  rw [sumFin_congr (fun i => sumFin_congr (fun j => (sumFin_mul_right _ _).symm))]
  rw [sumFin_congr (fun i => sumFin_swap _), sumFin_swap]
  have ht : ∀ t : Fin k,
      sumFin m (fun i => sumFin m (fun j =>
        (dualMul D (dualPull f (a t)) (x t) i * y t j -
         x t i * dualMul D (dualPull f (a t)) (y t) j) * z i j)) = 0 := by
    intro t
    rw [sumFin_congr (fun i => sumFin_congr (fun j => rat_sub_mul _ _ _)),
        sumFin_congr (fun i => sumFin_sub _ _), sumFin_sub, rat_sub_eq_zero_iff]
    have hL :
        sumFin m (fun i => sumFin m (fun j => dualMul D (dualPull f (a t)) (x t) i * y t j * z i j)) =
        sumFin m (fun u => sumFin n (fun c => sumFin m (fun j =>
          a t c * x t u * y t j *
            sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p u r * f c r))))) := by
      simp only [dualMul, dualPull]
      have h1 : ∀ p j : Fin m,
          sumFin m (fun r => sumFin m (fun u => D.Δ p r u * sumFin n (fun c => a t c * f c r) * x t u)) *
            y t j * z p j =
          sumFin m (fun u => sumFin n (fun c => sumFin m (fun r =>
            D.Δ p r u * (a t c * f c r) * x t u * y t j * z p j))) := by
        intro p j
        have h1a : ∀ r : Fin m,
            sumFin m (fun u => D.Δ p r u * sumFin n (fun c => a t c * f c r) * x t u) * y t j * z p j =
            sumFin m (fun u => sumFin n (fun c => D.Δ p r u * (a t c * f c r) * x t u * y t j * z p j)) := by
          intro r
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          apply sumFin_congr; intro u
          rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right]
        rw [← sumFin_mul_right, ← sumFin_mul_right, sumFin_congr h1a, sumFin_swap]
        apply sumFin_congr; intro u
        exact sumFin_swap _
      rw [sumFin_congr (fun p => sumFin_congr (fun j => h1 p j))]
      rw [sumFin_congr (fun p => sumFin_swap _), sumFin_swap]
      apply sumFin_congr; intro u
      rw [sumFin_congr (fun p => sumFin_swap _), sumFin_swap]
      apply sumFin_congr; intro c
      rw [sumFin_swap]
      apply sumFin_congr; intro j
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro p
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro r
      rw [hDcc p r u]; ac_rfl
    have hR :
        sumFin m (fun i => sumFin m (fun j => x t i * dualMul D (dualPull f (a t)) (y t) j * z i j)) =
        sumFin m (fun u => sumFin n (fun c => sumFin m (fun j =>
          a t c * x t u * y t j *
            sumFin m (fun q => sumFin m (fun s => z u q * D.Δ q s j * f c s))))) := by
      simp only [dualMul, dualPull]
      apply sumFin_congr; intro u
      have h1 : ∀ q : Fin m,
          x t u * sumFin m (fun s => sumFin m (fun j => D.Δ q s j * sumFin n (fun c => a t c * f c s) * y t j)) *
            z u q =
          sumFin n (fun c => sumFin m (fun j => sumFin m (fun s =>
            x t u * (D.Δ q s j * (a t c * f c s) * y t j) * z u q))) := by
        intro q
        have h1a : ∀ s : Fin m,
            x t u * sumFin m (fun j => D.Δ q s j * sumFin n (fun c => a t c * f c s) * y t j) * z u q =
            sumFin n (fun c => sumFin m (fun j => x t u * (D.Δ q s j * (a t c * f c s) * y t j) * z u q)) := by
          intro s
          rw [← sumFin_mul_left, ← sumFin_mul_right]
          have h1b : ∀ j : Fin m,
              x t u * (D.Δ q s j * sumFin n (fun c => a t c * f c s) * y t j) * z u q =
              sumFin n (fun c => x t u * (D.Δ q s j * (a t c * f c s) * y t j) * z u q) := by
            intro j
            rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_left, ← sumFin_mul_right]
          rw [sumFin_congr h1b, sumFin_swap]
        rw [← sumFin_mul_left, ← sumFin_mul_right, sumFin_congr h1a, sumFin_swap]
        apply sumFin_congr; intro c
        exact sumFin_swap _
      rw [sumFin_congr h1, sumFin_swap]
      apply sumFin_congr; intro c
      rw [sumFin_swap]
      apply sumFin_congr; intro j
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro q
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro s; ac_rfl
    rw [hL, hR]
    apply sumFin_congr; intro u
    apply sumFin_congr; intro c
    apply sumFin_congr; intro j
    rw [hz u c j]
  rw [sumFin_congr ht, sumFin_zero]

/-! ## Section 6: Part 4 (Concrete 6D -> 3D Counterexample & 4D Intermediate Coequalizer) -/

private lemma dualMonoid_isCoalg {n : Nat} (C : FinCoalgData n)
    (M : Fin n → Fin n → Option (Fin n)) (e : Fin n)
    (hΔ : ∀ k i j, C.Δ k i j = if M i j = some k then 1 else 0)
    (hε : ∀ k, C.ε k = if k = e then 1 else 0)
    (hassoc : ∀ i j l, (M i j).bind (fun p => M p l) = (M j l).bind (fun p => M i p))
    (hunitL : ∀ j, M e j = some j)
    (hunitR : ∀ i, M i e = some i) :
    IsCoalg C := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i j l
    have hL : sumFin n (fun p => C.Δ k p l * C.Δ p i j) =
        if (M i j).bind (fun p => M p l) = some k then 1 else 0 := by
      cases hM : M i j with
      | none =>
        have h0 : ∀ p, C.Δ k p l * C.Δ p i j = 0 := by
          intro p; rw [hΔ p i j, hM]; simp
        rw [sumFin_congr h0, sumFin_zero]; rfl
      | some p0 =>
        have h1 : ∀ p, C.Δ k p l * C.Δ p i j =
            if p = p0 then (if M p0 l = some k then 1 else 0) else 0 := by
          intro p
          rw [hΔ p i j, hM]
          by_cases hp : p = p0
          · subst hp; simp [hΔ k p l]
          · have hne : some p0 ≠ some p := fun h => hp (Option.some.inj h).symm
            rw [if_neg hne, rat_mul_zero, if_neg hp]
        rw [sumFin_congr h1, sumFin_single_eq]; rfl
    have hR : sumFin n (fun p => C.Δ k i p * C.Δ p j l) =
        if (M j l).bind (fun p => M i p) = some k then 1 else 0 := by
      cases hM : M j l with
      | none =>
        have h0 : ∀ p, C.Δ k i p * C.Δ p j l = 0 := by
          intro p; rw [hΔ p j l, hM]; simp
        rw [sumFin_congr h0, sumFin_zero]; rfl
      | some p0 =>
        have h1 : ∀ p, C.Δ k i p * C.Δ p j l =
            if p = p0 then (if M i p0 = some k then 1 else 0) else 0 := by
          intro p
          rw [hΔ p j l, hM]
          by_cases hp : p = p0
          · subst hp; simp [hΔ k i p]
          · have hne : some p0 ≠ some p := fun h => hp (Option.some.inj h).symm
            rw [if_neg hne, rat_mul_zero, if_neg hp]
        rw [sumFin_congr h1, sumFin_single_eq]; rfl
    rw [hL, hR, hassoc i j l]
  · intro k j
    rw [sumFin_congr (fun i => by rw [hε i])]
    rw [sumFin_ite_mul_left' e (fun i => C.Δ k i j), hΔ k e j, hunitL j]
    by_cases hkj : k = j
    · subst hkj; rw [if_pos rfl, if_pos rfl]
    · have hne : some j ≠ some k := fun h => hkj (Option.some.inj h).symm
      rw [if_neg hne, if_neg hkj]
  · intro k i
    rw [sumFin_congr (fun j => by rw [hε j])]
    rw [sumFin_ite_mul_right' e (fun j => C.Δ k i j), hΔ k i e, hunitR i]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, if_pos rfl]
    · have hne : some i ≠ some k := fun h => hki (Option.some.inj h).symm
      rw [if_neg hne, if_neg hki]

private lemma dualMonoid_isCoalgHom {m n : Nat}
    (D : FinCoalgData m) (C : FinCoalgData n)
    (MD : Fin m → Fin m → Option (Fin m)) (MC : Fin n → Fin n → Option (Fin n))
    (eD : Fin m) (eC : Fin n)
    (ι : Fin n → Fin m) (f : Fin n → Fin m → Rat)
    (hDΔ : ∀ k i j, D.Δ k i j = if MD i j = some k then 1 else 0)
    (hDε : ∀ k, D.ε k = if k = eD then 1 else 0)
    (hCΔ : ∀ k i j, C.Δ k i j = if MC i j = some k then 1 else 0)
    (hCε : ∀ k, C.ε k = if k = eC then 1 else 0)
    (hf : ∀ a k, f a k = if k = ι a then 1 else 0)
    (hmult : ∀ a b, MD (ι a) (ι b) = (MC a b).map ι)
    (hunit : ι eC = eD) :
    IsCoalgHom D C f := by
  constructor
  · intro k a b
    have hR : sumFin m (fun i => sumFin m (fun j => D.Δ k i j * f a i * f b j)) =
        D.Δ k (ι a) (ι b) := by
      rw [sumFin_congr (fun i => by
        rw [sumFin_congr (fun j => by rw [hf b j]),
            sumFin_ite_mul_right' (ι b) (fun j => D.Δ k i j * f a i), hf a i])]
      exact sumFin_ite_mul_right' (ι a) (fun i => D.Δ k i (ι b))
    rw [hR, hDΔ k (ι a) (ι b), hmult a b]
    cases hMC : MC a b with
    | none =>
      have h0 : ∀ c, C.Δ c a b * f c k = 0 := by
        intro c; rw [hCΔ c a b, hMC]; simp
      rw [sumFin_congr h0, sumFin_zero]; rfl
    | some c0 =>
      have h1 : ∀ c, C.Δ c a b * f c k = if c = c0 then (if k = ι c0 then 1 else 0) else 0 := by
        intro c
        rw [hCΔ c a b, hMC, hf c k]
        by_cases hc : c = c0
        · subst hc; simp
        · have hne : some c0 ≠ some c := fun h => hc (Option.some.inj h).symm
          rw [if_neg hne, rat_zero_mul, if_neg hc]
      rw [sumFin_congr h1, sumFin_single_eq]
      simp only [Option.map_some]
      by_cases hk : k = ι c0
      · subst hk; rw [if_pos rfl, if_pos rfl]
      · have hne : some (ι c0) ≠ some k := fun h => hk (Option.some.inj h).symm
        rw [if_neg hk, if_neg hne]
  · intro k
    rw [sumFin_congr (fun c => by rw [hCε c, hf c k])]
    rw [sumFin_ite_mul_left' eC (fun c => if k = ι c then 1 else 0), hunit, hDε k]

private def exD_M (i j : Fin 6) : Option (Fin 6) :=
  match i.val, j.val with
  | 0, _ => some j
  | _, 0 => some i
  | 1, 2 => some ⟨4, by omega⟩
  | 2, 1 => some ⟨4, by omega⟩
  | 2, 2 => some ⟨3, by omega⟩
  | 1, 3 => some ⟨5, by omega⟩
  | 3, 1 => some ⟨5, by omega⟩
  | 2, 4 => some ⟨5, by omega⟩
  | 4, 2 => some ⟨5, by omega⟩
  | _, _ => none

private def exC_M (i j : Fin 3) : Option (Fin 3) :=
  match i.val, j.val with
  | 0, _ => some j
  | _, 0 => some i
  | _, _ => none

private def exQ_M (i j : Fin 4) : Option (Fin 4) :=
  match i.val, j.val with
  | 0, _ => some j
  | _, 0 => some i
  | _, _ => none

private def exC_embed (a : Fin 3) : Fin 6 :=
  match a.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | _ => ⟨4, by omega⟩

private def exQ_embed (a : Fin 4) : Fin 6 :=
  match a.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨4, by omega⟩
  | _ => ⟨5, by omega⟩

private lemma exD_Δ_eq : ∀ k i j : Fin 6, exD.Δ k i j = if exD_M i j = some k then 1 else 0 := by
  decide

private lemma exC_Δ_eq : ∀ k i j : Fin 3, exC.Δ k i j = if exC_M i j = some k then 1 else 0 := by
  decide

private lemma exQ_Δ_eq : ∀ k i j : Fin 4, exQ.Δ k i j = if exQ_M i j = some k then 1 else 0 := by
  decide

private lemma exD_isCoalg : IsCoalg exD :=
  dualMonoid_isCoalg exD exD_M ⟨0, by omega⟩ exD_Δ_eq
    (by decide) (by decide) (by decide) (by decide)

private lemma exC_isCoalg : IsCoalg exC :=
  dualMonoid_isCoalg exC exC_M ⟨0, by omega⟩ exC_Δ_eq
    (by decide) (by decide) (by decide) (by decide)

private lemma exQ_isCoalg : IsCoalg exQ :=
  dualMonoid_isCoalg exQ exQ_M ⟨0, by omega⟩ exQ_Δ_eq
    (by decide) (by decide) (by decide) (by decide)

private lemma dualMonoid_isCocomm {m : Nat} (D : FinCoalgData m) (M : Fin m → Fin m → Option (Fin m))
    (hΔ : ∀ k i j, D.Δ k i j = if M i j = some k then 1 else 0)
    (hcomm : ∀ i j, M i j = M j i) : IsCocomm D := by
  intro k i j; rw [hΔ k i j, hΔ k j i, hcomm i j]

private lemma exD_isCocomm : IsCocomm exD := dualMonoid_isCocomm exD exD_M exD_Δ_eq (by decide)
private lemma exC_isCocomm : IsCocomm exC := dualMonoid_isCocomm exC exC_M exC_Δ_eq (by decide)
private lemma exQ_isCocomm : IsCocomm exQ := dualMonoid_isCocomm exQ exQ_M exQ_Δ_eq (by decide)

private lemma exF_eq : ∀ (a : Fin 3) (k : Fin 6), exF a k = if k = exC_embed a then 1 else 0 := by
  decide

private lemma exQMap_eq : ∀ (a : Fin 4) (k : Fin 6), exQMap a k = if k = exQ_embed a then 1 else 0 := by
  decide

private lemma exF_isCoalgHom : IsCoalgHom exD exC exF :=
  dualMonoid_isCoalgHom exD exC exD_M exC_M ⟨0, by omega⟩ ⟨0, by omega⟩ exC_embed exF
    exD_Δ_eq (by decide) exC_Δ_eq (by decide) exF_eq (by decide) rfl

private lemma exQMap_isCoalgHom : IsCoalgHom exD exQ exQMap :=
  dualMonoid_isCoalgHom exD exQ exD_M exQ_M ⟨0, by omega⟩ ⟨0, by omega⟩ exQ_embed exQMap
    exD_Δ_eq (by decide) exQ_Δ_eq (by decide) exQMap_eq (by decide) rfl

private lemma exF_isSurj : IsSurj exF := by
  intro w
  refine ⟨fun k =>
    match k.val with
    | 0 => w ⟨0, by omega⟩
    | 1 => w ⟨1, by omega⟩
    | 4 => w ⟨2, by omega⟩
    | _ => 0, ?_⟩
  funext a
  simp only [applyLin]
  rw [sumFin_congr (fun k => by rw [exF_eq a k])]
  rw [sumFin_ite_mul_left' (exC_embed a)]
  rcases a with ⟨av, hav⟩
  match av with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

private lemma exF_isEpi : IsEpi exC exF := by
  intro p E _ _ g₁ g₂ _ _ heq
  obtain ⟨s, hs⟩ := exists_right_inv exF exF_isSurj
  calc g₁ = compMat g₁ (idMat 3) := (compMat_id_right g₁).symm
    _ = compMat g₁ (compMat exF s) := by rw [hs]
    _ = compMat (compMat g₁ exF) s := (compMat_assoc g₁ exF s).symm
    _ = compMat (compMat g₂ exF) s := by rw [heq]
    _ = compMat g₂ (compMat exF s) := compMat_assoc g₂ exF s
    _ = compMat g₂ (idMat 3) := by rw [hs]
    _ = g₂ := compMat_id_right g₂

private lemma exBasis5_inKer : InKer exF exBasis5 := by
  funext a
  simp only [applyLin]
  rw [sumFin_congr (fun k => by rw [exF_eq a k]), sumFin_ite_mul_left' (exC_embed a)]
  rcases a with ⟨av, hav⟩
  match av with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

private lemma exD_cotensor_coord5 {z : Fin 6 → Fin 6 → Rat} (hz : InCotensor exD exF z) :
    piDiff exD z ⟨5, by omega⟩ = 0 := by
  have hpi1 : pi1 exD z ⟨5, by omega⟩ = z ⟨5, by omega⟩ ⟨0, by omega⟩ := by
    simp only [pi1]
    rw [sumFin_congr (fun j => by
      have h : exD.ε j = if j = ⟨0, by omega⟩ then 1 else 0 := by revert j; decide
      rw [h])]
    exact sumFin_ite_mul_right' ⟨0, by omega⟩ (fun j => z ⟨5, by omega⟩ j)
  have hpi2 : pi2 exD z ⟨5, by omega⟩ = z ⟨0, by omega⟩ ⟨5, by omega⟩ := by
    simp only [pi2]
    rw [sumFin_congr (fun i => by
      have h : exD.ε i = if i = ⟨0, by omega⟩ then 1 else 0 := by revert i; decide
      rw [h])]
    exact sumFin_ite_mul_left' ⟨0, by omega⟩ (fun i => z i ⟨5, by omega⟩)
  have hcot_simp : ∀ (i : Fin 6) (a : Fin 3) (j : Fin 6),
      sumFin 6 (fun p => z p j * exD.Δ p i (exC_embed a)) =
      sumFin 6 (fun q => z i q * exD.Δ q (exC_embed a) j) := by
    intro i a j
    have h := hz i a j
    have hL : sumFin 6 (fun p => sumFin 6 (fun r => z p j * exD.Δ p i r * exF a r)) =
        sumFin 6 (fun p => z p j * exD.Δ p i (exC_embed a)) := by
      apply sumFin_congr; intro p
      rw [sumFin_congr (fun r => by rw [exF_eq a r])]
      exact sumFin_ite_mul_right' (exC_embed a) (fun r => z p j * exD.Δ p i r)
    have hR : sumFin 6 (fun q => sumFin 6 (fun s => z i q * exD.Δ q s j * exF a s)) =
        sumFin 6 (fun q => z i q * exD.Δ q (exC_embed a) j) := by
      apply sumFin_congr; intro q
      rw [sumFin_congr (fun s => by rw [exF_eq a s])]
      exact sumFin_ite_mul_right' (exC_embed a) (fun s => z i q * exD.Δ q s j)
    rw [← hL, ← hR]; exact h
  have hrow : ∀ (i r p0 j : Fin 6), exD_M i r = some p0 →
      sumFin 6 (fun p => z p j * exD.Δ p i r) = z p0 j := by
    intro i r p0 j hM
    have h1 : ∀ p : Fin 6, z p j * exD.Δ p i r = if p = p0 then z p0 j else 0 := by
      intro p
      rw [exD_Δ_eq p i r, hM]
      by_cases hp : p = p0
      · subst hp; rw [if_pos rfl, if_pos rfl, rat_mul_one]
      · have hne : some p0 ≠ some p := fun h => hp (Option.some.inj h).symm
        rw [if_neg hne, if_neg hp, rat_mul_zero]
    rw [sumFin_congr h1, sumFin_single_eq]
  have hcol : ∀ (i s j q0 : Fin 6), exD_M s j = some q0 →
      sumFin 6 (fun q => z i q * exD.Δ q s j) = z i q0 := by
    intro i s j q0 hM
    have h1 : ∀ q : Fin 6, z i q * exD.Δ q s j = if q = q0 then z i q0 else 0 := by
      intro q
      rw [exD_Δ_eq q s j, hM]
      by_cases hq : q = q0
      · subst hq; rw [if_pos rfl, if_pos rfl, rat_mul_one]
      · have hne : some q0 ≠ some q := fun h => hq (Option.some.inj h).symm
        rw [if_neg hne, if_neg hq, rat_mul_zero]
    rw [sumFin_congr h1, sumFin_single_eq]
  have hemb1 : exC_embed ⟨1, by omega⟩ = ⟨1, by omega⟩ := rfl
  have hemb2 : exC_embed ⟨2, by omega⟩ = ⟨4, by omega⟩ := rfl
  have hstep1 : z ⟨5, by omega⟩ ⟨0, by omega⟩ = z ⟨2, by omega⟩ ⟨4, by omega⟩ := by
    have h := hcot_simp ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩
    rw [hemb2] at h
    rw [hrow ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ ⟨0, by omega⟩ rfl,
        hcol ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨4, by omega⟩ rfl] at h
    exact h
  have hstep2 : z ⟨2, by omega⟩ ⟨4, by omega⟩ = z ⟨4, by omega⟩ ⟨2, by omega⟩ := by
    have h := hcot_simp ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    rw [hemb1] at h
    rw [hrow ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ rfl,
        hcol ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ rfl] at h
    exact h.symm
  have hstep3 : z ⟨4, by omega⟩ ⟨2, by omega⟩ = z ⟨0, by omega⟩ ⟨5, by omega⟩ := by
    have h := hcot_simp ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩
    rw [hemb2] at h
    rw [hrow ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ rfl,
        hcol ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨5, by omega⟩ rfl] at h
    exact h
  simp only [piDiff]
  rw [hpi1, hpi2, hstep1, hstep2, hstep3, Rat.sub_self]

private lemma exBasis5_not_inCotensorDiff : ¬ InCotensorDiff exD exF exBasis5 := by
  intro ⟨z, hz, heq⟩
  have h0 := exD_cotensor_coord5 hz
  rw [heq] at h0
  have h1 : exBasis5 ⟨5, by omega⟩ = 1 := rfl
  rw [h1] at h0
  exact absurd h0 (by decide)

private lemma exF_not_isRegEpi : ¬ IsRegEpi exD exC exF := by
  intro hreg
  have hsub := ((part1b_char exD exC exF exD_isCoalg exC_isCoalg exD_isCocomm exC_isCocomm
    exF_isCoalgHom).mp hreg).2
  exact exBasis5_not_inCotensorDiff (hsub exBasis5 exBasis5_inKer)

private lemma exQMap_equalizes :
    ∀ z : Fin 6 → Fin 6 → Rat, InCotensor exD exF z →
      applyLin exQMap (pi1 exD z) = applyLin exQMap (pi2 exD z) := by
  intro z hz
  have hf_eq := inCotensor_equalizes_f exD_isCoalg hz
  have h5 := exD_cotensor_coord5 hz
  funext ⟨av, hav⟩
  have hq_eval : ∀ v : Fin 6 → Rat, applyLin exQMap v ⟨av, hav⟩ = v (exQ_embed ⟨av, hav⟩) := by
    intro v; simp only [applyLin]
    rw [sumFin_congr (fun k => by rw [exQMap_eq ⟨av, hav⟩ k])]
    exact sumFin_ite_mul_left' (exQ_embed ⟨av, hav⟩) v
  have hf_eval : ∀ (a : Fin 3) (v : Fin 6 → Rat), applyLin exF v a = v (exC_embed a) := by
    intro a v; simp only [applyLin]
    rw [sumFin_congr (fun k => by rw [exF_eq a k])]
    exact sumFin_ite_mul_left' (exC_embed a) v
  rw [hq_eval, hq_eval]
  match av with
  | 0 =>
    have h := congrFun hf_eq ⟨0, by omega⟩
    rw [hf_eval, hf_eval] at h; exact h
  | 1 =>
    have h := congrFun hf_eq ⟨1, by omega⟩
    rw [hf_eval, hf_eval] at h; exact h
  | 2 =>
    have h := congrFun hf_eq ⟨2, by omega⟩
    rw [hf_eval, hf_eval] at h; exact h
  | 3 =>
    simp only [piDiff, rat_sub_eq_zero_iff] at h5
    exact h5

private lemma exQMap_not_factors :
    ¬ ∃ h : Fin 4 → Fin 3 → Rat, IsCoalgHom exC exQ h ∧ compMat h exF = exQMap := by
  intro ⟨h, _, heq⟩
  have h1 := congrFun (congrArg (fun M => applyLin M exBasis5) heq) ⟨3, by omega⟩
  rw [applyLin_compMat, exBasis5_inKer, applyLin_zero] at h1
  have h2 : applyLin exQMap exBasis5 ⟨3, by omega⟩ = 1 := by
    simp only [applyLin]
    rw [sumFin_congr (fun k => by rw [exQMap_eq ⟨3, by omega⟩ k]),
        sumFin_ite_mul_left' (exQ_embed ⟨3, by omega⟩)]
    rfl
  rw [h2] at h1
  exact absurd h1 (by decide)

/-! ## Final Assembly: OMA.solution -/

theorem main_proof : type_of% @OMA.S_mo_265462.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n D C f hD _ _ _ _
    refine ⟨?_, ?_⟩
    · intro l T g h hT hg hh heq t
      exact ⟨pairMap_inCotensor hT hg hh heq t, pi1_pairMap hT hh t, pi2_pairMap hT hg t⟩
    · intro v hv
      exact inCotensorDiff_inKer hD hv
  · intro m n D C f hD hC hDcc hCcc hf
    exact part1b_char D C f hD hC hDcc hCcc hf
  · intro m n D C f s hD hC hDcc hCcc hf hsec
    exact part2_comodule_section D C f s hD hC hDcc hCcc hf hsec
  · intro m n D C f b _ _ hDcc _ _ hb w hw
    exact part3_duality D f b hDcc hb w hw
  · exact ⟨exD_isCoalg, exC_isCoalg, exQ_isCoalg,
      exD_isCocomm, exC_isCocomm, exQ_isCocomm,
      exF_isCoalgHom, exQMap_isCoalgHom,
      exF_isSurj, exF_isEpi,
      exBasis5_inKer, exBasis5_not_inCotensorDiff,
      exF_not_isRegEpi, exQMap_equalizes, exQMap_not_factors⟩

end OMA.P_mo_265462

theorem OMA.solution : type_of% @OMA.S_mo_265462.main :=
  OMA.P_mo_265462.main_proof
