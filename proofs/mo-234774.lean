import OMAStatements.S_mo_234774
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Abel

namespace Cylinder
open OMA.S_mo_234774 Matrix Relation.EqvGen

variable {R : Type*} [Ring R] {a b c d e g : ℕ}

abbrev M (R : Type*) (a b : ℕ) := Matrix (Fin a) (Fin b) R
abbrev D (R : Type*) (r : ℕ → ℕ) := ∀ n, M R (r n) (r (n+1))
abbrev C (R : Type*) := Σ r, D R r

def bl (A : M R a c) (B : M R a d) (X : M R b c) (Y : M R b d) :
    M R (a+b) (c+d) :=
  (fromBlocks A B X Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma bm (A : M R a c) (B : M R a d) (X : M R b c) (Y : M R b d)
    (E : M R c e) (F : M R c g) (G : M R d e) (H : M R d g) :
    bl A B X Y * bl E F G H =
    bl (A*E+B*G) (A*F+B*H) (X*E+Y*G) (X*F+Y*H) := by
  unfold bl
  rw [submatrix_mul_equiv, fromBlocks_multiply]

lemma bo : bl (1 : M R a a) 0 0 (1 : M R b b) = 1 := by
  rw [bl, fromBlocks_one, submatrix_one_equiv]

omit [Ring R] in
lemma bv (A : M R a c) (B : M R a d) (X : M R b c) (Y : M R b d)
    (i : Fin (a+b)) (j : Fin (c+d)) :
    bl A B X Y i j =
      if hi : i.val < a then
        if hj : j.val < c then A ⟨_,hi⟩ ⟨_,hj⟩ else B ⟨_,hi⟩ ⟨j.val-c,by omega⟩
      else if hj : j.val < c then X ⟨i.val-a,by omega⟩ ⟨_,hj⟩
      else Y ⟨i.val-a,by omega⟩ ⟨j.val-c,by omega⟩ := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [bl, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right] <;> simp

lemma upper (B : M R a b) :
    bl 1 B 0 1 ∈ simpleMatrices (a+b) R := by
  induction B using Matrix.induction_on' with
  | h_zero => rw [bo]; exact Submonoid.one_mem _
  | h_add X Y h k =>
    simpa [bm] using (simpleMatrices (a+b) R).mul_mem k h
  | h_std_basis i j x =>
    apply Submonoid.subset_closure
    refine Or.inl (Or.inl ⟨Fin.castAdd b i, Fin.natAdd a j, by simp [Ne, Fin.ext_iff]; omega, x, ?_⟩)
    ext u v
    rw [bv]
    simp [Matrix.single, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp

lemma lower (B : M R b a) :
    bl 1 0 B 1 ∈ simpleMatrices (a+b) R := by
  induction B using Matrix.induction_on' with
  | h_zero => rw [bo]; exact Submonoid.one_mem _
  | h_add X Y h k =>
    simpa [bm] using (simpleMatrices (a+b) R).mul_mem h k
  | h_std_basis i j x =>
    apply Submonoid.subset_closure
    refine Or.inl (Or.inl ⟨Fin.natAdd a i, Fin.castAdd b j, by simp [Ne, Fin.ext_iff]; omega, x, ?_⟩)
    ext u v
    rw [bv]
    simp [Matrix.single, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp

def pm (σ : Fin a ≃ Fin b) : M R b a :=
  Matrix.of fun i j => if σ j = i then 1 else 0

lemma pmL (σ : Fin a ≃ Fin b) (A : M R a c) (i : Fin b) (j : Fin c) :
    (pm (R:=R) σ * A) i j = A (σ.symm i) j := by
  simp [mul_apply, pm, ← Equiv.eq_symm_apply]

lemma pmR (σ : Fin a ≃ Fin b) (A : M R c b) (i : Fin c) (j : Fin a) :
    (A * pm (R:=R) σ) i j = A i (σ j) := by
  simp [mul_apply, pm]

lemma liftSimple (a : ℕ) {U : M R b b} (h : U ∈ simpleMatrices b R) :
    bl (1 : M R a a) 0 0 U ∈ simpleMatrices (a+b) R := by
  induction h using Submonoid.closure_induction with
  | one => rw [bo]; exact Submonoid.one_mem _
  | mul U V _ _ h k => simpa [bm] using (simpleMatrices (a+b) R).mul_mem h k
  | mem U h =>
    apply Submonoid.subset_closure
    rcases h with ((⟨i,j,h,x,rfl⟩ | ⟨i,rfl⟩) | ⟨σ,rfl⟩)
    · refine Or.inl (Or.inl ⟨Fin.natAdd a i, Fin.natAdd a j, by simpa, x, ?_⟩)
      ext u v
      rw [bv]
      simp [Matrix.single, Matrix.one_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    · refine Or.inl (Or.inr ⟨Fin.natAdd a i, ?_⟩)
      ext u v
      rw [bv]
      simp [Matrix.diagonal_apply, Matrix.one_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    · let τ := finSumFinEquiv.symm.trans
        ((Equiv.sumCongr (Equiv.refl (Fin a)) σ).trans finSumFinEquiv)
      refine Or.inr ⟨τ, ?_⟩
      ext u v
      obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective v
      cases u <;> cases v <;> simp [bl, τ, Matrix.one_apply, eq_comm,
        -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

lemma unitSimple {U : M R a a} (h : U ∈ simpleMatrices a R) : IsUnit U := by
  induction h using Submonoid.closure_induction with
  | one => exact isUnit_one
  | mul _ _ _ _ h k => exact h.mul k
  | mem U h =>
    rcases h with ((⟨i,j,h,x,rfl⟩ | ⟨i,rfl⟩) | ⟨σ,rfl⟩)
    · have z : single i j x * single i j x = 0 := by
        ext u v
        rw [mul_apply]
        apply Finset.sum_eq_zero
        intro w _
        simp [Matrix.single]
        intro p _ _ q
        exact (h (p.trans q.symm)).elim
      refine ⟨⟨_, 1 - single i j x, ?_, ?_⟩, rfl⟩ <;>
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, z]
    · let S := diagonal (fun k : Fin a => if k = i then (-1 : R) else 1)
      have t : S * S = 1 := by
        ext u v
        simp [S, Matrix.diagonal_apply, one_apply]
        split_ifs <;> simp_all
      exact ⟨⟨S, S,t,t⟩,rfl⟩
    · refine ⟨⟨pm σ, pm σ.symm, ?_, ?_⟩,rfl⟩ <;> ext u v <;>
        rw [pmR] <;> simp [pm, one_apply, eq_comm]

variable {r s : ℕ → ℕ}

abbrev joinC (x y : C R) : C R :=
  ⟨fun n => x.1 n + y.1 n, fun n => bl (x.2 n) 0 0 (y.2 n)⟩

omit [Ring R] in
lemma ceq (x y : C R) (h : ∀ n, x.1 n = y.1 n)
    (w : ∀ n (i : Fin (x.1 n)) (j : Fin (x.1 (n+1))),
      x.2 n i j = y.2 n ⟨i.val, by rw [← h]; exact i.isLt⟩
        ⟨j.val, by rw [← h]; exact j.isLt⟩) : x = y := by
  rcases x with ⟨r,d⟩
  rcases y with ⟨s,e⟩
  have t : r = s := funext h
  subst s
  exact congrArg (Sigma.mk r) (funext fun n => Matrix.ext (w n))

abbrev extra (k n : ℕ) := if n = k ∨ n = k+1 then 1 else 0
abbrev disk (R : Type*) [Ring R] (k : ℕ) : C R :=
  ⟨extra k, fun n => Matrix.of fun _ _ => if n = k then 1 else 0⟩

lemma expand_eq (d : D R r) (k : ℕ) :
    (⟨expandRank r k, expandDiff d k⟩ : C R) = joinC ⟨r,d⟩ (disk R k) := by
  apply ceq _ _ (by intro n; simp [extra, expandRank]; split <;> simp)
  intro n i j
  dsimp [joinC, disk, expandDiff]
  simp only [bv]
  have hj := j.isLt
  change j.val < expandRank r k (n+1) at hj
  unfold expandRank at hj
  simp only [of_apply, zero_apply]
  split_ifs <;> first | rfl | (split_ifs at hj <;> omega)

abbrev ctr (x : C R) : Prop :=
  ∃ h : ∀ n, M R (x.1 (n+1)) (x.1 n),
    x.2 0 * h 0 = 1 ∧ ∀ n, x.2 (n+1) * h (n+1) + h n * x.2 n = 1

lemma disk_ctr (k : ℕ) : ctr (disk R k) := by
  refine ⟨fun n => Matrix.of fun _ _ => if n = k then 1 else 0, ?_, ?_⟩
  · ext i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [disk, extra] at hi hj
    have h : k = 0 := by by_contra hn; simp [Ne.symm hn] at hi
    have t : i = j := Fin.ext (by simp [h] at hi hj; omega)
    subst k
    simp only [disk, Matrix.mul_apply, of_apply, one_apply, t]
    simp [extra]
  · intro n
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [disk, extra] at hi hj
    have t : i = j := Fin.ext (by split_ifs at hi hj <;> omega)
    have u : n+1 = k ∨ n = k := by split_ifs at hi <;> omega
    rcases u with h | h <;> subst k <;>
      simp only [disk, Matrix.add_apply, Matrix.mul_apply, of_apply, one_apply, t] <;> simp [extra]

abbrev tl (X : M R (a+b) (c+d)) : M R a c :=
  X.submatrix (Fin.castAdd b) (Fin.castAdd d)

lemma tlL (A : M R a c) (B : M R b d) (X : M R (c+d) (e+g)) :
    tl (bl A 0 0 B * X) = A * (tl X : M R c e) := by
  ext i j
  simp only [tl, submatrix_apply, mul_apply, ← Equiv.sum_comp finSumFinEquiv,
    Fintype.sum_sum_type]
  simp [bl, ← finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

lemma tlR (X : M R (a+b) (c+d)) (A : M R c e) (B : M R d g) :
    tl (X * bl A 0 0 B) = (tl X : M R a c) * A := by
  ext i j
  simp only [tl, submatrix_apply, mul_apply, ← Equiv.sum_comp finSumFinEquiv,
    Fintype.sum_sum_type]
  simp [bl, ← finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

lemma ctr_join (x y : C R) (hy : ctr y) :
    ctr x ↔ ctr (joinC x y) := by
  constructor
  · rintro ⟨h,h0,hs⟩
    obtain ⟨k,k0,ks⟩ := hy
    refine ⟨fun n => bl (h n) 0 0 (k n), ?_, ?_⟩
    · simp [joinC, bm, h0, k0, bo]
    · intro n
      simp only [joinC, bm, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
      rw [← show ∀ (A B : M R (x.1 (n+1)) (x.1 (n+1)))
          (E F : M R (y.1 (n+1)) (y.1 (n+1))),
          bl (A+B) 0 0 (E+F) = bl A 0 0 E + bl B 0 0 F from by
            intro A B E F
            ext i j
            simp only [add_apply, bv]
            split_ifs <;> simp, hs, ks, bo]
  · rintro ⟨h,h0,hs⟩
    have oneTL (n : ℕ) :
        tl (1 : M R (x.1 n + y.1 n) (x.1 n + y.1 n)) = (1 : M R (x.1 n) (x.1 n)) := by
      ext i j
      simp [tl, one_apply]
    refine ⟨fun n => tl (h n), ?_, ?_⟩
    · have t := congrArg (fun z => (tl (b:=y.1 0) (d:=y.1 0) z : M R (x.1 0) (x.1 0))) h0
      simpa only [joinC, tlL, oneTL] using t
    · intro n
      have t := congrArg (fun z => (tl (b:=y.1 (n+1)) (d:=y.1 (n+1)) z :
        M R (x.1 (n+1)) (x.1 (n+1)))) (hs n)
      have ta (A B : M R (x.1 (n+1)+y.1 (n+1)) (x.1 (n+1)+y.1 (n+1))) :
          (tl (A+B) : M R (x.1 (n+1)) (x.1 (n+1))) = tl A + tl B := rfl
      simpa only [joinC, ta, tlL, tlR, oneTL] using t

lemma transport (d e : D R r) (U V : ∀ n, M R (r n) (r n))
    (h : ∀ n, U n * d n = e n * U (n+1))
    (k : ∀ n, V n * e n = d n * V (n+1))
    (p : ∀ n, U n * V n = 1) : ctr ⟨r,d⟩ → ctr ⟨r,e⟩ := by
  rintro ⟨f,h0,hs⟩
  refine ⟨fun n => U (n+1) * f n * V n, ?_, ?_⟩
  · change d 0 * f 0 = 1 at h0
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc _ (d 0), h0,
      Matrix.mul_one, p]
  · intro n
    have t : d (n+1) * f (n+1) + f n * d n = 1 := hs n
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc _ (V n), k]
    have w := congrArg (fun z => U (n+1) * z * V (n+1)) t
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, p] using w

lemma invariant {x y : C R} (h : SimpleHomotopyEquiv R x y) : ctr x ↔ ctr y := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel _ _ h =>
    cases h with
    | expand d k =>
      rw [expand_eq]
      exact ctr_join _ _ (disk_ctr k)
    | @iso r d e U hu hc =>
      let V : ∀ n, M R (r n) (r n) := fun n => ↑(unitSimple (hu n)).unit⁻¹
      have l (n) : V n * U n = 1 := (unitSimple (hu n)).unit.inv_val
      have p (n) : U n * V n = 1 := (unitSimple (hu n)).unit.val_inv
      have k (n) : V n * e n = d n * V (n+1) := by
        calc
          _ = V n * (e n * U (n+1)) * V (n+1) := by simp [Matrix.mul_assoc, p]
          _ = _ := by rw [← hc, ← Matrix.mul_assoc, l, Matrix.one_mul]
      exact ⟨transport d e U V hc k p, transport e d V U k hc l⟩

lemma permute (x y : C R) (σ : ∀ n, Fin (x.1 n) ≃ Fin (y.1 n))
    (h : ∀ n i j, x.2 n i j = y.2 n (σ n i) (σ (n+1) j)) :
    SimpleHomotopyEquiv R x y := by
  rcases x with ⟨r,d⟩
  rcases y with ⟨s,e⟩
  have t : r = s := funext fun n => by simpa using Fintype.card_congr (σ n)
  subst s
  refine rel _ _ (.iso d e (fun n => pm (σ n))
    (fun n => Submonoid.subset_closure (Or.inr ⟨σ n, rfl⟩)) ?_)
  intro n
  ext i j
  rw [pmL, pmR]
  simpa using h n ((σ n).symm i) j

lemma swap (x y : C R) : SimpleHomotopyEquiv R (joinC x y) (joinC y x) := by
  apply permute _ _ (fun n => finSumFinEquiv.symm.trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv))
  intro n i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [joinC, bl, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right]

lemma join_expand (x : C R) (d : D R r) (k : ℕ) :
    joinC x ⟨expandRank r k, expandDiff d k⟩ =
      (⟨expandRank (fun n => x.1 n + r n) k,
        expandDiff (fun n => bl (x.2 n) 0 0 (d n)) k⟩ : C R) := by
  apply ceq _ _ (by intro n; simp [expandRank]; split <;> omega)
  intro n i j
  simp only [joinC, bv, expandDiff, of_apply, zero_apply]
  split_ifs <;> first | rfl | omega

lemma join_equiv (x : C R) {y z : C R} (h : SimpleHomotopyEquiv R y z) :
    SimpleHomotopyEquiv R (joinC x y) (joinC x z) := by
  induction h with
  | refl => exact refl _
  | symm _ _ _ ih => exact symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact trans _ _ _ ih ik
  | rel _ _ h =>
    cases h with
    | expand d k =>
      rw [join_expand]
      exact rel _ _ (.expand _ k)
    | iso d e U hu hc =>
      refine rel _ _ (.iso _ _ (fun n => bl (1 : M R (x.1 n) (x.1 n)) 0 0 (U n))
        (fun n => liftSimple _ (hu n)) ?_)
      intro n
      simp [bm, hc]

abbrev nilC (R : Type*) [Ring R] : C R := ⟨fun _ => 0, fun _ => 0⟩

lemma discard (x : C R) {y : C R} (h : SimpleHomotopyEquiv R y (nilC R)) :
    SimpleHomotopyEquiv R (joinC y x) x := by
  have t : joinC x (nilC R) = x := by
    refine ceq _ _ (fun _ => rfl) ?_
    intro n i j
    simp only [joinC, nilC, bv]
    rw [dif_pos (show i.val < x.1 n from i.isLt),
      dif_pos (show j.val < x.1 (n+1) from j.isLt)]
  have w := join_equiv x h
  rw [t] at w
  exact trans _ _ _ (swap _ _) w

abbrev pad (d : D R s) (p : ℕ → ℕ) : C R :=
  ⟨fun n => coneRank p s n + p n, fun n => Matrix.of fun i j =>
    if hi : i.val < s n then
      if hj : j.val < s (n+1) then d n ⟨_,hi⟩ ⟨_,hj⟩ else 0
    else if coneRank p s n ≤ i.val ∧ j.val = s (n+1) + (i.val - coneRank p s n)
      then 1 else 0⟩

omit [Ring R] in
lemma cr_ge (p s : ℕ → ℕ) (n : ℕ) : s n ≤ coneRank p s n := by
  cases n <;> simp [coneRank]

set_option maxHeartbeats 1000000 in
lemma pad_step (d : D R s) (p q : ℕ → ℕ) (k : ℕ)
    (h : ∀ n, q n = if n = k then p n + 1 else p n)
    (z : p (k+1) = 0) : SimpleHomotopyEquiv R (pad d p) (pad d q) := by
  have t (n) : coneRank q s n =
      if n = k+1 then coneRank p s n + 1 else coneRank p s n := by
    cases n <;> simp [coneRank, h]
    split <;> omega
  have w : (⟨expandRank (pad d p).1 k, expandDiff (pad d p).2 k⟩ : C R) = pad d q := by
    apply ceq _ _ (by intro n; simp only [expandRank, h, t]; split_ifs <;> omega)
    intro n i j
    have hi := i.isLt
    simp only [pad, expandRank] at hi
    have l := cr_ge p s n
    have m : n = k + 1 → p n = 0 := by rintro rfl; exact z
    have v : n = k → p (n+1) = 0 := by rintro rfl; exact z
    have bound : i.val < coneRank p s n + p n + 1 := by split at hi <;> omega
    simp only [expandDiff, pad, of_apply]
    simp only [t, coneRank.eq_2]
    split_ifs <;> first | rfl | omega | (split at hi <;> omega)
  rw [← w]
  exact rel _ _ (.expand _ k)

lemma pad_all (d : D R s) (p : ℕ → ℕ) (hp : (Function.support p).Finite) :
    SimpleHomotopyEquiv R ⟨s,d⟩ (pad d p) := by
  obtain ⟨k,hk⟩ := hp.bddAbove
  have bounded : ∀ n, k+1 ≤ n → p n = 0 := by
    intro n hn
    by_contra hn'
    have : n ≤ k := hk (show n ∈ Function.support p from hn')
    omega
  clear hk hp
  generalize k+1 = N at bounded
  induction N generalizing p with
  | zero =>
    have t : p = fun _ => 0 := funext fun n => bounded n (Nat.zero_le _)
    subst p
    have w : (⟨s,d⟩ : C R) = pad d (fun _ => 0) := by
      apply ceq _ _ (by intro n; cases n <;> simp [coneRank])
      intro n i j
      simp only [pad, of_apply, dif_pos i.isLt, dif_pos j.isLt]
    rw [← w]
    exact refl _
  | succ n ih =>
    let q := fun a b => if b = n then a else p b
    have step (a) : SimpleHomotopyEquiv R ⟨s,d⟩ (pad d (q a)) := by
      induction a with
      | zero =>
        apply ih
        intro b hb
        by_cases h : b = n
        · simp [q,h]
        · simp [q,h,bounded b (by omega)]
      | succ a ha =>
        refine trans _ _ _ ha (pad_step d _ _ n ?_ ?_)
        · intro b
          simp [q]
          split <;> rfl
        · simp [q, bounded (n+1) le_rfl]
    have t : q (p n) = p := by funext b; by_cases h : b = n <;> simp [q,h]
    simpa only [t] using step (p n)

def hor (A : M R a b) (B : M R a c) : M R a (b+c) :=
  Matrix.of fun i j => if h : j.val < b then A i ⟨_,h⟩ else B i ⟨j.val-b,by omega⟩

def ver (A : M R a c) (B : M R b c) : M R (a+b) c :=
  Matrix.of fun i j => if h : i.val < a then A ⟨_,h⟩ j else B ⟨i.val-a,by omega⟩ j

lemma hv (A : M R a b) (B : M R a c) (X : M R b d) (Y : M R c d) :
    hor A B * ver X Y = A * X + B * Y := by
  ext i j
  simp only [add_apply, mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [hor, ver]

lemma mh (A : M R a b) (B : M R b c) (X : M R b d) :
    A * hor B X = hor (A*B) (A*X) := by
  ext i j
  by_cases h : j.val < c <;> simp [mul_apply, hor, h]

lemma vm (A : M R a c) (B : M R b c) (X : M R c d) :
    ver A B * X = ver (A*X) (B*X) := by
  ext i j
  by_cases h : i.val < a <;> simp [mul_apply, ver, h]

variable (A : D R r) (B : D R s) (f : ∀ n, M R (s n) (r n))

def leftD (r : ℕ → ℕ) {s : ℕ → ℕ} (B : D R s) :
    ∀ n, M R (coneRank r s n) (s (n+1))
  | 0 => B 0
  | n+1 => ver (B (n+1)) 0

def rightD : ∀ n, M R (coneRank r s n) (r n)
  | 0 => f 0
  | n+1 => ver (f (n+1)) (-A n)

def proj (R : Type*) [Ring R] (r s : ℕ → ℕ) (n : ℕ) : M R (r n) (coneRank r s (n+1)) :=
  hor (0 : M R (r n) (s (n+1))) 1

def baseD (r : ℕ → ℕ) {s : ℕ → ℕ} (B : D R s) : D R (coneRank r s) :=
  fun n => hor (leftD r B n) (0 : M R _ (r n))

lemma decomp (n : ℕ) :
    coneDiff A B f n = hor (leftD r B n) (rightD A f n) := by
  cases n with
  | zero => rfl
  | succ n =>
    ext i j
    simp only [coneDiff, leftD, rightD, hor, ver, of_apply]
    repeat erw [of_apply]
    split_ifs <;> erw [of_apply] <;> split <;> first | rfl | omega

lemma padded : pad B r =
    (⟨fun n => coneRank r s n + r n, fun n =>
      bl (baseD r B n) 0 (proj R r s n) 0⟩ : C R) := by
  refine ceq _ _ (fun _ => rfl) ?_
  intro n i j
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,hj⟩ := j
  dsimp only at hi
  dsimp only [pad]
  erw [bv, of_apply]
  cases n <;> simp only [leftD, baseD, proj, hor, ver, of_apply, zero_apply,
    coneRank, one_apply, Fin.ext_iff] at hi ⊢ <;>
    (repeat' first | rfl | omega | erw [of_apply] | dsimp only | split)
  all_goals
    have cut (p : Prop) [Decidable p] (x y z : R) (h : p → x = z) (k : ¬p → y = z) :
        (if p then x else y) = z := by split <;> [apply h; apply k] <;> assumption
    apply cut <;> intro H <;>
      (repeat' first | rfl | omega | erw [of_apply] | dsimp only | split)

lemma hsum (A : M R a b) (B : M R a c) :
    hor A (0 : M R a c) + hor (0 : M R a b) B = hor A B := by
  ext i j
  by_cases h : j.val < b <;> simp [hor,h]

lemma hneg (A : M R a c) :
    hor (0 : M R a b) (-A) = -hor (0 : M R a b) A := by
  ext i j
  by_cases h : j.val < b <;> simp [hor,h]

lemma plusProj (n : ℕ) :
    baseD r B n + rightD A f n * proj R r s n = coneDiff A B f n := by
  rw [decomp]
  unfold baseD proj
  erw [mh]
  simp only [Matrix.mul_zero, Matrix.mul_one]
  exact hsum _ _

lemma projRight (n : ℕ) : proj R r s n * rightD A f (n+1) = -A n := by
  rw [rightD, proj]
  erw [hv]
  simp

lemma coneRight (ha : ∀ n, A n * A (n+1) = 0)
    (hf : ∀ n, B n * f (n+1) = f n * A n) (n : ℕ) :
    coneDiff A B f n * rightD A f (n+1) = 0 := by
  rw [decomp, rightD]
  erw [hv]
  have t : leftD r B n * f (n+1) = rightD A f n * A n := by
    cases n with
    | zero => exact hf 0
    | succ n =>
      rw [leftD, rightD]
      erw [vm, vm]
      simp [hf, Matrix.neg_mul, ha]
      rfl
  rw [t, Matrix.mul_neg, add_neg_cancel]

lemma projCone (n : ℕ) :
    proj R r s n * coneDiff A B f (n+1) = -(A n * proj R r s (n+1)) := by
  rw [decomp]
  erw [mh]
  rw [projRight, leftD, proj, proj]
  erw [hv, mh]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero]
  exact hneg _

def cyl : C R :=
  ⟨fun n => coneRank r s n + r n, fun n =>
    bl (coneDiff A B f n) 0 (proj R r s n) (A n)⟩

lemma toCyl (ha : ∀ n, A n * A (n+1) = 0)
    (hf : ∀ n, B n * f (n+1) = f n * A n) :
    SimpleHomotopyEquiv R (pad B r) (cyl A B f) := by
  rw [padded, cyl]
  refine rel _ _ (.iso _ _ (fun n => bl 1 (rightD A f n) 0 1)
    (fun n => upper _) ?_)
  intro n
  simp [bm, plusProj, coneRight A B f ha hf, projRight]

lemma splitCyl (hc : ctr ⟨coneRank r s, coneDiff A B f⟩) :
    SimpleHomotopyEquiv R (joinC ⟨coneRank r s, coneDiff A B f⟩ ⟨r,A⟩) (cyl A B f) := by
  obtain ⟨h,_,hs⟩ := hc
  let X := fun n => proj R r s n * h n
  have t (n) : X n * coneDiff A B f n = proj R r s n + A n * X (n+1) := by
    have w := congrArg (fun z => proj R r s n * z) (hs n)
    dsimp only at w
    rw [Matrix.mul_add, ← Matrix.mul_assoc, projCone, Matrix.neg_mul,
      Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc (A n)] at w
    unfold X
    conv_rhs => rw [← w]
    abel
  unfold cyl joinC
  refine rel _ _ (.iso _ _ (fun n => bl 1 0 (X n) 1) (fun n => lower _) ?_)
  intro n
  simp [bm, t]

end Cylinder

open Cylinder Relation.EqvGen

theorem OMA.solution : type_of% @OMA.S_mo_234774.main := by
  intro R inst r s A B f hp ha hf hc
  have hz : ctr (nilC R) := by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · ext i
      exact Fin.elim0 i
    · intro n
      ext i
      exact Fin.elim0 i
  have h := (invariant hc).mpr hz
  exact symm _ _ (trans _ _ _ (pad_all B r hp)
    (trans _ _ _ (toCyl A B f ha hf)
      (trans _ _ _ (symm _ _ (splitCyl A B f h)) (discard ⟨r,A⟩ hc))))
