import OMAStatements.S_mo_408126

universe u v w
namespace D265
open OMA.S_mo_408126
open OMA.S_mo_408126 renaming PresheafAlgBimod → PB, singletonChain → sC, gsSimpDiff → gS, gsHochDiff → gH, hochschildDiff → hD, restrictBimod → rB, delChain → dC, gsFaceTerm → gF, chainHead → cH, chainLast → cL, edgeChain → eC, t2Presheaf → tP, sierpPoset → sP, GSCochain → GC, altSign → aS, sumFin → sF, Bimodule → Bm, Cochain → Co
section Sums
variable {M : Type v} [AddCommGroup M]
def S (n : Nat) (g : Nat → M) : M := sF n (fun i => g i.val)
theorem Zbw (g : Nat → M) : S 0 g = 0 := rfl
theorem Zbr (n : Nat) (g : Nat → M) : S (n + 1) g = S n g + g n := by
  unfold S
  rfl
theorem Zbn {n : Nat} {g h : Nat → M} (e : ∀ i, i < n → g i = h i) : S n g = S n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Zbr, Zbr, ih (fun i hi => e i (Nat.lt_succ_of_lt hi)), e n (Nat.lt_succ_self n)]
theorem Zcr (n : Nat) (g h : Nat → M) : S n (fun i => g i + h i) = S n g + S n h := by
  induction n with
  | zero => rw [Zbw, Zbw, Zbw, add_zero]
  | succ n ih =>
    rw [Zbr, Zbr, Zbr, ih]
    rw [add_assoc, add_assoc, add_left_comm (g n)]
theorem Zbl (n : Nat) (g : Nat → M) : S (n + 1) g = g 0 + S n (fun i => g (i + 1)) := by
  induction n with
  | zero => rw [Zbr, Zbw, Zbw, zero_add, add_zero]
  | succ n ih =>
    rw [Zbr, ih, Zbr, add_assoc]
theorem Zcc (n m : Nat) (g : Nat → Nat → M) :
    S n (fun i => S m (fun j => g i j)) = S m (fun j => S n (fun i => g i j)) := by
  induction n with
  | zero =>
    rw [Zbw]
    induction m with
    | zero => rfl
    | succ m ih => rw [Zbr, ← ih, Zbw, add_zero]
  | succ n ih =>
    rw [Zbr, ih, ← Zcr]
    exact Zbn fun j _ => (Zbr n _).symm
theorem Zcq {N : Type w} [AddCommGroup N] (φ : M → N) (h0 : φ 0 = 0)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (n : Nat) (g : Nat → M) :
    φ (S n g) = S n (fun i => φ (g i)) := by
  induction n with
  | zero => rw [Zbw, Zbw, h0]
  | succ n ih => rw [Zbr, Zbr, hadd, ih]
theorem Zp {N : Type w} [AddCommGroup N] (φ : M → N)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (x : M) : φ (-x) = -φ x := by
  have h0 : φ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    have h2 := congrArg (fun t => -φ 0 + t) h
    simp only [neg_add_cancel, ← add_assoc] at h2
    rw [zero_add] at h2
    exact h2.symm
  have h := hadd (-x) x
  rw [neg_add_cancel, h0] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm
theorem Zg (x : M) : aS 0 x = x := rfl
theorem Zd (k : Nat) (x : M) : aS (k + 1) x = -aS k x := by
  unfold aS
  by_cases h : k % 2 = 0
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h, neg_neg]
theorem Zm {N : Type w} [AddCommGroup N] (φ : M → N)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (k : Nat) (x : M) :
    φ (aS k x) = aS k (φ x) := by
  unfold aS
  split
  · rfl
  · exact Zp φ hadd x
theorem Zl (k : Nat) (x y : M) : aS k (x + y) = aS k x + aS k y := by
  unfold aS
  split
  · rfl
  · exact neg_add x y
theorem Zb (i j : Nat) (x : M) : aS j (aS i x) = aS (i + j) x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Zd, ih, ← Nat.add_assoc, Zd]
theorem Zv (k n : Nat) (g : Nat → M) :
    aS k (S n g) = S n (fun i => aS k (g i)) :=
  Zcq (aS k) (by unfold aS; split <;> simp only [neg_zero]) (Zl k) n g
theorem Ze (n : Nat) (g : Nat → M) :
    S n g + S n (fun i => -g i) = 0 := by
  induction n with
  | zero => rw [Zbw, Zbw, add_zero]
  | succ n ih =>
    rw [Zbr, Zbr, add_assoc, add_left_comm (g n), ← add_assoc, ih, zero_add,
      add_neg_cancel]
theorem Zbo (E : Nat → Nat → M) :
    ∀ N : Nat, (∀ i j, i < j → j ≤ N → E j i = E i (j - 1)) →
      S (N + 1) (fun j => S N (fun i => aS (i + j) (E j i))) = 0 := by
  intro N
  induction N with
  | zero => intro _; rw [Zbr, Zbw, Zbw, add_zero]
  | succ N ih =>
    intro hE
    have ih' := ih (fun i j hij hj => hE i j hij (Nat.le_succ_of_le hj))
    rw [Zbr (N + 1)]
    have h1 : S (N + 1) (fun j => S (N + 1) (fun i => aS (i + j) (E j i))) =
        S (N + 1) (fun j => S N (fun i => aS (i + j) (E j i))) +
          S (N + 1) (fun j => aS (N + j) (E j N)) := by
      rw [← Zcr]
      exact Zbn (fun j _ => Zbr N _)
    have h2 : S (N + 1) (fun i => aS (i + (N + 1)) (E (N + 1) i)) =
        S (N + 1) (fun j => -aS (N + j) (E j N)) := by
      refine Zbn (fun i hi => ?_)
      rw [hE i (N + 1) hi (Nat.le_refl _), Nat.add_sub_cancel, ← Nat.add_assoc, Zd,
        Nat.add_comm i N]
    rw [h1, ih', zero_add, h2]
    exact Ze _ _
end Sums
section Seq
variable {A : Type u}
def T (q : Nat) (s : Nat → A) : Fin q → A := fun k => s k.val
theorem Zbk {q : Nat} {s s' : Nat → A} (h : ∀ k, k < q → s k = s' k) : T q s = T q s' :=
  funext fun k => h k.val k.isLt
def ext {m : Nat} [Inhabited A] (a : Fin m → A) : Nat → A :=
  fun k => if h : k < m then a ⟨k, h⟩ else default
theorem Zcp {m : Nat} [Inhabited A] (a : Fin m → A) : T m (ext a) = a := by
  funext k
  unfold T ext
  rw [dif_pos k.isLt]
def Zcn (s : Nat → A) : Nat → A := fun k => s (k + 1)
theorem Zca {q : Nat} (s : Nat → A) : tailTuple (T (q + 1) s) = T q (Zcn s) := by
  funext k
  unfold tailTuple T Zcn
  rw [Fin.val_succ]
theorem Zcj {q : Nat} (s : Nat → A) : initTuple (T (q + 1) s) = T q s := by
  funext k
  unfold initTuple T
  rw [Fin.val_castSucc]
end Seq
section Hoch
variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
def mf (s : Nat → A) (i : Nat) : Nat → A :=
  fun k => if k < i then s k else if k = i then s i * s (i + 1) else s (k + 1)
theorem Zz {q : Nat} (s : Nat → A) (i : Fin q) :
    mulFace (T (q + 1) s) i = T q (mf s i.val) := by
  funext k
  unfold mulFace T mf
  by_cases h1 : k.val < i.val
  · rw [if_pos h1, if_pos h1, Fin.val_castSucc]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : k.val = i.val
    · rw [if_pos h2, if_pos h2, Fin.val_castSucc, Fin.val_succ]
    · rw [if_neg h2, if_neg h2, Fin.val_succ]
theorem Zr (B : Bm A M) (a : A) :
    ∀ x y : M, B.lsmul a (x + y) = B.lsmul a x + B.lsmul a y := B.lsmul_add a
theorem Zs (B : Bm A M) (a : A) :
    ∀ x y : M, B.rsmul (x + y) a = B.rsmul x a + B.rsmul y a := fun x y => B.rsmul_add x y a
theorem Zn (B : Bm A M) (a : A) : B.lsmul a 0 = 0 := by
  have h := B.lsmul_add a 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => -B.lsmul a 0 + t) h
  simp only [neg_add_cancel, ← add_assoc] at h2
  rw [zero_add] at h2
  exact h2.symm
theorem Zi (B : Bm A M) (a : A) : B.rsmul 0 a = 0 := by
  have h := B.rsmul_add 0 0 a
  rw [add_zero] at h
  have h2 := congrArg (fun t => -B.rsmul 0 a + t) h
  simp only [neg_add_cancel, ← add_assoc] at h2
  rw [zero_add] at h2
  exact h2.symm
def D (B : Bm A M) (q : Nat) (i : Nat) (f : Co A M q) (s : Nat → A) : M :=
  if i = 0 then B.lsmul (s 0) (f (T q (Zcn s)))
  else if i ≤ q then f (T q (mf s (i - 1)))
  else B.rsmul (f (T q s)) (s q)
theorem Zbz (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) :
    D B q 0 f s = B.lsmul (s 0) (f (T q (Zcn s))) := by
  unfold D
  rw [if_pos rfl]
theorem Zcl (B : Bm A M) (q i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ q) (f : Co A M q)
    (s : Nat → A) : D B q i f s = f (T q (mf s (i - 1))) := by
  unfold D
  rw [if_neg (by omega), if_pos h2]
theorem Zbt (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) :
    D B q (q + 1) f s = B.rsmul (f (T q s)) (s q) := by
  unfold D
  rw [if_neg (by omega), if_neg (by omega)]
theorem Zbx (B : Bm A M) (q i : Nat) (h : q < i) (f : Co A M q) (s : Nat → A) :
    D B q i f s = B.rsmul (f (T q s)) (s q) := by
  unfold D
  rw [if_neg (by omega), if_neg (by omega)]
theorem Zo (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) :
    hD B f (T (q + 1) s) = S (q + 2) (fun i => aS i (D B q i f s)) := by
  unfold hD
  rw [Zca, Zcj, Zbr, Zbl, Zbz, Zbt, Zg]
  have h0 : T (q + 1) s ⟨0, Nat.succ_pos q⟩ = s 0 := rfl
  have hl : T (q + 1) s (Fin.last q) = s q := rfl
  rw [h0, hl]
  have hm : sF q (fun i => aS (i.val + 1) (f (mulFace (T (q + 1) s) i))) =
      S q (fun i => aS (i + 1) (D B q (i + 1) f s)) := by
    unfold S
    congr 1
    funext i
    dsimp only
    rw [Zz, Zcl B q (i.val + 1) (by omega) (by omega), Nat.add_sub_cancel]
  rw [hm, add_assoc]
def E (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) (j i : Nat) : M :=
  if j = 0 then B.lsmul (s 0) (D B q i f (Zcn s))
  else if j ≤ q + 1 then D B q i f (mf s (j - 1))
  else B.rsmul (D B q i f s) (s (q + 1))
theorem Zbv (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) (i : Nat) :
    E B q f s 0 i = B.lsmul (s 0) (D B q i f (Zcn s)) := by
  unfold E; rw [if_pos rfl]
theorem Zck (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) (j i : Nat)
    (h1 : 1 ≤ j) (h2 : j ≤ q + 1) : E B q f s j i = D B q i f (mf s (j - 1)) := by
  unfold E; rw [if_neg (by omega), if_pos h2]
theorem Zcb (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) (i : Nat) :
    E B q f s (q + 2) i = B.rsmul (D B q i f s) (s (q + 1)) := by
  unfold E; rw [if_neg (by omega), if_neg (by omega)]
theorem DD (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) (j : Nat)
    (hj : j ≤ q + 2) :
    D B (q + 1) j (hD B f) s = S (q + 2) (fun i => aS i (E B q f s j i)) := by
  have hT : ∀ t : Nat → A, hD B f (T (q + 1) t) =
      S (q + 2) (fun i => aS i (D B q i f t)) := Zo B q f
  by_cases h0 : j = 0
  · subst h0
    rw [Zbz, hT, Zcq (B.lsmul (s 0)) (Zn B _) (Zr B _)]
    refine Zbn fun i _ => ?_
    rw [Zm _ (Zr B _), Zbv]
  · by_cases h1 : j ≤ q + 1
    · rw [Zcl B (q + 1) j (by omega) h1, hT]
      refine Zbn fun i _ => ?_
      rw [Zck B q f s j i (by omega) h1]
    · have hjq : j = q + 2 := by omega
      subst hjq
      rw [Zbt, hT, Zcq (fun m => B.rsmul m (s (q + 1))) (Zi B _) (Zs B _)]
      refine Zbn fun i _ => ?_
      rw [Zm (fun m => B.rsmul m (s (q + 1))) (Zs B _), Zcb]
theorem Zcg {q : Nat} {s s' : Nat → A} (h : ∀ k, k < q → s k = s' k) :
    T q s = T q s' := Zbk h
theorem L1 (s : Nat → A) (k : Nat) : Zcn (mf s 0) k = Zcn (Zcn s) k := by
  simp (disch := omega) only [mf, Zcn, if_neg]
theorem L2 (s : Nat → A) (j k : Nat) : Zcn (mf s (j + 1)) k = mf (Zcn s) j k := by
  rcases Nat.lt_trichotomy k j with h | h | h
  · simp (disch := omega) only [mf, Zcn, if_pos, if_neg, ↓reduceIte]
  · subst h
    simp (disch := omega) only [mf, Zcn, if_pos, if_neg, ↓reduceIte]
  · simp (disch := omega) only [mf, Zcn, if_pos, if_neg, ↓reduceIte]
theorem L4 (s : Nat → A) (a k : Nat) : mf (mf s (a + 1)) a k = mf (mf s a) a k := by
  rcases Nat.lt_trichotomy k a with h | h | h
  · simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
  · subst h
    simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
    rw [mul_assoc]
  · simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
theorem L5 (s : Nat → A) (a b : Nat) (hab : a < b) (k : Nat) :
    mf (mf s (b + 1)) a k = mf (mf s a) b k := by
  rcases Nat.lt_trichotomy k a with h | h | h
  · simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
  · subst h
    simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
  · rcases Nat.lt_trichotomy k b with h2 | h2 | h2
    · simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
    · subst h2
      simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
    · simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
theorem Zbu (B : Bm A M) (q m : Nat) (h : m + 1 ≤ q) (f : Co A M q)
    (s : Nat → A) : D B q (m + 1) f s = f (T q (mf s m)) := by
  rw [Zcl B q (m + 1) (by omega) h, Nat.add_sub_cancel]
theorem Zcd (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) (m i : Nat)
    (h : m ≤ q) : E B q f s (m + 1) i = D B q i f (mf s m) := by
  rw [Zck B q f s (m + 1) i (by omega) (by omega), Nat.add_sub_cancel]
theorem Zcf (B : Bm A M) (q : Nat) (f : Co A M q) (s : Nat → A) :
    ∀ i j, i < j → j ≤ q + 2 → E B q f s j i = E B q f s i (j - 1) := by
  intro i j hij hj
  rcases Nat.lt_or_ge j (q + 2) with hjq | hjq
  · -- j ≤ q + 1
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, Zcd B q f s m i (by omega)]
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      rw [Zbv, Zbz]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        rw [Zbz, ← B.mul_lsmul, Zcg (fun k _ => L1 s k)]
        have e1 : mf s 0 0 = s 0 * s 1 := by simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
        rw [e1]
        rfl
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [Zbu B q m' (by omega), Zcg (fun k _ => L2 s m' k)]
        have e1 : mf s (m' + 1) 0 = s 0 := by simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
        rw [e1]
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      rw [Zcd B q f s a m (by omega), Zbu B q a (by omega)]
      rcases Nat.lt_or_ge (a + 1) m with ham | ham
      · obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
        rw [Zbu B q b (by omega), Zcg (fun k _ => L5 s a b (by omega) k)]
      · have hma : m = a + 1 := by omega
        subst hma
        rw [Zbu B q a (by omega), Zcg (fun k _ => L4 s a k)]
  · have hj2 : j = q + 2 := by omega
    subst hj2
    have e2 : q + 2 - 1 = q + 1 := by omega
    rw [Zcb, e2]
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      rw [Zbv, Zbz, Zbt, B.bimod_assoc]
      rfl
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      rw [Zcd B q f s a (q + 1) (by omega)]
      rcases Nat.lt_or_ge a q with haq | haq
      · rw [Zbu B q a (by omega), Zbt]
        have e1 : mf s a q = s (q + 1) := by simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
        rw [e1]
      · have ha : a = q := by omega
        subst ha
        rw [Zbt, Zbt, ← B.mul_rsmul]
        have e1 : mf s a a = s a * s (a + 1) := by simp (disch := omega) only [mf, if_pos, if_neg, ↓reduceIte]
        rw [e1, Zcg (s := mf s a) (s' := s) (fun k hk => by simp (disch := omega) only [mf, if_pos])]
theorem Zbg (B : Bm A M) (q : Nat) (f : Co A M q) (a : Fin (q + 2) → A) :
    hD B (hD B f) a = 0 := by
  haveI : Inhabited A := ⟨0⟩
  rw [← Zcp a, Zo]
  have h : S (q + 1 + 2) (fun j => aS j (D B (q + 1) j (hD B f) (ext a))) =
      S (q + 3) (fun j => S (q + 2) (fun i => aS (i + j) (E B q f (ext a) j i))) := by
    refine Zbn fun j hj => ?_
    rw [DD B q f (ext a) j (by omega), Zv]
    exact Zbn fun i _ => Zb i j _
  rw [h]
  exact Zbo (E B q f (ext a)) (q + 2) (Zcf B q f (ext a))
end Hoch
section Low
variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
theorem T0 (s : Nat → A) : T 0 s = (Fin.elim0 : Fin 0 → A) := funext fun k => k.elim0
theorem T1 (s : Nat → A) : T 1 s = fun _ => s 0 := by
  funext k
  have hk : k.val = 0 := by omega
  unfold T
  rw [hk]
theorem Za (x y : M) : x + -y = 0 ↔ x = y := by
  constructor
  · intro h
    have h2 := neg_eq_of_add_eq_zero_left h
    rw [neg_neg] at h2
    exact h2.symm
  · intro h
    rw [h, add_neg_cancel]
theorem Zx (x y z : M) : x + -y + z = 0 ↔ y = x + z := by
  have e : x + -y + z = x + z + -y := by rw [add_assoc, add_comm (-y) z, ← add_assoc]
  rw [e, Za]
  exact ⟨fun h => h.symm, fun h => h.symm⟩
theorem Zby (B : Bm A M) (f : Co A M 0) (s : Nat → A) :
    hD B f (T 1 s) =
      B.lsmul (s 0) (f Fin.elim0) + -(B.rsmul (f Fin.elim0) (s 0)) := by
  rw [Zo, Zbr, Zbr, Zbw, zero_add, Zg, Zd, Zg,
    Zbz, Zbt, T0, T0]
theorem Zce (B : Bm A M) (f : Co A M 1) (s : Nat → A) :
    hD B f (T 2 s) =
      B.lsmul (s 0) (f (fun _ => s 1)) + -(f (fun _ => s 0 * s 1)) +
        B.rsmul (f (fun _ => s 0)) (s 1) := by
  rw [Zo, Zbr, Zbr, Zbr, Zbw, zero_add, Zg, Zd,
    Zd, Zd, Zg, neg_neg, Zbz, Zbt,
    Zbu B 1 0 (Nat.le_refl _), T1, T1, T1]
  rfl
theorem Zch (B : Bm A M) (f : Co A M 0) :
    (∀ a : Fin 1 → A, hD B f a = 0) ↔
      ∀ x : A, B.lsmul x (f Fin.elim0) = B.rsmul (f Fin.elim0) x := by
  haveI : Inhabited A := ⟨0⟩
  constructor
  · intro h x
    have h1 := h (T 1 (fun _ => x))
    rw [Zby] at h1
    exact (Za _ _).mp h1
  · intro h a
    rw [← Zcp a, Zby]
    exact (Za _ _).mpr (h _)
theorem Zbs (B : Bm A M) (f : Co A M 1) :
    (∀ a : Fin 2 → A, hD B f a = 0) ↔
      ∀ x y : A, f (fun _ => x * y) = B.lsmul x (f (fun _ => y)) + B.rsmul (f (fun _ => x)) y := by
  haveI : Inhabited A := ⟨0⟩
  constructor
  · intro h x y
    have h1 := h (T 2 (fun k => if k = 0 then x else y))
    rw [Zce] at h1
    exact (Zx _ _ _).mp h1
  · intro h a
    rw [← Zcp a, Zce]
    exact (Zx _ _ _).mpr (h _ _)
theorem Zba (B : Bm A M) :
    (∀ m : M, envAct B 1 1 m = m) ∧
    (∀ (a₁ a₂ b₁ b₂ : A) (m : M),
      envAct B (a₁ * a₂) (b₂ * b₁) m = envAct B a₁ b₁ (envAct B a₂ b₂ m)) ∧
    (∀ (a₁ a₂ b : A) (m : M), envAct B (a₁ + a₂) b m = envAct B a₁ b m + envAct B a₂ b m) ∧
    (∀ (a b₁ b₂ : A) (m : M), envAct B a (b₁ + b₂) m = envAct B a b₁ m + envAct B a b₂ m) ∧
    (∀ (a b : A) (m₁ m₂ : M), envAct B a b (m₁ + m₂) = envAct B a b m₁ + envAct B a b m₂) := by
  refine ⟨fun m => ?_, fun a₁ a₂ b₁ b₂ m => ?_, fun a₁ a₂ b m => ?_, fun a b₁ b₂ m => ?_,
    fun a b m₁ m₂ => ?_⟩
  · unfold envAct
    rw [B.rsmul_one, B.one_lsmul]
  · unfold envAct
    rw [B.mul_lsmul, B.mul_rsmul, B.bimod_assoc a₂ m b₂, B.bimod_assoc a₂ (B.rsmul m b₂) b₁,
      ← B.bimod_assoc a₂ m b₂]
  · unfold envAct
    rw [B.add_lsmul]
  · unfold envAct
    rw [B.add_rsmul, B.lsmul_add]
  · unfold envAct
    rw [B.rsmul_add, B.lsmul_add]
end Low
section G
variable {P : Type w} {O : Poset P}
theorem a01 (c : Chain O 1) : O.le (c.obj 1) (c.obj 0) := c.antitone 0 1 (Nat.zero_le _)
theorem Zy {p : Nat} {c₁ c₂ : Chain O p} (h : ∀ t, c₁.obj t = c₂.obj t) : c₁ = c₂ := by
  cases c₁ with
  | mk o₁ a₁ =>
    cases c₂ with
    | mk o₂ a₂ =>
      have : o₁ = o₂ := funext h
      subst this
      rfl
theorem Zq (F : PB O) {p q : Nat} (f : GC F p q)
    {W X : P} (a : Fin q → F.alg X) (d d' : Chain O p) (hd : d = d')
    (hW : O.le W (cL d)) (hW' : O.le W (cL d'))
    (hX : O.le (cH d) X) (hX' : O.le (cH d') X) :
    F.resMod hW (f d (fun t => F.resAlg hX (a t))) =
      F.resMod hW' (f d' (fun t => F.resAlg hX' (a t))) := by
  subst hd
  rfl
theorem Zu {p : Nat} (j : Fin (p + 3)) (k : Fin (p + 2)) (t : Fin (p + 1))
    (hkj : k.val < j.val) :
    skipIdx j (skipIdx k t) = skipIdx ⟨k.val, by omega⟩ (skipIdx ⟨j.val - 1, by omega⟩ t) := by
  apply Fin.ext
  unfold skipIdx
  by_cases h1 : t.val < k.val
  · rw [if_pos h1, if_pos (show t.val < j.val - 1 by omega)]
    rw [if_pos (show (t.castSucc).val < j.val by simp only [Fin.val_castSucc]; omega)]
    rw [if_pos (show (t.castSucc).val < k.val by simp only [Fin.val_castSucc]; omega)]
    all_goals simp only [Fin.val_castSucc]
  · rw [if_neg h1]
    by_cases h2 : t.val < j.val - 1
    · rw [if_pos h2, if_pos (show (t.succ).val < j.val by simp only [Fin.val_succ]; omega)]
      rw [if_neg (show ¬ (t.castSucc).val < k.val by simp only [Fin.val_castSucc]; omega)]
      all_goals simp only [Fin.val_castSucc, Fin.val_succ]
    · rw [if_neg h2, if_neg (show ¬ (t.succ).val < j.val by simp only [Fin.val_succ]; omega)]
      rw [if_neg (show ¬ (t.succ).val < k.val by simp only [Fin.val_succ]; omega)]
theorem Zbf {p : Nat} (c : Chain O (p + 2)) (j : Fin (p + 3)) (k : Fin (p + 2))
    (hkj : k.val < j.val) :
    dC (dC c j) k =
      dC (dC c ⟨k.val, by omega⟩) ⟨j.val - 1, by omega⟩ := by
  apply Zy
  intro t
  show c.obj (skipIdx j (skipIdx k t)) = c.obj (skipIdx ⟨k.val, _⟩ (skipIdx ⟨j.val - 1, _⟩ t))
  rw [Zu j k t hkj]
theorem Zt {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N] (φ : M → N)
    (h0 : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y) :
    ∀ (n : Nat) (G : Fin n → M), φ (sF n G) = sF n (fun i => φ (G i)) := by
  intro n
  induction n with
  | zero => intro G; exact h0
  | succ n ih =>
    intro G
    show φ (sF n (fun i => G i.castSucc) + G (Fin.last n)) =
      sF n (fun i => φ (G i.castSucc)) + φ (G (Fin.last n))
    rw [hadd, ih]
theorem Zbb {M : Type v} [AddCommGroup M] :
    ∀ (n : Nat) (G : Fin n → M), sF n G = S n (fun i => if h : i < n then G ⟨i, h⟩ else 0) := by
  intro n
  induction n with
  | zero => intro G; rfl
  | succ n ih =>
    intro G
    show sF n (fun i => G i.castSucc) + G (Fin.last n) = _
    rw [ih, Zbr, dif_pos (Nat.lt_succ_self n)]
    congr 1
    refine Zbn fun i hi => ?_
    rw [dif_pos hi, dif_pos (Nat.lt_succ_of_lt hi)]
    rfl
theorem Zj (F : PB O) {U V : P} (h : O.le V U) :
    letI := F.modGroup U; letI := F.modGroup V
    F.resMod h 0 = 0 := by
  letI := F.modGroup U
  letI := F.modGroup V
  have h1 := F.resMod_add h 0 0
  rw [add_zero] at h1
  have h2 := congrArg (fun t => -F.resMod h 0 + t) h1
  simp only [neg_add_cancel, ← add_assoc] at h2
  rw [zero_add] at h2
  exact h2.symm
theorem Zh {M : Type v} [AddCommGroup M] {n : Nat} {G H : Fin n → M}
    (h : ∀ i, G i = H i) : sF n G = sF n H := congrArg (sF n) (funext h)
def ff (F : PB O) {p q : Nat} (f : GC F p q) (c : Chain O (p + 2))
    (a : Fin q → F.alg (cH c)) (J : Fin (p + 3)) (K : Fin (p + 2)) :
    F.mod (cL c) :=
  F.resMod (c.antitone _ (Fin.last (p + 2)) (Nat.le_of_lt_succ (Fin.isLt _)) :
      O.le (cL c) (cL (dC (dC c J) K)))
    (f (dC (dC c J) K) (fun t => F.resAlg
      (c.antitone ⟨0, Nat.succ_pos _⟩ _ (Nat.zero_le _) :
        O.le (cH (dC (dC c J) K)) (cH c)) (a t)))
theorem Zco (F : PB O) {p q : Nat} (f : GC F p q) (c : Chain O (p + 2))
    (J : Fin (p + 3)) (a : Fin q → F.alg (cH c)) :
    letI := F.modGroup (cL c)
    gF F (gS F f) c J a =
      sF (p + 2) (fun K => aS K.val (ff F f c a J K)) := by
  letI inst : ∀ U, AddCommGroup (F.mod U) := F.modGroup
  refine (Zt (M := F.mod (cL (dC c J))) (N := F.mod (cL c))
    (F.resMod _) (Zj F _) (F.resMod_add _) _ _).trans ?_
  refine Zh fun K => ?_
  refine (Zm (F.resMod _) (F.resMod_add _) _ _).trans ?_
  refine congrArg (aS K.val) ?_
  refine (F.resMod_comp _ _ _).trans ?_
  unfold ff
  refine congrArg (F.resMod _) (congrArg (f _) (funext fun t => F.resAlg_comp _ _ _))
theorem Zbm (F : PB O) {p q : Nat} (f : GC F p q) (c : Chain O (p + 2))
    (a : Fin q → F.alg (cH c)) :
    letI := F.modGroup (cL c)
    gS F (gS F f) c a = 0 := by
  letI inst : ∀ U, AddCommGroup (F.mod U) := F.modGroup
  let E : Nat → Nat → F.mod (cL c) := fun j k =>
    if h : j < p + 3 ∧ k < p + 2 then ff F f c a ⟨j, h.1⟩ ⟨k, h.2⟩ else 0
  have hE : ∀ i j, i < j → j ≤ p + 2 → E j i = E i (j - 1) := by
    intro i j hij hj
    have h1 : j < p + 3 ∧ i < p + 2 := ⟨by omega, by omega⟩
    have h2 : i < p + 3 ∧ j - 1 < p + 2 := ⟨by omega, by omega⟩
    show (if h : j < p + 3 ∧ i < p + 2 then ff F f c a ⟨j, h.1⟩ ⟨i, h.2⟩ else 0) =
      (if h : i < p + 3 ∧ j - 1 < p + 2 then ff F f c a ⟨i, h.1⟩ ⟨j - 1, h.2⟩ else 0)
    rw [dif_pos h1, dif_pos h2]
    exact Zq F f a _ _ (Zbf c ⟨j, h1.1⟩ ⟨i, h1.2⟩ hij) _ _ _ _
  calc gS F (gS F f) c a
      = sF (p + 3) (fun J => aS J.val (gF F (gS F f) c J a)) := rfl
    _ = sF (p + 3) (fun J => aS J.val
          (sF (p + 2) (fun K => aS K.val (ff F f c a J K)))) :=
        Zh fun J => congrArg (aS J.val) (Zco F f c J a)
    _ = S (p + 3) (fun j => S (p + 2) (fun k => aS (k + j) (E j k))) := by
        rw [Zbb]
        refine Zbn fun j hj => ?_
        rw [dif_pos hj, Zbb, Zv]
        refine Zbn fun k hk => ?_
        rw [dif_pos hk, Zb]
        show aS (k + j) (ff F f c a ⟨j, hj⟩ ⟨k, hk⟩) =
          aS (k + j) (if h : j < p + 3 ∧ k < p + 2 then ff F f c a ⟨j, h.1⟩ ⟨k, h.2⟩ else 0)
        rw [dif_pos ⟨hj, hk⟩]
    _ = 0 := Zbo E (p + 2) hE
theorem Zcm {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] (B : Bm A M)
    (q i n : Nat) (G : Fin n → Co A M q) (s : Nat → A) :
    D B q i (fun b => sF n (fun k => aS k.val (G k b))) s =
      sF n (fun k => aS k.val (D B q i (G k) s)) := by
  unfold D
  split
  · rw [Zt (B.lsmul (s 0)) (Zn B _) (Zr B _)]
    exact Zh fun k => Zm _ (Zr B _) _ _
  · split
    · rfl
    · rw [Zt (fun m => B.rsmul m (s q)) (Zi B _) (Zs B _)]
      exact Zh fun k => Zm (fun m => B.rsmul m (s q)) (Zs B _) _ _
theorem Zf (F : PB O) {U V W X : P} (h1 : O.le V U) (h2 : O.le W V)
    (h3 : O.le X W) (h4 : O.le X U) (x : F.alg U) :
    F.resAlg h3 (F.resAlg h2 (F.resAlg h1 x)) = F.resAlg h4 x := by
  rw [F.resAlg_comp, F.resAlg_comp]
theorem key (F : PB O) {p q : Nat} (f : GC F p q) (c : Chain O (p + 1))
    (k : Fin (p + 2)) (s : Nat → F.alg (cH c)) (i : Nat) :
    letI : ∀ U : P, AddCommGroup (F.mod U) := F.modGroup
    letI : ∀ U : P, Ring (F.alg U) := F.algRing
    F.resMod (c.antitone _ (Fin.last (p + 1)) (Nat.le_of_lt_succ (Fin.isLt _)) :
        O.le (cL c) (cL (dC c k)))
      (D (rB F ((dC c k).antitone ⟨0, Nat.succ_pos p⟩ (Fin.last p) (Nat.zero_le _)))
        q i (f (dC c k))
        (fun t => F.resAlg (c.antitone ⟨0, Nat.succ_pos _⟩ _ (Nat.zero_le _) :
          O.le (cH (dC c k)) (cH c)) (s t))) =
    D (rB F (c.antitone ⟨0, Nat.succ_pos (p + 1)⟩ (Fin.last (p + 1)) (Nat.zero_le _)))
      q i (fun b => gF F f c k b) s := by
  letI iM : ∀ U, AddCommGroup (F.mod U) := F.modGroup
  letI iR : ∀ U, Ring (F.alg U) := F.algRing
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    refine (congrArg (F.resMod _) (Zbz _ q _ _)).trans ?_
    refine Eq.trans ?_ (Zbz _ q _ _).symm
    refine (F.resMod_lsmul _ _ _).trans ?_
    unfold rB gF
    dsimp only
    congr 1
    exact Zf F _ _ _ _ _
  · rcases Nat.lt_or_ge q i with hq | hq
    · refine (congrArg (F.resMod _) (Zbx _ q i hq _ _)).trans ?_
      refine Eq.trans ?_ (Zbx _ q i hq _ _).symm
      refine (F.resMod_rsmul _ _ _).trans ?_
      unfold rB gF
      dsimp only
      congr 1
      exact Zf F _ _ _ _ _
    · refine (congrArg (F.resMod _) (Zcl _ q i h0 hq _ _)).trans ?_
      refine Eq.trans ?_ (Zcl _ q i h0 hq _ _).symm
      unfold gF
      dsimp only
      congr 1
      congr 1
      funext t
      unfold T mf
      dsimp only
      by_cases h1 : t.val < i - 1
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : t.val = i - 1
        · rw [if_pos h2, if_pos h2]
          exact (F.resAlg_mul _ _ _).symm
        · rw [if_neg h2, if_neg h2]
theorem Zbj (F : PB O) {p q : Nat} (f : GC F p q) (c : Chain O (p + 1))
    (a : Fin (q + 1) → F.alg (cH c)) :
    gS F (gH F f) c a = gH F (gS F f) c a := by
  letI iM : ∀ U, AddCommGroup (F.mod U) := F.modGroup
  letI iR : ∀ U, Ring (F.alg U) := F.algRing
  haveI : Inhabited (F.alg (cH c)) := ⟨0⟩
  rw [← Zcp a]
  let X : Fin (p + 2) → Nat → F.mod (cL c) := fun k i =>
    D (rB F (c.antitone ⟨0, Nat.succ_pos (p + 1)⟩ (Fin.last (p + 1)) (Nat.zero_le _)))
      q i (fun b => gF F f c k b) (ext a)
  have hL : gS F (gH F f) c (T (q + 1) (ext a)) =
      sF (p + 2) (fun k => aS k.val (S (q + 2) (fun i => aS i (X k i)))) := by
    refine Zh fun k => congrArg (aS k.val) ?_
    show F.resMod _ (hD _ (f (dC c k))
      (T (q + 1) (fun t => F.resAlg _ (ext a t)))) = _
    rw [Zo]
    refine (Zcq (F.resMod _) (Zj F _) (F.resMod_add _) _ _).trans ?_
    refine Zbn fun i _ => ?_
    refine (Zm (F.resMod _) (F.resMod_add _) _ _).trans ?_
    exact congrArg (aS i) (key F f c k (ext a) i)
  have hR : gH F (gS F f) c (T (q + 1) (ext a)) =
      S (q + 2) (fun i => aS i (sF (p + 2) (fun k => aS k.val (X k i)))) := by
    show hD _ (fun b => sF (p + 2) (fun k => aS k.val (gF F f c k b)))
      (T (q + 1) (ext a)) = _
    refine (Zo _ q _ _).trans ?_
    refine Zbn fun i _ => ?_
    exact congrArg (aS i) (Zcm _ q i (p + 2) _ (ext a))
  rw [hL, hR, Zbb]
  have h1 : S (p + 2) (fun k => if h : k < p + 2 then
        aS k (S (q + 2) (fun i => aS i (X ⟨k, h⟩ i))) else 0) =
      S (p + 2) (fun k => S (q + 2) (fun i => if h : k < p + 2 then
        aS i (aS k (X ⟨k, h⟩ i)) else 0)) := by
    refine Zbn fun k hk => ?_
    rw [dif_pos hk, Zv]
    refine Zbn fun i _ => ?_
    rw [dif_pos hk, Zb, Zb]
    exact congrArg (fun n => aS n (X ⟨k, hk⟩ i)) (Nat.add_comm _ _)
  rw [h1, Zcc]
  refine Zbn fun i _ => ?_
  rw [Zbb, Zv]
  refine Zbn fun k hk => ?_
  rw [dif_pos hk, dif_pos hk]
theorem Zbh (c : Chain O 1) : dC c 0 = sC O (c.obj 1) := by
  apply Zy
  intro t
  show c.obj (skipIdx 0 t) = c.obj 1
  congr 1
  apply Fin.ext
  unfold skipIdx
  rw [if_neg (by simp only [Fin.val_zero]; omega)]
  simp only [Fin.val_succ]
  have ht := t.isLt
  show t.val + 1 = 1
  omega
theorem Zbq (c : Chain O 1) : dC c 1 = sC O (c.obj 0) := by
  apply Zy
  intro t
  show c.obj (skipIdx 1 t) = c.obj 0
  congr 1
  apply Fin.ext
  unfold skipIdx
  rw [if_pos (by simp only [Fin.val_one]; omega)]
  simp only [Fin.val_castSucc, Fin.val_zero]
  have ht := t.isLt
  omega
theorem Zbc (F : PB O) {q : Nat} (f : GC F 0 q) (c : Chain O 1)
    (a : Fin q → F.alg (cH c)) :
    gF F f c 0 a = f (sC O (c.obj 1))
      (fun t => F.resAlg (a01 c) (a t)) := by
  refine (Zq F f a _ _ (Zbh c) _ (O.le_refl _) _
    (a01 c)).trans ?_
  exact F.resMod_refl _ _
theorem Zbd (F : PB O) {q : Nat} (f : GC F 0 q) (c : Chain O 1)
    (a : Fin q → F.alg (cH c)) :
    gF F f c 1 a = F.resMod (a01 c)
      (f (sC O (c.obj 0)) a) := by
  refine (Zq F f a _ _ (Zbq c) _ (a01 c) _
    (O.le_refl _)).trans ?_
  congr 1
  congr 1
  funext t
  exact F.resAlg_refl _ _
theorem Zci (F : PB O) {q : Nat} (f : GC F 0 q) (c : Chain O 1)
    (a : Fin q → F.alg (cH c)) :
    letI : ∀ U : P, AddCommGroup (F.mod U) := F.modGroup
    gS F f c a = f (sC O (c.obj 1))
      (fun t => F.resAlg (a01 c) (a t)) +
      -F.resMod (a01 c) (f (sC O (c.obj 0)) a) := by
  letI iM : ∀ U, AddCommGroup (F.mod U) := F.modGroup
  show (0 + aS 0 (gF F f c 0 a)) + aS 1 (gF F f c 1 a) = _
  rw [zero_add, Zg, Zd, Zg, Zbc, Zbd]
theorem Zw (c : Chain O 0) : sC O (c.obj 0) = c := by
  apply Zy
  intro t
  show c.obj 0 = c.obj t
  congr 1
  apply Fin.ext
  have ht := t.isLt
  show 0 = t.val
  omega
theorem Zbp (c : Chain O 1) : eC O (a01 c) = c := by
  apply Zy
  intro t
  show (if t.val = 0 then c.obj 0 else c.obj 1) = c.obj t
  by_cases ht : t.val = 0
  · rw [if_pos ht]
    congr 1
    exact (Fin.ext ht).symm
  · rw [if_neg ht]
    congr 1
    apply Fin.ext
    have ht' := t.isLt
    show 1 = t.val
    omega
theorem Zbe {X : Type u} (a : Fin 0 → X) : a = Fin.elim0 := funext fun t => t.elim0
theorem Zbi {X : Type u} (a : Fin 1 → X) : a = fun _ => a 0 := by
  funext t
  congr 1
  apply Fin.ext
  have ht := t.isLt
  show t.val = 0
  omega
theorem Zcu (F : PB O) (m : GC F 0 0) :
    ((∀ (c : Chain O 1) (a : Fin 0 → F.alg (cH c)),
        letI := F.modGroup (cL c); gS F m c a = 0) ∧
      (∀ (c : Chain O 0) (a : Fin 1 → F.alg (cH c)),
        letI := F.modGroup (cL c); gH F m c a = 0)) ↔
    ((∀ {U V : P} (h : O.le V U),
        F.resMod h (m (sC O U) Fin.elim0) = m (sC O V) Fin.elim0) ∧
      (∀ (U : P) (x : F.alg U),
        letI := F.algRing U; letI := F.modGroup U
        (F.bimod U).lsmul x (m (sC O U) Fin.elim0) =
          (F.bimod U).rsmul (m (sC O U) Fin.elim0) x)) := by
  letI iM : ∀ U, AddCommGroup (F.mod U) := F.modGroup
  letI iR : ∀ U, Ring (F.alg U) := F.algRing
  have hS : ∀ (c : Chain O 1) (a : Fin 0 → F.alg (cH c)),
      gS F m c a = m (sC O (c.obj 1)) Fin.elim0 +
        -F.resMod (a01 c) (m (sC O (c.obj 0)) Fin.elim0) := by
    intro c a
    refine (Zci F m c a).trans ?_
    rw [Zbe (fun t => F.resAlg (a01 c) (a t)), Zbe a]
  have hH : ∀ (U : P),
      ((∀ a : Fin 1 → F.alg U, gH F m (sC O U) a = 0) ↔
        ∀ x : F.alg U, (F.bimod U).lsmul x (m (sC O U) Fin.elim0) =
          (F.bimod U).rsmul (m (sC O U) Fin.elim0) x) := by
    intro U
    refine (Zch _ _).trans ?_
    refine forall_congr' fun x => ?_
    show (F.bimod U).lsmul (F.resAlg (O.le_refl U) x) _ = (F.bimod U).rsmul _ (F.resAlg (O.le_refl U) x) ↔ _
    rw [F.resAlg_refl]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun {U V} h => ?_, fun U => (hH U).mp (h2 (sC O U))⟩
    have e := h1 (eC O h) Fin.elim0
    rw [hS] at e
    exact ((Za _ _).mp e).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun c a => ?_, fun c => ?_⟩
    · rw [hS, h1 (a01 c), add_neg_cancel]
    · let Q : Chain O 0 → Prop := fun d => ∀ a : Fin 1 → F.alg (cH d),
        gH F m d a = 0
      have hQ : Q (sC O (c.obj 0)) := (hH (c.obj 0)).mpr (h2 (c.obj 0))
      exact Eq.subst (motive := Q) (Zw c) hQ
theorem Zk {M : Type v} [AddCommGroup M] (A B C D : M) :
    A + -B - (C + -D) = 0 ↔ A - B = C - D := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  exact Za _ _
theorem Zcs (F : PB O) (c₁ : GC F 1 0) (d₁ : GC F 0 1) :
    ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (cH c)),
        letI := F.modGroup (cL c); gS F c₁ c a = 0) ∧
      (∀ (c : Chain O 1) (a : Fin 1 → F.alg (cH c)),
        letI := F.modGroup (cL c)
        gS F d₁ c a - gH F c₁ c a = 0) ∧
      (∀ (c : Chain O 0) (a : Fin 2 → F.alg (cH c)),
        letI := F.modGroup (cL c); gH F d₁ c a = 0)) ↔
    ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (cH c)),
        letI := F.modGroup (cL c); gS F c₁ c a = 0) ∧
      (∀ {U V : P} (h : O.le V U) (x : F.alg U),
        letI := F.algRing V; letI := F.modGroup V
        d₁ (sC O V) (fun _ => F.resAlg h x) -
          F.resMod h (d₁ (sC O U) (fun _ => x)) =
          (F.bimod V).lsmul (F.resAlg h x) (c₁ (eC O h) Fin.elim0) -
          (F.bimod V).rsmul (c₁ (eC O h) Fin.elim0) (F.resAlg h x)) ∧
      (∀ (U : P) (x y : F.alg U),
        letI := F.algRing U; letI := F.modGroup U
        d₁ (sC O U) (fun _ => x * y) =
          (F.bimod U).lsmul x (d₁ (sC O U) (fun _ => y)) +
          (F.bimod U).rsmul (d₁ (sC O U) (fun _ => x)) y)) := by
  letI iM : ∀ U, AddCommGroup (F.mod U) := F.modGroup
  letI iR : ∀ U, Ring (F.alg U) := F.algRing
  let R : Chain O 1 → Prop := fun d => ∀ x : F.alg (d.obj 0),
    d₁ (sC O (d.obj 1)) (fun _ => F.resAlg (a01 d) x) -
      F.resMod (a01 d) (d₁ (sC O (d.obj 0)) (fun _ => x)) =
      (F.bimod (d.obj 1)).lsmul (F.resAlg (a01 d) x) (c₁ d Fin.elim0) -
      (F.bimod (d.obj 1)).rsmul (c₁ d Fin.elim0) (F.resAlg (a01 d) x)
  have hmid : ∀ c : Chain O 1, (∀ a : Fin 1 → F.alg (cH c),
      gS F d₁ c a - gH F c₁ c a = 0) ↔ R c := by
    intro c
    haveI : Inhabited (F.alg (cH c)) := ⟨0⟩
    have hform : ∀ x : F.alg (c.obj 0),
        gS F d₁ c (fun _ => x) - gH F c₁ c (fun _ => x) =
          (d₁ (sC O (c.obj 1)) (fun _ => F.resAlg (a01 c) x) +
            -F.resMod (a01 c) (d₁ (sC O (c.obj 0)) (fun _ => x)))
          - ((F.bimod (c.obj 1)).lsmul (F.resAlg (a01 c) x) (c₁ c Fin.elim0) +
            -(F.bimod (c.obj 1)).rsmul (c₁ c Fin.elim0) (F.resAlg (a01 c) x)) := by
      intro x
      have e1 := Zci F d₁ c (fun _ => x)
      have e2 : gH F c₁ c (fun _ => x) =
          (F.bimod (c.obj 1)).lsmul (F.resAlg (a01 c) x) (c₁ c Fin.elim0) +
            -(F.bimod (c.obj 1)).rsmul (c₁ c Fin.elim0) (F.resAlg (a01 c) x) :=
        Zby _ (c₁ c) (fun _ => x)
      rw [e1, e2]
    constructor
    · intro h x
      have e := h (fun _ => x)
      rw [hform] at e
      exact (Zk _ _ _ _).mp e
    · intro h a
      rw [Zbi a, hform]
      exact (Zk _ _ _ _).mpr (h _)
  have hH : ∀ (U : P),
      ((∀ a : Fin 2 → F.alg U, gH F d₁ (sC O U) a = 0) ↔
        ∀ x y : F.alg U, d₁ (sC O U) (fun _ => x * y) =
          (F.bimod U).lsmul x (d₁ (sC O U) (fun _ => y)) +
          (F.bimod U).rsmul (d₁ (sC O U) (fun _ => x)) y) := by
    intro U
    refine (Zbs _ _).trans ?_
    refine forall_congr' fun x => forall_congr' fun y => ?_
    show _ = (F.bimod U).lsmul (F.resAlg (O.le_refl U) x) _ +
      (F.bimod U).rsmul _ (F.resAlg (O.le_refl U) y) ↔ _
    rw [F.resAlg_refl, F.resAlg_refl]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun {U V} h x => ?_, fun U => (hH U).mp (h2 (sC O U))⟩
    exact (hmid (eC O h)).mp (h1 (eC O h)) x
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun c => ?_, fun c => ?_⟩
    · have hR : R (eC O (a01 c)) := fun x => h1 _ x
      exact (hmid c).mpr (Eq.subst (motive := R) (Zbp c) hR)
    · let Q : Chain O 0 → Prop := fun d => ∀ a : Fin 2 → F.alg (cH d),
        gH F d₁ d a = 0
      have hQ : Q (sC O (c.obj 0)) := (hH (c.obj 0)).mpr (h2 (c.obj 0))
      exact Eq.subst (motive := Q) (Zw c) hQ
end G
section W
def Zct : (b : Bool) → tP.mod b
  | true => (1 : T2Z)
  | false => (1 : Int)
def bF : (b : Bool) → tP.mod b
  | true => (0 : T2Z)
  | false => (1 : Int)
def dF : (b : Bool) → tP.alg b → tP.mod b
  | true => fun x => (⟨0, (x : T2Z).b, 0⟩ : T2Z)
  | false => fun _ => (0 : Int)
def m0 : GC tP 0 0 := fun c _ => Zct (cL c)
def b0 : GC tP 0 0 := fun c _ => bF (cL c)
def d1 : GC tP 0 1 := fun c a => dF (cL c) (a 0)
theorem Zc {U V : Bool} (h : sP.le V U) (hU : U = false) (hV : V = true) : False := by
  subst hU; subst hV
  rcases h with h | h <;> cases h
theorem gTT : ∀ y z : T2Z, z - z = y * ((0 : T2Z) + -0) - ((0 : T2Z) + -0) * y := by
  intro y z
  rw [add_neg_cancel, mul_zero, zero_mul, sub_self, sub_self]
theorem gFF : ∀ y : Int, (0 : Int) - 0 = y * ((1 : Int) + -1) - ((1 : Int) + -1) * y := by
  intro y
  rw [add_neg_cancel, mul_zero, zero_mul]
theorem gTF : ∀ (y : Int) (z : T2Z),
    (0 : Int) - (⟨0, z.b, 0⟩ : T2Z).a = y * ((1 : Int) + -(0 : T2Z).a) - ((1 : Int) + -(0 : T2Z).a) * y := by
  intro y z
  show (0 : Int) - 0 = y * (1 + -0) - (1 + -0) * y
  simp
theorem Zcw : ∀ x y : T2Z, (⟨0, (x * y).b, 0⟩ : T2Z) = x * ⟨0, y.b, 0⟩ + ⟨0, x.b, 0⟩ * y := by
  intro x y
  rcases x with ⟨a1, b1, c1⟩
  rcases y with ⟨a2, b2, c2⟩
  show T2Z.mk 0 (a1 * b2 + b1 * c2) 0 =
    T2Z.mk (a1 * 0 + 0 * a2) ((a1 * b2 + b1 * 0) + (0 * b2 + b1 * c2)) (c1 * 0 + 0 * c2)
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
theorem Zcv : ∀ x y : Int, (0 : Int) = x * 0 + 0 * y := by
  intro x y
  rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
end W
end D265
open OMA.S_mo_408126
open OMA.S_mo_408126 renaming PresheafAlgBimod → PB, singletonChain → sC, gsSimpDiff → gS, gsHochDiff → gH, hochschildDiff → hD, restrictBimod → rB, delChain → dC, gsFaceTerm → gF, chainHead → cH, chainLast → cL, edgeChain → eC, t2Presheaf → tP, sierpPoset → sP, GSCochain → GC, altSign → aS, sumFin → sF, Bimodule → Bm, Cochain → Co
open D265 in
theorem OMA.solution : type_of% @OMA.S_mo_408126.main := by
  refine ⟨fun B => ⟨fun q f a => Zbg B q f a, fun f => Zch B f,
      fun f => Zbs B f⟩,
    fun O F => ⟨fun U => @Zba _ (F.algRing U) _ (F.modGroup U) (F.bimod U),
      fun h a b m => ?_⟩,
    fun O F => ⟨fun p q f c a => Zbm F f c a,
      fun p q f c a => @Zbg _ (F.algRing _) _ (F.modGroup _) _ q (f c) a,
      fun p q f c a => Zbj F f c a, fun p q f c a => ?_, fun m => ?_, fun c₁ d₁ => ?_⟩,
    by decide, ?_, ?_, ?_⟩
  · unfold envAct
    rw [F.resMod_lsmul, F.resMod_rsmul]
  · letI iM : ∀ U, AddCommGroup (F.mod U) := F.modGroup
    rw [Zbj, Zd, add_neg_cancel]
  · exact Zcu F m
  · exact Zcs F c₁ d₁
  ·
    refine ⟨m0, rfl, ?_⟩
    refine (Zcu tP m0).mpr ⟨fun {U V} h => ?_, fun U x => ?_⟩
    · cases U <;> cases V
      · rfl
      · exact (Zc h rfl rfl).elim
      · rfl
      · rfl
    · cases U
      · exact (fun y : Int => (Int.mul_one y).trans (Int.one_mul y).symm) x
      · exact (fun y : T2Z => (mul_one y).trans (one_mul y).symm) x
  ·
    rintro ⟨m, hm, hH⟩
    letI iM : ∀ U, AddCommGroup (tP.mod U) := tP.modGroup
    letI iR : ∀ U, Ring (tP.alg U) := tP.algRing
    have h := hH (sC sP true) (fun _ => (⟨0, 1, 0⟩ : T2Z))
    have e := (Zby (rB tP (sP.le_refl true)) (m (sC sP true))
      (fun _ => (⟨0, 1, 0⟩ : T2Z))).symm.trans h
    have e2 := (Za _ _).mp e
    have key : ∀ y : T2Z, y = ⟨1, 0, 0⟩ → (⟨0, 1, 0⟩ : T2Z) * y = y * ⟨0, 1, 0⟩ → False := by
      intro y hy hh
      rw [hy] at hh
      exact absurd hh (by decide)
    exact key _ hm e2
  ·
    refine ⟨gS tP b0, d1, rfl, rfl, ?_⟩
    refine (Zcs tP (gS tP b0) d1).mpr
      ⟨fun c a => Zbm tP b0 c a, fun {U V} h x => ?_, fun U x y => ?_⟩
    · cases U <;> cases V
      · exact gFF x
      · exact (Zc h rfl rfl).elim
      · exact gTF (T2Z.a x) x
      · exact gTT x _
    · cases U
      · exact Zcv x y
      · exact Zcw x y
