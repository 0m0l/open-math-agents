import OMAStatements.S_mo_242929
import Mathlib

-- Problem: mo-242929
-- Upstream: https://mathoverflow.net/questions/242929
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_242929
open OMA.S_mo_242929
variable {A B : Type} {z : A} {a : A → A → A} {i : A → A}
  {w : B} {b : B → B → B} {j : B → B} {f : A → B}

lemma rz (g : IsAbGroup A z a i) (x) : a x z = x :=
  (g.2.1 _ _).trans (g.2.2.1 _)

lemma iz (g : IsAbGroup A z a i) : i z = z :=
  (rz g _).symm.trans (g.2.2.2 _)

lemma uniq (g : IsAbGroup A z a i) {x y} (h : a x y = z) : y = i x := by
  rw [← g.2.2.1 y, ← g.2.2.2 x, g.1, h, rz g]

lemma inv (g : IsAbGroup A z a i) (x) : i (i x) = x :=
  (uniq g (g.2.2.2 x)).symm

lemma swap (g : IsAbGroup A z a i) (x y u v) :
    a (a x y) (a u v) = a (a x u) (a y v) := by
  rw [g.1, ← g.1 y, g.2.1 y u, g.1 u, ← g.1]

lemma ia (g : IsAbGroup A z a i) (x y) : i (a x y) = a (i x) (i y) := by
  symm
  apply uniq g
  rw [g.2.1, swap g, g.2.2.2, g.2.2.2, rz g]

lemma hz (g : IsAbGroup A z a i) (l : IsAbGroup B w b j) (h : IsHom a b f) :
    f z = w := by
  have t := congrArg (b (j (f z))) (h z z)
  rw [rz g, ← l.1, l.2.2.2, l.2.2.1] at t
  exact t.symm

lemma hi (g : IsAbGroup A z a i) (l : IsAbGroup B w b j) (h : IsHom a b f) (x) :
    f (i x) = j (f x) := by
  apply uniq l
  rw [l.2.1, ← h, g.2.2.2, hz g l h]

lemma scalar (h : IsHom a b f) (h0 : f z = w) (hn : ∀ x, f (i x) = j (f x))
    (m : Int) (x) : f (zsmul z a i m x) = zsmul w b j m (f x) := by
  have t (n) : f (nsmul z a n x) = nsmul w b n (f x) := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [nsmul, h, ih, nsmul]
  cases m with
  | ofNat n => exact t n
  | negSucc n => simp only [zsmul, hn, t]

lemma pairScale (m : Int) (x : A) (y : B) :
    zsmul (z,w) (fun u v => (a u.1 v.1,b u.2 v.2)) (fun u => (i u.1,j u.2)) m (x,y) =
      (zsmul z a i m x,zsmul w b j m y) := by
  exact Prod.ext (scalar (f := Prod.fst) (fun _ _ => rfl) rfl (fun _ => rfl) m (x,y))
    (scalar (f := Prod.snd) (fun _ _ => rfl) rfl (fun _ => rfl) m (x,y))

lemma transport (P : ∀ T : Type, T → (T → T → T) → (T → T) → (Int → T → T) → Prop)
    (e : A = Int) (h : P Int 0 (· + ·) Neg.neg (· * ·)) :
    P A (e.mpr 0) ((congrArg (fun T => T → T → T) e).mpr (fun x y : Int => x + y))
      ((congrArg (fun T => T → T) e).mpr (fun x : Int => -x))
      (fun q => (congrArg (fun T => T → T) e).mpr (fun x : Int => q * x)) := by
  subst A
  exact h

lemma sphere (P : ∀ T : Type, T → (T → T → T) → (T → T) → (Int → T → T) → Prop)
    (k : Nat) (h : P Int 0 (· + ·) Neg.neg (· * ·)) :
    P (SphereObj k k) (sphereZero k k) (sphereAdd k k) (sphereNeg k k)
      (fun q => sphereDegMap k q k) := by
  simp only [sphereZero, sphereAdd, sphereNeg, sphereDegMap]
  exact transport P (by simp [SphereObj]) h

lemma part1 : (∀ (X S : Nat → Type)
       (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
       (dX : ∀ n, X (n + 1) → X n)
       (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
       (dS : ∀ n, S (n + 1) → S n)
       (c : ∀ n, S n → X n),
      IsChainComplex X zX addX negX dX →
      IsChainComplex S zS addS negS dS →
      IsChainMap addS addX dS dX c →
      IsChainComplex (ConeObj X S) (coneZero zX zS) (coneAdd addX addS)
        (coneNeg negX negS) (coneDiff addX negS dX dS c) ∧
      IsChainMap addX (coneAdd addX addS) dX (coneDiff addX negS dX dS c) (coneIncl zS) ∧
      IsChainMap (coneAdd addX addS) (shiftAdd addS) (coneDiff addX negS dX dS c)
        (shiftDiff negS dS) (coneProj (X := X) (S := S)) ∧
      (∀ (n : Nat) (x : X n), coneProj n (coneIncl zS n x) = shiftZero zS n) ∧
      ChainHomotopic addS (coneAdd addX addS) (coneNeg negX negS)
        dS (coneDiff addX negS dX dS c)
        (fun n s => coneIncl zS n (c n s))
        (fun n _ => coneZero zX zS n)) := by
  intro X S zx ax ix dx zs as' is' ds c hx hs hc
  have gx := hx.1
  have gs := hs.1
  have dx0 n := hz (gx _) (gx _) (hx.2.1 n)
  have ds0 n := hz (gs _) (gs _) (hs.2.1 n)
  have c0 n := hz (gs _) (gx _) (hc.1 n)
  have sq (n) (x : X (n+2)) (s : S (n+1)) :
      ax n (dx n (ax _ (dx _ x) (c _ s))) (c n (is' _ (ds _ s))) = zx n := by
    rw [hx.2.1, hx.2.2, hc.2, (gx n).2.2.1, hi (gs _) (gx _) (hc.1 n),
      (gx n).2.1, (gx n).2.2.2]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (_|n)
    · exact gx 0
    · refine ⟨fun x y u => Prod.ext ((gx _).1 _ _ _) ((gs _).1 _ _ _),
        fun x y => Prod.ext ((gx _).2.1 _ _) ((gs _).2.1 _ _),
        fun x => Prod.ext ((gx _).2.2.1 _) ((gs _).2.2.1 _),
        fun x => Prod.ext ((gx _).2.2.2 _) ((gs _).2.2.2 _)⟩
  · rintro (_|n) ⟨x,s⟩ ⟨y,t⟩
    · simp only [coneAdd, coneDiff]
      rw [hx.2.1, hc.1]
      exact swap (gx _) _ _ _ _
    · simp only [coneAdd, coneDiff]
      rw [hx.2.1, hc.1, hs.2.1]
      exact Prod.ext (swap (gx _) _ _ _ _) (ia (gs _) _ _)
  · rintro (_|n) ⟨x,s⟩
    · exact sq 0 x s
    · refine Prod.ext (sq _ x s) ?_
      change is' n (ds n (is' _ (ds _ s))) = zs n
      rw [hi (gs _) (gs _) (hs.2.1 n), inv (gs _), hs.2.2]
  · rintro (_|n) x y
    · rfl
    · exact Prod.ext rfl (rz (gs _) _).symm
  · rintro (_|n) x
    · simp only [coneDiff, coneIncl, c0, rz (gx 0)]; rfl
    · simp only [coneDiff, coneIncl, c0, ds0, rz (gx (n+1)), iz (gs n)]; rfl
  · rintro (_|n) x y <;> rfl
  · rintro (_|n) x <;> rfl
  · rintro (_|n) x <;> rfl
  · refine ⟨fun n s => (zx _, s), fun n x y => Prod.ext (rz (gx _) _).symm rfl, ?_, ?_⟩
    · intro x
      simp only [coneIncl, coneZero, coneAdd, coneNeg, coneDiff, dx0, iz (gx 0),
        rz (gx 0), (gx 0).2.2.1]; rfl
    · intro n x
      simp only [coneIncl, coneZero, coneAdd, coneNeg, coneDiff, dx0, iz (gx (n+1)),
        rz (gx (n+1)), (gx (n+1)).2.2.1, iz (gs n), (gs n).2.2.2, rz (gs n)]; rfl

lemma part2 : (∀ (X S : Nat → Type)
       (zX : ∀ n, X n) (addX : ∀ n, X n → X n → X n) (negX : ∀ n, X n → X n)
       (dX : ∀ n, X (n + 1) → X n)
       (zS : ∀ n, S n) (addS : ∀ n, S n → S n → S n) (negS : ∀ n, S n → S n)
       (dS : ∀ n, S (n + 1) → S n)
       (c : ∀ n, S n → X n)
       (m : Int)
       (tau : ∀ n, ConeObj X S n → X n),
      IsChainComplex S zS addS negS dS →
      ChainHomotopic (coneAdd addX addS) (coneAdd addX addS) (coneNeg negX negS)
        (coneDiff addX negS dX dS c) (coneDiff addX negS dX dS c)
        (fun n y => coneIncl zS n (tau n y))
        (fun n y => zsmul (coneZero zX zS n) (coneAdd addX addS n) (coneNeg negX negS n) m y) →
      ChainHomotopic (coneAdd addX addS) (shiftAdd addS) (shiftNeg negS)
        (coneDiff addX negS dX dS c) (shiftDiff negS dS)
        (fun n y => zsmul (shiftZero zS n) (shiftAdd addS n) (shiftNeg negS n) m (coneProj n y))
        (fun n _ => shiftZero zS n)) := by
  intro X S zx ax ix dx zs as' is' ds c m tau hs H
  obtain ⟨h, ha, _, he⟩ := H
  have gs := hs.1
  refine ⟨fun n x => is' n (h n x).2, ?_, fun _ => rfl, ?_⟩
  · intro n x y
    change is' n (h n _).2 = as' n _ _
    rw [ha]
    exact ia (gs _) _ _
  · rintro n ⟨x,s⟩
    have e := congrArg (fun u : X (n+1) × S n => is' n u.2) (he n (x,s))
    let D := coneDiff ax is' dx ds c
    change is' n (as' n (zs n) (is' n (zsmul (zx _, zs n)
      (fun u v : X (n+1) × S n => (ax _ u.1 v.1, as' n u.2 v.2))
      (fun u => (ix _ u.1, is' n u.2)) m (x,s)).2)) =
      is' n (as' n (is' n (ds n (h (n+1) (x,s)).2)) (h n (D n (x,s))).2) at e
    rw [pairScale, (gs n).2.2.1, inv (gs n), ia (gs n)] at e
    change as' n (zsmul (zs n) (as' n) (is' n) m s) (is' n (zs n)) =
      as' n (is' n (ds n (is' _ (h (n+1) (x,s)).2))) (is' n (h n (D n (x,s))).2)
    rw [iz (gs n), rz (gs n), hi (gs _) (gs _) (hs.2.1 n)]
    exact e

lemma intScale (m x : Int) : zsmul 0 (· + ·) Neg.neg m x = m * x := by
  have t (n : Nat) : nsmul 0 (· + ·) n x = (n : Int) * x := by
    induction n with
    | zero => simp [nsmul]
    | succ n ih => rw [nsmul, ih, Nat.cast_succ]; ring
  cases m with
  | ofNat n => exact t n
  | negSucc n => simp [zsmul, t, Int.negSucc_eq]; ring

lemma sg (k n) : IsAbGroup (SphereObj k n) (sphereZero k n) (sphereAdd k n) (sphereNeg k n) := by
  by_cases hn : n = k
  · subst n
    exact sphere (fun T z a i _ => IsAbGroup T z a i) k
      ⟨add_assoc, add_comm, zero_add, neg_add_cancel⟩
  · have : Subsingleton (SphereObj k n) := by simp [SphereObj, hn]; infer_instance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

lemma criterion (k : Nat) (q m : Int)
    (F : SphereObj k k → SphereObj k k) (hf : IsHom (sphereAdd k k) (sphereAdd k k) F)
    (he : ∀ s, zsmul (sphereZero k k) (sphereAdd k k) (sphereNeg k k) m s =
      F (sphereDegMap k q k s)) : q ∣ m := by
  revert F
  apply sphere (fun T z a i d => ∀ F : T → T, IsHom a a F →
    (∀ s, zsmul z a i m s = F (d q s)) → q ∣ m) k
  intro F h e
  have g : IsAbGroup Int 0 (· + ·) Neg.neg :=
    ⟨add_assoc, add_comm, zero_add, neg_add_cancel⟩
  have t := scalar h (hz g g h) (hi g g h) q 1
  rw [intScale, intScale, mul_one] at t
  specialize e 1
  simp only [intScale, mul_one] at e
  exact ⟨F 1, e.trans t⟩

lemma degreeHom (k n : Nat) (q : Int) :
    IsHom (sphereAdd k n) (sphereAdd k n) (sphereDegMap k q n) := by
  by_cases hn : n = k
  · subst n
    exact sphere (fun _ _ a _ d => IsHom a a (d q)) k (mul_add q)
  · have : Subsingleton (SphereObj k n) := by simp [SphereObj, hn]; infer_instance
    exact fun _ _ => Subsingleton.elim _ _

lemma compose (k n : Nat) (q r : Int) (x : SphereObj k n) :
    sphereNeg k n (zsmul (sphereZero k n) (sphereAdd k n) (sphereNeg k n) (q*r) x) =
      sphereDegMap k q n (sphereDegMap k (-r) n x) ∧
    sphereNeg k n (zsmul (sphereZero k n) (sphereAdd k n) (sphereNeg k n) (q*r) x) =
      sphereDegMap k (-r) n (sphereDegMap k q n x) := by
  by_cases hn : n = k
  · subst n
    revert x
    apply sphere (fun T z a i d => ∀ x : T,
      i (zsmul z a i (q*r) x) = d q (d (-r) x) ∧
      i (zsmul z a i (q*r) x) = d (-r) (d q x)) k
    intro x
    simp only [intScale, neg_mul]
    constructor <;> ring
  · have : Subsingleton (SphereObj k n) := by simp [SphereObj, hn]; infer_instance
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

def first {X S : Nat → Type} : ∀ n, ConeObj X S n → X n
  | 0, x => x
  | _+1, (x,_) => x


lemma part3 : (∀ (k : Nat) (q m : Int),
      (∃ tau : ∀ n, ConeObj (SphereObj k) (SphereObj k) n → SphereObj k n,
        IsChainMap (coneAdd (sphereAdd k) (sphereAdd k)) (sphereAdd k)
          (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
          (sphereDiff k) tau ∧
        ChainHomotopic
          (coneAdd (sphereAdd k) (sphereAdd k))
          (coneAdd (sphereAdd k) (sphereAdd k))
          (coneNeg (sphereNeg k) (sphereNeg k))
          (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
          (coneDiff (sphereAdd k) (sphereNeg k) (sphereDiff k) (sphereDiff k) (sphereDegMap k q))
          (fun n y => coneIncl (sphereZero k) n (tau n y))
          (fun n y => zsmul
            (coneZero (sphereZero k) (sphereZero k) n)
            (coneAdd (sphereAdd k) (sphereAdd k) n)
            (coneNeg (sphereNeg k) (sphereNeg k) n) m y)) ↔
      (q ∣ m)) := by
  intro k q m
  let T := SphereObj k
  let z := sphereZero k
  let a := sphereAdd k
  let i := sphereNeg k
  let d := sphereDiff k
  let c := sphereDegMap k q
  let D := coneDiff a i d d c
  have g (n) : IsAbGroup (T n) (z n) (a n) (i n) := sg k n
  have sc : IsChainComplex T z a i d :=
    ⟨g, fun n _ _ => (rz (g n) _).symm, fun _ _ => rfl⟩
  have diff (n) (x : T (n+1)) (s : T n) :
      D n (x,s) = coneIncl (X := T) z n (c n s) := by
    cases n with
    | zero => exact (g 0).2.2.1 _
    | succ n => exact Prod.ext ((g _).2.2.1 _) (iz (g n))
  constructor
  · rintro ⟨tau, _, H⟩
    obtain ⟨h, ha, _, he⟩ := part2 T T z a i d z a i d c m tau sc H
    apply criterion k q m (fun x => h k (coneIncl z k x))
    · intro x y
      have inc (n) (u v : T n) : coneIncl (X := T) z n (a n u v) =
          coneAdd a a n (coneIncl z n u) (coneIncl z n v) := by
        cases n with
        | zero => rfl
        | succ n => exact Prod.ext rfl (rz (g _) _).symm
      change h k (coneIncl z k (a k x y)) = _
      rw [inc, ha]
      rfl
    · intro s
      have e := he k (z _,s)
      change a k (zsmul (z k) (a k) (i k) m s) (i k (z k)) =
        a k (i k (z k)) (h k (D k (z _,s))) at e
      erw [iz (g k), rz (g k), (g k).2.2.1, diff] at e
      exact e
  · rintro ⟨r,rfl⟩
    let u := sphereDegMap k (-r)
    let H : ∀ n, ConeObj T T n → ConeObj T T (n+1) :=
      fun n y => (z _, u n (first n y))
    refine ⟨fun n _ => z n, ⟨fun n _ _ => (rz (g n) _).symm, fun _ _ => rfl⟩,
      H, ?_, ?_, ?_⟩
    · rintro (_|n) x y
      · exact Prod.ext (rz (g _) _).symm (degreeHom k 0 (-r) x y)
      · exact Prod.ext (rz (g _) _).symm (degreeHom k _ (-r) x.1 y.1)
    · intro x
      change a 0 (z 0) (i 0 (zsmul (z 0) (a 0) (i 0) (q*r) x)) =
        a 0 (z 0) (c 0 (u 0 x))
      exact congrArg (a 0 (z 0)) (compose k 0 q r x).1
    · rintro n ⟨x,s⟩
      have fstInc (l) (y : T l) : first (S := T) l (coneIncl z l y) = y := by
        cases l <;> rfl
      have hh : H n (D n (x,s)) = (z _, u n (c n s)) := by
        rw [diff]
        unfold H
        rw [fstInc]
      have scale : zsmul (coneZero z z (n+1)) (coneAdd a a (n+1)) (coneNeg i i (n+1))
          (q*r) (x,s) = (zsmul (z _) (a _) (i _) (q*r) x, zsmul (z _) (a _) (i _) (q*r) s) :=
        pairScale (z := z (n+1)) (w := z n) (a := a _) (b := a _) (i := i _) (j := i _) _ x s
      change coneAdd a a (n+1) (z _,z _) (coneNeg i i (n+1)
        (zsmul (coneZero z z (n+1)) (coneAdd a a (n+1)) (coneNeg i i (n+1)) (q*r) (x,s))) =
        coneAdd a a (n+1) (D (n+1) (z _,u _ x)) (H n (D n (x,s)))
      rw [scale, hh, diff]
      refine Prod.ext ?_ ?_
      · exact ((g _).2.2.1 _).trans ((compose k _ q r x).1.trans (rz (g _) _).symm)
      · exact congrArg (a n (z n)) (compose k n q r s).2

end OMA.Aux_mo_242929

open OMA.Aux_mo_242929

theorem OMA.solution : type_of% @OMA.S_mo_242929.main := by
  exact ⟨part1, part2, part3⟩
