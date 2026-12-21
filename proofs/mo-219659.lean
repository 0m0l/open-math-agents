import OMAStatements.S_mo_219659

open OMA.S_mo_219659

namespace OMA.P_mo_219659

theorem part1 : ∀ {P : Type} (F : ForcingPoset P) (T : P → Prop),
    ConeHomogeneous F →
    (∀ p q, F.le q p → T p → T q) →
    (∀ p, (∀ r, F.le r p → ∃ s, F.le s r ∧ T s) → T p) →
    (∀ p q, Nonempty (ConeIso F p q) → (T p ↔ T q)) →
    (∃ p, T p) → ∀ q, T q := by
  intro P F T hH hdown hdense hinv ⟨p, hp⟩ q
  apply hdense q
  intro r hr
  obtain ⟨p', r', hp', hr', hiso⟩ := hH p r
  exact ⟨r', hr', (hinv p' r' hiso).1 (hdown p p' hp' hp)⟩

def prikryF {K : Type} (U : FilterOn K) : ForcingPoset (PrikryCond U) where
  le := prikryLe U
  le_refl p := ⟨[], by simp, by simp, fun x h => h⟩
  le_trans := by
    rintro p q r ⟨s1, h1, h1s, h1r⟩ ⟨s2, h2, h2s, h2r⟩
    refine ⟨s2 ++ s1, by rw [h1, h2, List.append_assoc], ?_, fun x h => h2r x (h1r x h)⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h2s x hx
    · exact h2r x (h1s x hx)

theorem pc_ext {K : Type} {U : FilterOn K} {a b : PrikryCond U}
    (h1 : a.stem = b.stem) (h2 : a.res = b.res) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

def swapC {K : Type} (U : FilterOn K) (a b : List K) (r : PrikryCond U) : PrikryCond U :=
  ⟨b ++ r.stem.drop a.length, r.res, r.hres⟩

theorem swapC_stem {K : Type} (U : FilterOn K) (a b : List K) (r : PrikryCond U) (s : List K)
    (h : r.stem = a ++ s) : (swapC U a b r).stem = b ++ s := by
  simp [swapC, h]

theorem swap_le {K : Type} (U : FilterOn K) (a b : List K) (R : K → Prop) (hR : U.mem R)
    (r : PrikryCond U) (h : prikryLe U r ⟨a, R, hR⟩) :
    prikryLe U (swapC U a b r) ⟨b, R, hR⟩ := by
  obtain ⟨s, h1, h2, h3⟩ := h
  have h1' : r.stem = a ++ s := h1
  exact ⟨s, swapC_stem U a b r s h1', h2, h3⟩

def coneIso2 {K : Type} (U : FilterOn K) (a b : List K) (R : K → Prop) (hR : U.mem R) :
    ConeIso (prikryF U) ⟨a, R, hR⟩ ⟨b, R, hR⟩ where
  toFun x := ⟨swapC U a b x.1, swap_le U a b R hR x.1 x.2⟩
  invFun y := ⟨swapC U b a y.1, swap_le U b a R hR y.1 y.2⟩
  left_inv := by
    rintro ⟨x, sx, hx, -, -⟩
    have hx' : x.stem = a ++ sx := hx
    apply Subtype.ext
    apply pc_ext
    · show (swapC U b a (swapC U a b x)).stem = x.stem
      rw [swapC_stem U b a _ sx (swapC_stem U a b x sx hx'), hx']
    · rfl
  right_inv := by
    rintro ⟨x, sx, hx, -, -⟩
    have hx' : x.stem = b ++ sx := hx
    apply Subtype.ext
    apply pc_ext
    · show (swapC U a b (swapC U b a x)).stem = x.stem
      rw [swapC_stem U a b _ sx (swapC_stem U b a x sx hx'), hx']
    · rfl
  map_le_iff := by
    rintro ⟨x, sx, hx, -, -⟩ ⟨y, sy, hy, -, -⟩
    have hx' : x.stem = a ++ sx := hx
    have hy' : y.stem = a ++ sy := hy
    show prikryLe U (swapC U a b x) (swapC U a b y) ↔ prikryLe U x y
    unfold prikryLe
    rw [swapC_stem U a b x sx hx', swapC_stem U a b y sy hy', hx', hy']
    simp only [List.append_assoc, List.append_cancel_left_eq] <;> exact Iff.rfl

theorem prikry_homog {K : Type} (U : FilterOn K) : ConeHomogeneous (prikryF U) := by
  intro p q
  refine ⟨⟨p.stem, fun x => p.res x ∧ q.res x, U.inter _ _ p.hres q.hres⟩,
    ⟨q.stem, fun x => p.res x ∧ q.res x, U.inter _ _ p.hres q.hres⟩, ?_, ?_,
    ⟨coneIso2 U _ _ _ _⟩⟩
  · show prikryLe U _ _
    exact ⟨[], by simp, by simp, fun x h => h.1⟩
  · show prikryLe U _ _
    exact ⟨[], by simp, by simp, fun x h => h.2⟩

theorem vp_mono {K : Type} (s : List K) : ∀ (f g : List K → K → Prop),
    (∀ u x, f u x → g u x) → ValidPath f s → ValidPath g s := by
  induction s with
  | nil => intros; trivial
  | cons x xs ih =>
    intro f g h hv
    simp only [ValidPath] at hv ⊢
    exact ⟨h [] x hv.1, ih _ _ (fun u y => h (x :: u) y) hv.2⟩

theorem vp_append {K : Type} (s : List K) : ∀ (t : List K) (f : List K → K → Prop),
    ValidPath f s → ValidPath (fun u => f (s ++ u)) t → ValidPath f (s ++ t) := by
  induction s with
  | nil => intro t f _ h; simpa using h
  | cons x xs ih =>
    intro t f hv ht
    simp only [ValidPath, List.cons_append] at hv ⊢
    exact ⟨hv.1, ih t _ hv.2 ht⟩

def varF {K : Type} (U : K → FilterOn K) (A : K → K → Prop) :
    ForcingPoset (VarPrikryCond U A) where
  le := varPrikryLe U A
  le_refl p := ⟨[], by simp, trivial, fun u x h => by simpa using h⟩
  le_trans := by
    rintro p q r ⟨s1, h1, v1, r1⟩ ⟨s2, h2, v2, r2⟩
    refine ⟨s2 ++ s1, by rw [h1, h2, List.append_assoc],
      vp_append _ _ _ v2 (vp_mono _ _ _ r2 v1), fun u x h => ?_⟩
    have := r2 _ _ (r1 u x h)
    simpa [List.append_assoc] using this

theorem vc_ext {K : Type} {U : K → FilterOn K} {A : K → K → Prop} {a b : VarPrikryCond U A}
    (h1 : a.init = b.init) (h2 : a.last = b.last) (h3 : a.suc = b.suc) : a = b := by
  cases a; cases b; simp only at h1 h2 h3; subst h1 h2 h3; rfl

def vswap {K : Type} {U : K → FilterOn K} {A : K → K → Prop} (ip iq : List K)
    (r : VarPrikryCond U A) : VarPrikryCond U A :=
  ⟨iq ++ r.init.drop ip.length, r.last, r.suc, r.hsuc_mem, r.hsuc_sub⟩

theorem vkey {K : Type} (ri ip : List K) (rl c : K) (s : List K)
    (h : ri ++ [rl] = ip ++ (c :: s)) :
    ri.drop ip.length ++ [rl] = c :: s ∧ ri = ip ++ ri.drop ip.length := by
  have hl := congrArg List.length h
  simp at hl
  have hle : ip.length ≤ ri.length := by omega
  constructor
  · have := congrArg (List.drop ip.length) h
    rw [List.drop_append_of_le_length hle, List.drop_left] at this
    exact this
  · have := congrArg (List.take ip.length) h
    rw [List.take_append_of_le_length hle, List.take_left] at this
    have e := List.take_append_drop ip.length ri
    rw [this] at e
    exact e.symm

theorem vswap_trunk {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (P Q r : VarPrikryCond U A) (hl : P.last = Q.last) (s : List K)
    (h : fullTrunk r = fullTrunk P ++ s) :
    fullTrunk (vswap P.init Q.init r) = fullTrunk Q ++ s := by
  simp only [fullTrunk, List.append_assoc, List.singleton_append] at h
  obtain ⟨h1, -⟩ := vkey _ _ _ _ _ h
  simp only [fullTrunk, vswap, List.append_assoc, List.singleton_append]
  rw [h1, hl]

theorem vswap_inv {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (P Q r : VarPrikryCond U A) (s : List K)
    (h : fullTrunk r = fullTrunk P ++ s) :
    vswap Q.init P.init (vswap P.init Q.init r) = r := by
  simp only [fullTrunk, List.append_assoc, List.singleton_append] at h
  obtain ⟨-, h2⟩ := vkey _ _ _ _ _ h
  apply vc_ext
  · simp only [vswap, List.drop_left]
    exact h2.symm
  · rfl
  · rfl

theorem vswap_le {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (P Q r : VarPrikryCond U A) (hl : P.last = Q.last) (hs : P.suc = Q.suc)
    (h : varPrikryLe U A r P) : varPrikryLe U A (vswap P.init Q.init r) Q := by
  obtain ⟨s, h1, hv, hr⟩ := h
  refine ⟨s, vswap_trunk P Q r hl s h1, ?_, ?_⟩
  · rw [← hs]; exact hv
  · intro u x hx
    rw [← hs]
    exact hr u x hx

def vIso {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (P Q : VarPrikryCond U A) (hl : P.last = Q.last) (hs : P.suc = Q.suc) :
    ConeIso (varF U A) P Q where
  toFun x := ⟨vswap P.init Q.init x.1, vswap_le P Q x.1 hl hs x.2⟩
  invFun y := ⟨vswap Q.init P.init y.1, vswap_le Q P y.1 hl.symm hs.symm y.2⟩
  left_inv := by
    rintro ⟨x, sx, hx, -, -⟩
    exact Subtype.ext (vswap_inv P Q x sx hx)
  right_inv := by
    rintro ⟨y, sy, hy, -, -⟩
    exact Subtype.ext (vswap_inv Q P y sy hy)
  map_le_iff := by
    rintro ⟨x, sx, hx, -, -⟩ ⟨y, sy, hy, -, -⟩
    show varPrikryLe U A (vswap P.init Q.init x) (vswap P.init Q.init y) ↔ varPrikryLe U A x y
    unfold varPrikryLe
    rw [vswap_trunk P Q x hl sx hx, vswap_trunk P Q y hl sy hy, hx, hy]
    simp only [List.append_assoc, List.append_cancel_left_eq] <;> exact Iff.rfl

theorem part3 {K : Type} (U : K → FilterOn K) (A : K → K → Prop) :
    ∃ F : ForcingPoset (VarPrikryCond U A),
      (∀ p' p, F.le p' p ↔ varPrikryLe U A p' p) ∧
      (∀ p q : VarPrikryCond U A, p.last = q.last →
        ∃ p' q', F.le p' p ∧ F.le q' q ∧ Nonempty (ConeIso F p' q')) := by
  refine ⟨varF U A, fun _ _ => Iff.rfl, ?_⟩
  intro p q hl
  have hmP : ∀ u, (U (lastOf p.last u)).mem (fun x => p.suc u x ∧ q.suc u x) := by
    intro u
    refine (U _).inter _ _ (p.hsuc_mem u) ?_
    rw [hl]; exact q.hsuc_mem u
  have hmQ : ∀ u, (U (lastOf q.last u)).mem (fun x => p.suc u x ∧ q.suc u x) := by
    intro u; rw [← hl]; exact hmP u
  let P : VarPrikryCond U A := ⟨p.init, p.last, fun u x => p.suc u x ∧ q.suc u x, hmP,
    fun u x h => p.hsuc_sub u x h.1⟩
  let Q : VarPrikryCond U A := ⟨q.init, q.last, fun u x => p.suc u x ∧ q.suc u x, hmQ,
    fun u x h => q.hsuc_sub u x h.2⟩
  refine ⟨P, Q, ?_, ?_, ⟨vIso P Q hl rfl⟩⟩
  · show varPrikryLe U A P p
    exact ⟨[], by simp [fullTrunk, P], trivial, fun u x h => h.1⟩
  · show varPrikryLe U A Q q
    exact ⟨[], by simp [fullTrunk, Q], trivial, fun u x h => h.2⟩

theorem lastOf_getLast {K : Type} (s : List K) : ∀ (a : K) (l : List K),
    (l ++ a :: s).getLast? = some (lastOf a s) := by
  induction s with
  | nil => intro a l; simp [lastOf]
  | cons x xs ih =>
    intro a l
    have := ih x (l ++ [a])
    simpa [lastOf, List.append_assoc] using this

theorem reach_path {K : Type} (A : K → K → Prop) (s : List K) : ∀ (a : K)
    (suc : List K → K → Prop), (∀ u x, suc u x → A (lastOf a u) x) →
    ValidPath suc s → Reachable A a (lastOf a s) := by
  induction s with
  | nil => intro a _ _ _; exact Reachable.refl a
  | cons x xs ih =>
    intro a suc h hv
    simp only [ValidPath] at hv
    exact Reachable.step (h [] x hv.1) (ih x _ (fun u y hy => h (x :: u) y hy) hv.2)

theorem part4a : ∀ {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
    (p' p : VarPrikryCond U A), varPrikryLe U A p' p → Reachable A p.last p'.last := by
  rintro K U A p' p ⟨s, h, hv, -⟩
  have e : p'.last = lastOf p.last s := by
    have h1 := lastOf_getLast s p.last p.init
    have h2 : (p'.init ++ [p'.last]).getLast? = some p'.last := by simp
    simp only [fullTrunk, List.append_assoc, List.singleton_append] at h
    rw [h, h1] at h2
    exact (Option.some.inj h2).symm
  rw [e]
  exact reach_path A s p.last p.suc p.hsuc_sub hv

theorem reach_rev {K : Type} {A : K → K → Prop} {a c : K} (h : Reachable A a c) :
    a = c ∨ ∃ b, Reachable A a b ∧ A b c := by
  induction h with
  | refl a => exact Or.inl rfl
  | @step a b c hab hbc ih =>
    rcases ih with e | ⟨b', h1, h2⟩
    · subst e; exact Or.inr ⟨_, Reachable.refl _, hab⟩
    · exact Or.inr ⟨b', Reachable.step hab h1, h2⟩

theorem part4b : ∀ (A : Nat → Nat → Prop),
    (∀ i j x, A i x → A j x → i = j) →
    (∀ i x, A i x → i < x) →
    ∀ i j k, Reachable A i k → Reachable A j k →
      Reachable A i j ∨ Reachable A j i := by
  intro A hdis _ i j k hi
  induction hi generalizing j with
  | refl a => intro hj; exact Or.inr hj
  | @step a b c hab hbc ih =>
    intro hj
    rcases ih j hj with h | h
    · exact Or.inl (Reachable.step hab h)
    · rcases reach_rev h with e | ⟨b', h1, h2⟩
      · subst e; exact Or.inl (Reachable.step hab (Reachable.refl _))
      · have := hdis _ _ _ h2 hab
        subst this
        exact Or.inr h1

theorem reach_le {a c : Nat} (h : Reachable (fun i x => x = 2 * i + 2) a c) :
    a ≤ c ∧ (a % 2 = 0 → c % 2 = 0) := by
  induction h with
  | refl a => exact ⟨Nat.le_refl a, id⟩
  | @step a b c hab _ ih =>
    have hab' : b = 2 * a + 2 := hab
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨by omega, fun _ => ?_⟩
    apply ih2
    omega

theorem part4c : ∀ (U : Nat → FilterOn Nat)
    (p q : VarPrikryCond U (fun i x => x = 2 * i + 2)),
    p.last = 0 → q.last = 1 →
    ¬ ∃ p' q', varPrikryLe U (fun i x => x = 2 * i + 2) p' p ∧
      varPrikryLe U (fun i x => x = 2 * i + 2) q' q ∧ p'.last = q'.last := by
  rintro U p q hp hq ⟨p', q', h1, h2, he⟩
  have r1 := part4a U _ p' p h1
  have r2 := part4a U _ q' q h2
  rw [hp] at r1
  rw [hq, ← he] at r2
  rcases part4b _ (fun i j x (hi : x = 2 * i + 2) (hj : x = 2 * j + 2) => by omega)
      (fun i x (h : x = 2 * i + 2) => by omega) 0 1 p'.last r1 r2 with h | h
  · have := (reach_le h).2 rfl
    omega
  · have := (reach_le h).1
    omega

end OMA.P_mo_219659

theorem OMA.solution : type_of% @OMA.S_mo_219659.main := by
  refine ⟨OMA.P_mo_219659.part1, fun U => ⟨OMA.P_mo_219659.prikryF U, fun _ _ => Iff.rfl,
    OMA.P_mo_219659.prikry_homog U⟩, fun U A => OMA.P_mo_219659.part3 U A,
    OMA.P_mo_219659.part4a, OMA.P_mo_219659.part4b, OMA.P_mo_219659.part4c⟩
