import OMAStatements.S_mo_321336

open CategoryTheory Filter Topology OMA.S_mo_321336

private def csum (b : ℕ → Bool) (l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, if b i then (i + 1).factorial else 0

private theorem prefixStabilizes (R : Type) [CommRing R] (b : ℕ → Bool)
    {l u : ℕ} (hl : l ≤ u) (hR : ringChar R ∣ (l + 1).factorial) : (csum b u : R) = csum b l := by
  induction u, hl using Nat.le_induction with
  | base => rfl
  | succ u hlu ih =>
    have hdiv : ringChar R ∣ (u + 1).factorial :=
      hR.trans (Nat.factorial_dvd_factorial (by omega))
    have hzero : ((u + 1).factorial : R) = 0 := (ringChar.spec R _).mpr hdiv
    rw [csum, Finset.sum_range_succ, Nat.cast_add]
    change (csum b u : R) + ↑(if b u then (u + 1).factorial else 0) = _
    simp [ih, apply_ite (Nat.cast : ℕ → R), hzero]

private noncomputable def bitOperation (b : ℕ → Bool) : FiniteRingOperation where
  run := fun R _ x => (csum b (ringChar R) : R) * x
  natural := fun R S _ _ f x => by
    have hd : ringChar S ∣ ringChar R := by
      apply (ringChar.spec S _).mp
      rw [← map_natCast f, (ringChar.spec R _).2 (dvd_refl _), map_zero]
    have hc := CharP.char_ne_zero_of_finite R (ringChar R)
    have hs := CharP.char_ne_zero_of_finite S (ringChar S)
    rw [map_mul, map_natCast, prefixStabilizes S b (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hd)
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hs) (by omega))]

private theorem boolUncountable : Uncountable (ℕ → Bool) := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  obtain ⟨i, hi⟩ := hf (fun n => !(f n n))
  have hd := congrFun hi i
  cases h : f i i <;> simp_all

private theorem bitInjection : Function.Injective bitOperation := by
  classical
  intro b c he
  by_contra hbc
  have hd : ∃ i, b i ≠ c i := by simpa [funext_iff] using hbc
  let k := Nat.find hd
  have hk : b k ≠ c k := Nat.find_spec hd
  have hearly (i : ℕ) (hi : i < k) : b i = c i :=
    by_contra fun h => (Nat.not_le_of_lt hi) (Nat.find_min' hd h)
  let N := (k + 2).factorial
  have hNpos : 0 < N := Nat.factorial_pos _
  let : NeZero N := ⟨hNpos.ne'⟩
  have hcut : k + 1 ≤ N :=
    Nat.le_of_dvd hNpos (Nat.dvd_factorial (by omega) (by omega))
  have initial : csum b k = csum c k := by
    unfold csum
    exact Finset.sum_congr rfl (fun i hi => by rw [hearly i (Finset.mem_range.mp hi)])
  have heq : (csum b N : ZMod N) = csum c N := by
    have h := congrArg (fun η : FiniteRingOperation => η.run (CommRingCat.of (ZMod N)) 1) he
    change (csum b (ringChar (ZMod N)) : ZMod N) * 1 =
      (csum c (ringChar (ZMod N)) : ZMod N) * 1 at h
    simpa [ZMod.ringChar_zmod_n] using h
  have hdiv : ringChar (ZMod N) ∣ (k+1+1).factorial := by
    rw [ZMod.ringChar_zmod_n]
  rw [prefixStabilizes (ZMod N) b hcut hdiv,
      prefixStabilizes (ZMod N) c hcut hdiv] at heq
  simp only [csum, Finset.sum_range_succ, Nat.cast_add] at heq
  change (csum b k : ZMod N) + ↑(if b k then (k+1).factorial else 0) =
      (csum c k : ZMod N) + ↑(if c k then (k+1).factorial else 0) at heq
  rw [initial] at heq
  have ht := add_left_cancel heq
  have hne : ((k+1).factorial : ZMod N) ≠ 0 := by
    intro hz
    have hh := (ringChar.spec (ZMod N) _).mp hz
    rw [ZMod.ringChar_zmod_n] at hh
    have hnlt : (k+1).factorial < N := Nat.factorial_lt_of_lt (by omega) (by omega)
    exact (not_le_of_gt hnlt) (Nat.le_of_dvd (Nat.factorial_pos _) hh)
  cases hb : b k <;> cases hc : c k <;> simp_all

private theorem tendstoIntegerOps (b : ℕ → Bool) {ι : Type}
    (D : FiniteRingDiagram ι) (x : LimitPoint D) :
    Tendsto (fun n => liftOperation D (integerOperation (csum b n)) x) atTop
      (𝓝 (liftOperation D (bitOperation b) x)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (ringChar (D.ring i))] with n hn
  change (csum b (ringChar (D.ring i)) : D.ring i) * x.val i =
    (csum b n : D.ring i) * x.val i
  rw [prefixStabilizes (D.ring i) b hn]
  let : Finite (D.ring i) := D.finiteRing i
  exact Nat.dvd_factorial (Nat.pos_of_ne_zero
    (CharP.char_ne_zero_of_finite (D.ring i) _)) (by omega)

private theorem bitContinuous (b : ℕ → Bool) : continuousLimitNatural (bitOperation b) := by
  intro ι κ D E f hf hscalar x
  have h := (hf.tendsto (liftOperation D (bitOperation b) x)).comp (tendstoIntegerOps b D x)
  have h' : Tendsto (fun n => liftOperation E (integerOperation (csum b n)) (f x)) atTop
      (𝓝 (f (liftOperation D (bitOperation b) x))) := by
    apply h.congr'
    exact Eventually.of_forall (fun n => hscalar (csum b n) x)
  exact tendsto_nhds_unique h' (tendstoIntegerOps b E (f x))

private theorem finiteArrow (m : ℕ) (X Y : Obj m) : Finite (Arrow m X Y) := by
  let code : Arrow m X Y → Option (Fin m) ⊕ Fin 4 :=
    fun f => match f with
    | .id _ => .inl none
    | .scale i => .inl (some i)
    | .copy => .inr 0
    | .first => .inr 1
    | .second => .inr 2
    | .add => .inr 3
  apply Finite.of_injective code
  intro f g h
  cases f <;> cases g <;> simp_all [code]

private def leftValues {A : Type} [CommRing A] {m : ℕ} (a : A) (X : Obj m) :
    values A X → values A X :=
  match X with
  | .single => fun x : A => a * x
  | .target => fun x : A => a * x
  | .pair => fun x : A × A => (a * x.1, a * x.2)

private theorem endEq {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A)
    (hgen : Algebra.adjoin ℤ (Set.range s) = ⊤) (η : ProbeEnd s) :
    ∀ (X : Obj m) (x : values A X),
      η.app X x = leftValues (endAtOne η) X x := by
  let u : A → A := η.app .target
  have nat {X Y : Obj m} (f : Arrow m X Y) (x : values A X) :
      η.app Y (evaluate s f x) = evaluate s f (η.app X x) :=
    types_congr_hom (η.naturality f) x
  have copy (x : A) : u x = η.app .single x := nat .copy x
  have pair (x y : A) : η.app .pair (x, y) = (u x, u y) :=
    Prod.ext (nat .first (x,y)).symm (nat .second (x,y)).symm
  have add (x y : A) : u (x + y) = u x + u y := by
    have h := nat .add (x,y)
    change u (x+y) = (η.app .pair (x,y)).1 + (η.app .pair (x,y)).2 at h
    rw [pair x y] at h
    exact h
  let φ : A →+ A := AddMonoidHom.mk' u add
  have scale (i : Fin m) (x : A) : φ (x * s i) = φ x * s i := by
    have h := nat (.scale i) x
    change u (x * s i) = η.app .single x * s i at h
    rw [← copy] at h
    exact h
  have mul (a : A) : ∀ x, φ (x * a) = φ x * a := by
    have ha : a ∈ Algebra.adjoin ℤ (Set.range s) := by rw [hgen]; trivial
    refine Algebra.adjoin_induction (p := fun a _ => ∀ x, φ (x * a) = φ x * a)
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      exact scale i
    · intro z x
      change φ (x * (z : A)) = φ x * (z : A)
      simp only [← zsmul_eq_mul, mul_comm x (z : A), mul_comm (φ x) (z : A), map_zsmul]
    · intro a b _ _ ha hb x
      simp [mul_add, ha x, hb x]
    · intro a b _ _ ha hb x
      rw [← mul_assoc, hb, ha, mul_assoc]
  have all (x : A) : u x = endAtOne η * x := by
    have hh := mul x 1
    simpa [φ, endAtOne, ← copy] using hh
  intro X x
  cases X
  · exact (copy x).symm.trans (all x)
  · exact (pair x.1 x.2).trans (Prod.ext (all x.1) (all x.2))
  · exact all x

private def leftEnd {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A) (a : A) :
    ProbeEnd s where
  app X := TypeCat.ofHom (leftValues a X)
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro x
    cases f
    · rfl
    · rfl
    · exact (mul_assoc a (x : A) _).symm
    · rfl
    · rfl
    · exact mul_add a (x : A × A).1 (x : A × A).2

theorem OMA.solution : type_of% @OMA.S_mo_321336.main := by
  let : Uncountable (ℕ → Bool) := boolUncountable
  let op (b : ℕ → Bool) : {τ : FiniteRingOperation // continuousLimitNatural τ} :=
    ⟨bitOperation b, bitContinuous b⟩
  have hi : Function.Injective op := fun _ _ h => bitInjection (congrArg Subtype.val h)
  refine ⟨hi.uncountable, ?_, finiteArrow, ?_⟩
  · intro ι D τ x hx i j e
    let : Finite (D.ring i) := D.finiteRing i
    let : Finite (D.ring j) := D.finiteRing j
    exact (τ.natural (D.ring i) (D.ring j) (D.transition e) (x i)).trans
      (congrArg (τ.run (D.ring j)) (hx e))
  · intro A _ m s hgen
    constructor
    · intro η θ h
      apply NatTrans.ext
      funext X
      apply ConcreteCategory.hom_ext
      intro x
      rw [endEq s hgen η, endEq s hgen θ, h]
    · intro a
      exact ⟨leftEnd s a, mul_one a⟩
