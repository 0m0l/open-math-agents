import OMAStatements.S_mo_271421
import Mathlib

open OMA.S_mo_271421

namespace OMA.P_mo_271421

lemma conj_symm {G : Grp0} {X : Type} {A : GrpAct G X} {x y : X}
    (h : AreConjugate A x y) : AreConjugate A y x := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨G.inv g, by rw [← A.mul_smul, G.inv_mul_cancel, A.one_smul]⟩

lemma conj_trans {G : Grp0} {X : Type} {A : GrpAct G X} {x y z : X}
    (h : AreConjugate A x y) (k : AreConjugate A y z) : AreConjugate A x z := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨j, rfl⟩ := k
  exact ⟨G.mul j g, A.mul_smul j g x⟩

lemma forms (S : ReductiveParabolicSystem) (T : TitsIndexData S) :
    (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧
    (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
    (IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T) ∧
    (IsQuasiSplit S ↔ Form3GaloisConjClass S) := by
  have every : IsQuasiSplit S ↔ Form1EveryMinSolvable S := by
    constructor
    · rintro ⟨b, hb, hf⟩ p ⟨hp, hmin⟩
      obtain ⟨g, rfl⟩ := S.minFParabolic_conj b p hf
        (fun q _ hq => S.borel_minimal b q hb hq) hp hmin
      exact S.isBorel_of_conj g b hb
    · intro h
      obtain ⟨p, hp⟩ := S.minFParabolic_exists
      exact ⟨p, h p hp, hp.1⟩
  refine ⟨every, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨p, hp⟩ := S.minFParabolic_exists
    exact ⟨p, hp, every.mp h p hp⟩
  · rintro ⟨p, hp, hb⟩
    exact ⟨p, hb, hp.1⟩
  · intro h
    obtain ⟨p, hp⟩ := S.minFParabolic_exists
    exact (T.minParabolic_isBorel_iff p hp).mp (every.mp h p hp)
  · intro h
    exact every.mpr fun p hp => (T.minParabolic_isBorel_iff p hp).mpr h
  constructor
  · rintro ⟨b, hb, hf⟩ p hp
    obtain ⟨c, hc, hcp⟩ := S.borel_le_of_parabolic p
    obtain ⟨g, hg⟩ := S.borel_conj c b hc hb
    let q := S.conj.smul g p
    have hq : S.le b q := hg ▸ S.conj_le g c p hcp
    have hconj : AreConjugate S.conj p q := ⟨g, rfl⟩
    refine ⟨q, fun γ => ?_, hconj⟩
    have hγ : S.le b (S.galAct.smul γ q) := hf γ ▸ S.gal_le γ b q hq
    exact S.std_conj_unique b _ _ hb hγ hq
      (conj_trans (S.gal_conj_preserve γ q p (conj_symm hconj))
        (conj_trans (hp γ) hconj))
  · intro h
    obtain ⟨b, hb⟩ := S.borel_exists
    obtain ⟨q, hq, g, rfl⟩ := h b fun γ => S.borel_conj _ b (S.isBorel_of_gal γ b hb) hb
    exact ⟨_, S.isBorel_of_conj g b hb, hq⟩

lemma fixed_point (H : FrobGrp) (h : LangSurjective H) (B : FrobBorelVariety H) :
    ∃ b : B.Pt, B.frobPt b = b := by
  obtain ⟨b, _⟩ := B.nonempty
  obtain ⟨k, hk⟩ := B.transitive (B.frobPt b) b
  obtain ⟨g, hg⟩ := h k
  have hf : H.frob g = H.grp.mul g k := by
    rw [← hg, langMap, ← H.grp.mul_assoc, H.grp.mul_inv_cancel, H.grp.one_mul]
  exact ⟨_, by rw [B.frob_compat, hf, B.act.mul_smul, hk]⟩

def towerPoint (T : SmoothLiftingTower) (x : T.pts 0) : TowerLimitPoint T :=
  ⟨Nat.rec x T.liftStep, fun n => T.proj_liftStep n _⟩

lemma good (D : GoodReductionLocalData) : IsQuasiSplit D.sys := by
  obtain ⟨b, hb⟩ := fixed_point D.frobG D.langSurj D.frobBorel
  let q := D.integralToRationalBorel (towerPoint D.borelTower (D.specialFiberToTower b hb))
  exact ⟨q.val, q.property⟩

lemma aux_shift (f : List Int) (k : Nat) (x : Int) :
    evalPoly (derivPolyAux (k+1) f) x = evalPoly (derivPolyAux k f) x + evalPoly f x := by
  induction f generalizing k with
  | nil => simp [derivPolyAux, evalPoly]
  | cons c f ih =>
    simp only [derivPolyAux, evalPoly, ih]
    rw [show Int.ofNat (k+1) = Int.ofNat k + 1 from Int.natCast_succ k]
    ring

lemma deriv_cons (c : Int) (f : List Int) (x : Int) :
    evalPoly (derivPoly (c :: f)) x = evalPoly f x + x * evalPoly (derivPoly f) x := by
  cases f with
  | nil => simp [derivPoly, derivPolyAux, evalPoly]
  | cons a f => simp [derivPoly, derivPolyAux, evalPoly, aux_shift, mul_add, add_assoc, add_comm]

lemma taylor (f : List Int) (x d : Int) :
    ∃ q, evalPoly f (x+d) = evalPoly f x + d * evalPoly (derivPoly f) x + d*d*q := by
  induction f with
  | nil => exact ⟨0, by simp [evalPoly, derivPoly]⟩
  | cons c f ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨evalPoly (derivPoly f) x + (x+d)*q, ?_⟩
    rw [deriv_cons, evalPoly, evalPoly, hq]
    ring

lemma hensel (f : List Int) (m a₀ u : Int) (h₀ : m ∣ evalPoly f a₀)
    (hu : m ∣ u * evalPoly (derivPoly f) a₀ - 1) :
    ∃ a : Nat → Int, a 0 = a₀ ∧
      (∀ n, m ^ (n+1) ∣ evalPoly f (a n)) ∧
      (∀ n, m ^ (n+1) ∣ a (n+1) - a n) := by
  let a : Nat → Int := Nat.rec a₀ fun _ x => x - u * evalPoly f x
  have step (n : Nat) : a (n+1) = a n - u * evalPoly f (a n) := rfl
  have inv (n : Nat) : (m ^ (n+1) ∣ evalPoly f (a n)) ∧ (m ∣ a n - a₀) := by
    induction n with
    | zero => simpa [a] using And.intro h₀ (dvd_zero m)
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih.1
      obtain ⟨s, hs⟩ := ih.2
      obtain ⟨r, hr⟩ := hu
      obtain ⟨t, ht⟩ := taylor (derivPoly f) a₀ (m*s)
      have hx : a n = a₀ + m*s := by linarith only [hs]
      have hr' : u * evalPoly (derivPoly f) (a n) - 1 =
          m * (r + u*s*evalPoly (derivPoly (derivPoly f)) a₀ + u*m*s*s*t) := by
        rw [hx, ht]
        linear_combination hr
      obtain ⟨z, hz⟩ := taylor f (a n) (-(u * evalPoly f (a n)))
      constructor
      · refine ⟨-q * (r + u*s*evalPoly (derivPoly (derivPoly f)) a₀ + u*m*s*s*t) +
          m^n * (u*q)^2*z, ?_⟩
        rw [step, sub_eq_add_neg, hz, hq]
        simp only [pow_succ]
        linear_combination -(m^n*m*q) * hr'
      · have hd : m ∣ u * evalPoly f (a n) :=
          dvd_mul_of_dvd_right ((dvd_pow_self m (Nat.succ_ne_zero n)).trans ⟨q, hq⟩) _
        rw [step, sub_right_comm]
        exact dvd_sub ⟨s, hs⟩ hd
  refine ⟨a, rfl, fun n => (inv n).1, fun n => ?_⟩
  rw [step, sub_right_comm, sub_self, zero_sub]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (inv n).1 _)

abbrev bits : Grp0 where
  Carrier := Bool
  one := false
  mul := Bool.xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide

abbrev act (flag : Bool) : GrpAct bits (Option Bool) where
  smul := fun g => Option.map (Bool.xor (flag && g))
  one_smul := by cases flag <;> decide
  mul_smul := by cases flag <;> decide

abbrev sample (flag : Bool) : ReductiveParabolicSystem where
  geomG := bits
  gal := bits
  P := Option Bool
  le := fun p q => p = q ∨ q = none
  isBorel := fun p => p ≠ none
  top := none
  conj := act true
  galAct := act flag
  le_refl := by decide
  le_antisymm := by decide
  le_trans := by decide
  le_top := by decide
  top_fixed := by unfold IsFixed; cases flag <;> decide
  borel_exists := by decide
  borel_minimal := by decide
  borel_le_of_parabolic := by decide
  borel_conj := by unfold AreConjugate; decide
  isBorel_of_conj := by decide
  isBorel_of_gal := by cases flag <;> decide
  gal_le := by cases flag <;> decide
  conj_le := by decide
  gal_conj_preserve := by unfold AreConjugate; cases flag <;> decide
  std_conj_unique := by unfold AreConjugate; decide
  minFParabolic_exists := by unfold IsFixed; cases flag <;> decide
  minFParabolic_conj := by unfold IsFixed AreConjugate; cases flag <;> decide

def sampleTits (flag : Bool) : TitsIndexData (sample flag) where
  Delta := Unit
  resTrivial := fun _ => flag = true
  minParabolic_isBorel_iff := by unfold IsMinFParabolic IsFixed; cases flag <;> decide

lemma split : IsQuasiSplit (sample false) := by unfold IsQuasiSplit IsFixed; decide
lemma nonsplit : ¬ IsQuasiSplit (sample true) := by unfold IsQuasiSplit IsFixed; decide

abbrev sampleFrob : FrobGrp :=
  ⟨bits, fun _ => false, rfl, by decide⟩

def sampleGood : GoodReductionLocalData where
  sys := sample false
  tits := sampleTits false
  frobG := sampleFrob
  langSurj := by unfold LangSurjective langMap; decide
  frobBorel := ⟨Unit, ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩,
    id, ⟨(), trivial⟩, fun _ _ => ⟨false, Subsingleton.elim _ _⟩, fun _ _ => rfl⟩
  borelTower := ⟨fun _ => Unit, fun _ => id, fun _ => id, fun _ _ => rfl⟩
  specialFiberToTower := fun _ _ => ()
  integralToRationalBorel := fun _ => ⟨some false, by decide, by unfold IsFixed; decide⟩

def model : GlobalReductiveModel Nat where
  badPlaces := [0, 1]
  localSys := fun v => sample (decide (v ∈ [0, 1]))
  localTits := fun v => sampleTits (decide (v ∈ [0, 1]))
  goodData := fun v hv => ⟨sampleGood, by simp [sampleGood, hv]⟩

end OMA.P_mo_271421

open OMA.P_mo_271421

theorem OMA.solution : type_of% @OMA.S_mo_271421.main := by
  refine ⟨forms, ⟨fun H => ⟨Iff.rfl, fixed_point H⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fun T x => ⟨towerPoint T x, rfl⟩
  · intro Place M v hv
    obtain ⟨D, hD⟩ := M.goodData v hv
    have h : IsQuasiSplit (M.localSys v) := hD ▸ good D
    obtain ⟨e, _, t, g⟩ := forms (M.localSys v) (M.localTits v)
    exact ⟨h, e.mp h, t.mp h, g.mp h⟩
  · intro f m a₀ u hm hu
    change ∃ a : Nat → Int, a 0 = a₀ ∧
      (∀ n, ((m^(n+1) : Nat) : Int) ∣ evalPoly f (a n)) ∧
      (∀ n, ((m^(n+1) : Nat) : Int) ∣ a (n+1) - a n)
    simpa only [Int.natCast_pow] using hensel f (m : Int) a₀ u hm hu
  · exact ⟨sample false, sampleTits false, sample true, sampleTits true, split, nonsplit⟩
  · refine ⟨model, rfl, nonsplit, nonsplit, ?_⟩
    intro v h₀ h₁
    simpa [model, h₀, h₁] using split
