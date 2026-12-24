import OMAStatements.S_mo_235208
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Int.Defs

namespace DiracProof

open OMA.S_mo_235208

section Module

variable {K V W : Type} {R : CommRingData K}
variable {M : ModData R V} {N : ModData R W}

private theorem cancelRight {x y z : V}
    (h : M.add x z = M.add y z) : x = y := by
  have reduce (u : V) : M.add (M.add u z) (M.neg z) = u := by
    rw [M.add_assoc, M.add_neg, M.add_comm u M.zero, M.zero_add]
  simpa only [reduce] using congrArg (fun u => M.add u (M.neg z)) h

private theorem eqZeroOfIdem {x : V} (h : x = M.add x x) : x = M.zero :=
  (cancelRight (M := M) ((M.zero_add x).trans h)).symm

private theorem additiveZero (f : V → W)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    f M.zero = N.zero := by
  apply eqZeroOfIdem (M := N)
  simpa only [M.zero_add] using hf M.zero M.zero

private theorem smulZero (c : K) : M.smul c M.zero = M.zero :=
  additiveZero (M := M) (N := M) (M.smul c) (M.smul_add c)

private theorem zeroSmul (x : V) : M.smul R.zero x = M.zero := by
  apply eqZeroOfIdem (M := M)
  simpa only [R.zero_add] using M.add_smul R.zero R.zero x

private theorem ringNegNeg (a : K) : R.neg (R.neg a) = a := by
  calc
    R.neg (R.neg a) = R.add (R.add a (R.neg a)) (R.neg (R.neg a)) := by
      rw [R.add_neg, R.zero_add]
    _ = a := by
      rw [R.add_assoc, R.add_neg, R.add_comm a R.zero, R.zero_add]

private theorem gauge (D₁ : LinOp M) (D₂ : LinOp N)
    (U : GaugeEquiv D₁ D₂) (lam : K) :
    (∀ v, Eigenspace D₁ lam v ↔ Eigenspace D₂ lam (U.toFun v)) ∧
      (IsEigenvalue D₁ lam ↔ IsEigenvalue D₂ lam) := by
  have inj : Function.Injective U.toFun := fun _ _ h => by
    simpa only [U.left_inv] using congrArg U.invFun h
  have hz := additiveZero U.toFun U.map_add
  have he (v : V) : Eigenspace D₁ lam v ↔ Eigenspace D₂ lam (U.toFun v) := by
    unfold Eigenspace
    rw [← U.intertwine, ← U.map_smul]
    exact ⟨congrArg U.toFun, fun h => inj h⟩
  refine ⟨he, ⟨?_, ?_⟩⟩
  · rintro ⟨v, hn, hv⟩
    exact ⟨U.toFun v, fun h => hn (inj (h.trans hz.symm)), (he v).mp hv⟩
  · rintro ⟨w, hn, hw⟩
    refine ⟨U.invFun w, ?_, (he _).mpr ?_⟩
    · intro h
      apply hn
      rw [← U.right_inv w, h, hz]
    · rwa [U.right_inv]

private theorem charge (D : LinOp M) (J : ChargeConj D) (lam : K) :
    (∀ v, Eigenspace D lam v → Eigenspace D (J.σ lam) (J.toFun v)) ∧
      (J.σ lam = lam → IsEigenvalue D lam →
        ∃ v, v ≠ M.zero ∧ Eigenspace D lam (J.toFun v)) := by
  have he (v : V) (hv : Eigenspace D lam v) :
      Eigenspace D (J.σ lam) (J.toFun v) := by
    unfold Eigenspace at hv ⊢
    rw [← J.comm, hv, J.map_smul]
  refine ⟨he, ?_⟩
  rintro h ⟨v, hn, hv⟩
  exact ⟨v, hn, h ▸ he v hv⟩

private theorem chiralityVector (D : LinOp M) (Γ : ChiralityOp D)
    (lam : K) (v : V) (hv : Eigenspace D lam v) :
    Eigenspace D (R.neg lam) (Γ.toFun v) := by
  unfold Eigenspace at hv ⊢
  have he := Γ.anticomm v
  rw [hv, Γ.map_smul] at he
  apply cancelRight (M := M) (z := M.smul lam (Γ.toFun v))
  calc
    M.add (D.apply (Γ.toFun v)) (M.smul lam (Γ.toFun v)) = M.zero := by
      rw [he, M.add_neg]
    _ = M.add (M.smul (R.neg lam) (Γ.toFun v)) (M.smul lam (Γ.toFun v)) := by
      rw [← M.add_smul, R.add_comm (R.neg lam) lam, R.add_neg, zeroSmul]

private theorem chirality (D : LinOp M) (Γ : ChiralityOp D) (lam : K) :
    IsEigenvalue D lam ↔ IsEigenvalue D (R.neg lam) := by
  have forward (a : K) : IsEigenvalue D a → IsEigenvalue D (R.neg a) := by
    rintro ⟨v, hn, hv⟩
    refine ⟨Γ.toFun v, ?_, chiralityVector D Γ a v hv⟩
    intro h
    have hz := additiveZero Γ.toFun Γ.map_add
    exact hn (by simpa only [Γ.left_inv] using congrArg Γ.invFun (h.trans hz.symm))
  exact ⟨forward lam, fun h => by simpa only [ringNegNeg] using forward (R.neg lam) h⟩

private theorem shift (D : LinOp M) (c mu : K) :
    IsEigenvalue (shiftOp D c) mu ↔ IsEigenvalue D (R.add mu (R.neg c)) := by
  have he (v : V) : Eigenspace (shiftOp D c) mu v ↔
      Eigenspace D (R.add mu (R.neg c)) v := by
    change M.add (D.apply v) (M.smul c v) = M.smul mu v ↔
      D.apply v = M.smul (R.add mu (R.neg c)) v
    have h : M.add (M.smul (R.add mu (R.neg c)) v) (M.smul c v) =
        M.smul mu v := by
      rw [← M.add_smul, R.add_assoc, R.add_comm (R.neg c) c, R.add_neg,
        R.add_comm mu R.zero, R.zero_add]
    rw [← h]
    exact ⟨cancelRight, congrArg (fun x => M.add x (M.smul c v))⟩
  exact ⟨fun ⟨v, hn, hv⟩ => ⟨v, hn, (he v).mp hv⟩,
    fun ⟨v, hn, hv⟩ => ⟨v, hn, (he v).mpr hv⟩⟩

private theorem opZero (D : LinOp M) : D.apply M.zero = M.zero :=
  additiveZero D.apply D.map_add

private theorem zeroEigen (D : LinOp M) (lam : K) : Eigenspace D lam M.zero := by
  unfold Eigenspace
  rw [opZero, smulZero]

private theorem directSum (D₁ : LinOp M) (D₂ : LinOp N) (lam : K) :
    IsEigenvalue (dirSumOp D₁ D₂) lam ↔ IsEigenvalue D₁ lam ∨ IsEigenvalue D₂ lam := by
  constructor
  · rintro ⟨⟨v, w⟩, hn, he⟩
    change (D₁.apply v, D₂.apply w) = (M.smul lam v, N.smul lam w) at he
    by_cases hv : v = M.zero
    · exact Or.inr ⟨w, fun hw => hn (Prod.ext hv hw), congrArg Prod.snd he⟩
    · exact Or.inl ⟨v, hv, congrArg Prod.fst he⟩
  · rintro (⟨v, hn, hv⟩ | ⟨w, hn, hw⟩)
    · exact ⟨(v, N.zero), fun h => hn (congrArg Prod.fst h),
        Prod.ext hv (zeroEigen D₂ lam)⟩
    · exact ⟨(M.zero, w), fun h => hn (congrArg Prod.snd h),
        Prod.ext (zeroEigen D₁ lam) hw⟩

private theorem twist (r : Nat) (hr : 0 < r) (D : LinOp M) (lam : K) :
    (IsEigenvalue (trivialTwistOp r D) lam ↔ IsEigenvalue D lam) ∧
    (∀ v, v ≠ M.zero → Eigenspace D lam v →
      (∀ k : Fin r, coordEmbed (M := M) k v ≠ (finPowMod r M).zero ∧
        Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v)) ∧
      (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ →
        coordEmbed (M := M) k₁ v ≠ coordEmbed (M := M) k₂ v)) := by
  classical
  have embed (v : V) (hn : v ≠ M.zero) (hv : Eigenspace D lam v) (k : Fin r) :
      coordEmbed (M := M) k v ≠ (finPowMod r M).zero ∧
        Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v) := by
    constructor
    · intro h
      apply hn
      simpa [coordEmbed, finPowMod] using congrFun h k
    · apply funext
      intro i
      change Eigenspace D lam (coordEmbed (M := M) k v i)
      by_cases hi : i = k
      · simpa only [coordEmbed, if_pos hi] using hv
      · simpa only [coordEmbed, if_neg hi] using zeroEigen D lam
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨f, hn, hf⟩
    have hex : ∃ i, f i ≠ M.zero := by
      apply Classical.byContradiction
      intro h
      exact hn (funext fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    exact ⟨f i, hi, congrFun hf i⟩
  · rintro ⟨v, hn, hv⟩
    exact ⟨_, embed v hn hv ⟨0, hr⟩⟩
  · intro v hn hv
    refine ⟨embed v hn hv, ?_⟩
    intro k₁ k₂ hk h
    apply hn
    simpa [coordEmbed, hk] using congrFun h k₁

private theorem addEigen (D B : LinOp M) (lam mu : K) (v : V)
    (hd : Eigenspace D lam v) (hb : Eigenspace B mu v) :
    Eigenspace (addOp D B) (R.add lam mu) v := by
  change M.add (D.apply v) (B.apply v) = M.smul (R.add lam mu) v
  rw [M.add_smul, ← hd, ← hb]

end Module

private theorem circle (s lam : Int) :
    IsEigenvalue (circleDirac s) lam ↔ ∃ n : Int, lam = 2 * n + s := by
  constructor
  · rintro ⟨f, hn, hf⟩
    have hex : ∃ n, f n ≠ 0 := by
      apply Classical.byContradiction
      intro h
      exact hn (funext fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩)
    obtain ⟨n, hn⟩ := hex
    have h : (2 * n + s) * f n = lam * f n := congrFun hf n
    exact ⟨n, (mul_right_cancel₀ hn h).symm⟩
  · rintro ⟨n, rfl⟩
    let f (i : Int) : Int := if i = n then 1 else 0
    refine ⟨f, ?_, ?_⟩
    · intro h
      have hh : f n = 0 := congrFun h n
      simp [f] at hh
    · apply funext
      intro i
      change (2 * i + s) * f i = (2 * n + s) * f i
      by_cases hi : i = n
      · subst i
        rfl
      · simp [f, hi]

private theorem circleDisjoint (s lam : Int) :
    ¬ (IsEigenvalue (circleDirac s) lam ∧ IsEigenvalue (circleDirac (s + 1)) lam) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨n, hn⟩ := (circle _ _).mp h₁
  obtain ⟨m, hm⟩ := (circle _ _).mp h₂
  omega

private theorem periodicZero : IsEigenvalue (circleDirac 0) 0 :=
  (circle 0 0).mpr ⟨0, rfl⟩

private theorem periodicNotOne : ¬ IsEigenvalue (circleDirac 0) 1 := by
  intro h
  obtain ⟨n, hn⟩ := (circle 0 1).mp h
  omega

private theorem fullSpectrum (lam : Int) :
    IsEigenvalue (dirSumOp (circleDirac 0) (circleDirac 1)) lam := by
  apply (directSum _ _ _).mpr
  have h : lam % 2 = 0 ∨ lam % 2 = 1 := by omega
  rcases h with h | h
  · exact Or.inl ((circle 0 lam).mpr ⟨lam / 2, by omega⟩)
  · exact Or.inr ((circle 1 lam).mpr ⟨lam / 2, by omega⟩)

end DiracProof

open OMA.S_mo_235208 DiracProof

theorem OMA.solution : type_of% @OMA.S_mo_235208.main := by
  refine ⟨@gauge, @charge, @chirality, @shift, @directSum, @twist, @addEigen, circle,
    ⟨periodicZero, fun h => circleDisjoint 0 0 ⟨periodicZero, h⟩, circleDisjoint 0⟩,
    ?_, fullSpectrum, ?_, ?_, ?_⟩
  · intro s k lam
    obtain ⟨he, hs⟩ := gauge _ _ (circleLargeGauge s k) lam
    exact ⟨hs, he, circleDisjoint s lam⟩
  · exact fun h => periodicNotOne ((twist 2 (by decide) (circleDirac 0) 1).1.mp h)
  · exact (twist 2 (by decide) (circleDirac 0) 0).1.mpr periodicZero
  · intro lam
    exact ⟨chirality _ circleChirality lam, chiralityVector _ circleChirality lam⟩
