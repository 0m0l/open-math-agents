import OMAReductions.R_Jacobson_jacobson_conjecture_R1

/-!
# Arithmetic of a minimal counterexample to the Jacobson conjecture

A maximal counterexample quotient has a least nonzero two-sided ideal. This ideal
is square-zero, is annihilated on both sides by the Jacobson radical, and defines
a nonsplit ring extension. Its additive structure separates the two residual cases.

Reduction Jacobson.jacobson_conjecture.R1.H2.R1. Credit: @nixhound.
-/

namespace OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1

private theorem jac_intersection_functorial {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) :
    (⨅ i : ℕ, Ring.jacobson R ^ i) ≤ Ideal.comap f (⨅ i : ℕ, Ring.jacobson S ^ i) := by
  let _ : RingHomSurjective f := ⟨hf⟩
  have hp (i : ℕ) : Ring.jacobson R ^ i ≤ Ideal.comap f (Ring.jacobson S ^ i) := by
    induction i with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ i ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      change f (a*b) ∈ (Ring.jacobson S)^i * Ring.jacobson S
      rw [map_mul]
      exact Ideal.mul_mem_mul (ih ha) (Ring.le_comap_jacobson f hb)
  intro x hx
  change f x ∈ ⨅ i : ℕ, Ring.jacobson S ^ i
  exact Ideal.mem_iInf.mpr fun i => hp i (Ideal.mem_iInf.mp hx i)

private theorem jac_intersection_le_quotient_kernel {R : Type*} [Ring R]
    (I : Ideal R) [I.IsTwoSided] (h : Jacobson.JacobsonConjectureFor (R ⧸ I)) :
    (⨅ i : ℕ, Ring.jacobson R ^ i) ≤ I := by
  have hj := jac_intersection_functorial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  change (⨅ i : ℕ, Ring.jacobson (R ⧸ I) ^ i) = ⊥ at h
  rw [h] at hj
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hj hx)

private theorem jac_intersection_is_twosided {R : Type*} [Ring R] :
    (⨅ i : ℕ, Ring.jacobson R ^ i).IsTwoSided := by
  constructor
  intro b a ha
  exact Ideal.mem_iInf.mpr fun i => Ideal.mul_mem_right _ _ (Ideal.mem_iInf.mp ha i)

private theorem jac_intersection_monolith {R : Type*} [Ring R]
    (hbad : ¬ Jacobson.JacobsonConjectureFor R)
    (hquot : ∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (R ⧸ I)) :
    ∃ K : Ideal R, K.IsTwoSided ∧ K ≠ ⊥ ∧ K = (⨅ i : ℕ, Ring.jacobson R ^ i) ∧
      ∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → K ≤ I :=
  ⟨_, jac_intersection_is_twosided, hbad, rfl,
    fun I _ hI => jac_intersection_le_quotient_kernel I (hquot I hI)⟩

private theorem right_noetherian_of_surjection {R S : Type} [Ring R] [Ring S] [IsRightNoetherianRing R]
    (f : R →+* S) (hs : Function.Surjective f) : IsRightNoetherianRing S := by
  let _ : RingHomSurjective f.op := ⟨fun y => by
    obtain ⟨x,hx⟩ := hs y.unop
    exact ⟨MulOpposite.op x, congrArg MulOpposite.op hx⟩⟩
  let g : R →ₛₗ[f.op] S := {
    toAddHom := f.toAddMonoidHom.toAddHom
    map_smul' := fun r x => by
      change f (x*r.unop) = f x * f r.unop
      exact map_mul f _ _ }
  exact isNoetherian_of_surjective g (LinearMap.range_eq_top.mpr hs)

private theorem maximal_failing_quotient
    (P : ∀ (T : Type) [Ring T], Prop)
    (R : Type) [Ring R] [IsNoetherianRing R] [IsRightNoetherianRing R] (hR : ¬P R) :
    ∃ (S : Type) (_ : Ring S), IsNoetherianRing S ∧ IsRightNoetherianRing S ∧
      (∃ f : R →+* S, Function.Surjective f) ∧ ¬P S ∧
      ∀ (J : Ideal S) [J.IsTwoSided], J ≠ ⊥ → P (S ⧸ J) := by
  classical
  let A : Set (Ideal R) := {I | ∃ (S : Type) (_ : Ring S) (f : R →+* S),
    Function.Surjective f ∧ ¬P S ∧ RingHom.ker f = I}
  have hA : A.Nonempty :=
    ⟨RingHom.ker (RingHom.id R), R, inferInstance, RingHom.id R, Function.surjective_id, hR, rfl⟩
  obtain ⟨I,hI,hi⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) A hA
  obtain ⟨S,rat,f,hf,hS,rfl⟩ := hI
  refine ⟨S,rat,isNoetherianRing_of_surjective R S f hf,right_noetherian_of_surjection f hf,⟨f,hf⟩,hS,?_⟩
  intro J _ hJ
  by_contra hb
  let g := (Ideal.Quotient.mk J).comp f
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have hmem : RingHom.ker g ∈ A := ⟨S ⧸ J, inferInstance, g, hg, hb, rfl⟩
  apply hi _ hmem
  constructor
  · intro x hx
    change Ideal.Quotient.mk J (f x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]
  · intro hle
    apply hJ
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨y,rfl⟩ := hf x
    have hg' : y ∈ RingHom.ker g := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
    exact RingHom.mem_ker.mp (hle hg')

private theorem radical_mul_lt_of_ne_zero {R : Type*} [Ring R] [IsNoetherianRing R]
    (M : Ideal R) (hM : M ≠ 0) : Ring.jacobson R * M < M := by
  exact Submodule.FG.jacobson_smul_lt hM (IsNoetherian.noetherian M)

private theorem radical_mul_minimal_eq_zero {R : Type*} [Ring R] [IsNoetherianRing R]
    (M : Ideal R) [M.IsTwoSided] (hM : M ≠ 0)
    (hmin : ∀ I : Ideal R, I.IsTwoSided → I ≠ 0 → I ≤ M → M ≤ I) :
    Ring.jacobson R * M = 0 := by
  by_contra hn
  have hlt := radical_mul_lt_of_ne_zero M hM
  exact hlt.not_ge (hmin _ inferInstance hn hlt.le)

private theorem minimal_radical_square_zero {R : Type*} [Ring R] [IsNoetherianRing R]
    (M : Ideal R) [M.IsTwoSided] (hM : M ≠ 0) (hle : M ≤ Ring.jacobson R)
    (hmin : ∀ I : Ideal R, I.IsTwoSided → I ≠ 0 → I ≤ M → M ≤ I) :
    M^2 = 0 := by
  apply le_antisymm _ bot_le
  rw [show (2 : ℕ) = 1 + 1 by decide, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
  exact (Ideal.mul_mono_left hle).trans (radical_mul_minimal_eq_zero M hM hmin).le

private theorem exists_right_inverse_of_add_one_mem_radical_shift {R : Type*} [Ring R] (x : R) (hx : x ∈ Ring.jacobson R) :
    ∃ b : R, (x+1)*b = 1 := by
  have inv (a : R) (ha : a-1 ∈ Ring.jacobson R) : ∃ t : R, t*a=1 := by
    rw [← Ideal.jacobson_bot] at ha
    obtain ⟨t,ht⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson a ha
    exact ⟨t,sub_eq_zero.mp ht⟩
  obtain ⟨b,hb⟩ := inv (x+1) (by simpa)
  have hb' : b-1 = -(b*x) := by
    rw [mul_add,mul_one] at hb
    rw [← hb]; abel
  obtain ⟨c,hc⟩ := inv b (hb' ▸ (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_left b hx))
  refine ⟨b,?_⟩
  calc (x+1)*b = (c*b)*((x+1)*b) := by rw [hc,one_mul]
       _ = c*((b*(x+1))*b) := by noncomm_ring
       _ = 1 := by rw [hb,one_mul,hc]

private theorem op_mem_radical {R : Type*} [Ring R] {r : R} (h : r ∈ Ring.jacobson R) :
    MulOpposite.op r ∈ Ring.jacobson Rᵐᵒᵖ := by
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨b,hb⟩ := exists_right_inverse_of_add_one_mem_radical_shift (r*y.unop) (Ideal.mul_mem_right _ _ h)
  refine ⟨MulOpposite.op b, ?_⟩
  apply Ideal.mem_bot.mpr
  apply MulOpposite.unop_injective
  change r*(y.unop*b)+b-1=0
  rw [add_mul,one_mul,mul_assoc] at hb
  exact sub_eq_zero.mpr hb

private theorem minimal_ideal_mul_radical_eq_zero {R : Type*} [Ring R] [IsRightNoetherianRing R]
    (M : Ideal R) [M.IsTwoSided] (hM : M ≠ ⊥)
    (hmin : ∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) :
    M * Ring.jacobson R = 0 := by
  let N : Submodule Rᵐᵒᵖ R := {
    carrier := M
    zero_mem' := M.zero_mem
    add_mem' := M.add_mem
    smul_mem' := fun a _ h => Ideal.mul_mem_right a.unop M h }
  have hn : N ≠ ⊥ := by
    intro e
    apply hM
    apply le_antisymm _ bot_le
    intro x hx
    have : x ∈ N := hx
    rwa [e] at this
  have hs := Submodule.FG.jacobson_smul_lt hn (IsNoetherian.noetherian N)
  by_contra hb
  apply hs.not_ge
  intro x hx
  have hx' : x ∈ M * Ring.jacobson R := hmin _ hb hx
  refine Submodule.mul_induction_on hx' ?_ ?_
  · intro a ha b hb
    exact Submodule.smul_mem_smul (op_mem_radical hb) (show a∈N from ha)
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

/-- A square-zero kernel inside the square of its two-sided annihilator has no ring section. -/
theorem quotient_no_ring_section {R : Type*} [Ring R]
    (J K : Ideal R) [K.IsTwoSided] (hK : K ≠ ⊥) (hsq : K ≤ J^2)
    (hleft : J*K = ⊥) (hright : K*J = ⊥) :
    ¬ ∃ s : R ⧸ K →+* R, ∀ q, Ideal.Quotient.mk K (s q) = q := by
  rintro ⟨s, hs⟩
  let π := Ideal.Quotient.mk K
  have delta (x : R) : x - s (π x) ∈ K := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,hs]
    exact sub_self _
  have KJ : K ≤ J := hsq.trans (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have liftJ (x : R) (hx : x ∈ J) : s (π x) ∈ J := by
    have := J.sub_mem hx (KJ (delta x))
    simpa only [sub_sub_cancel] using this
  have inRange {x : R} (hx : x ∈ J^2) : x ∈ s.range := by
    rw [show (2 : ℕ) = 1+1 by decide, Submodule.pow_succ, Submodule.pow_one] at hx
    refine Submodule.mul_induction_on (C := fun z => z ∈ s.range) hx ?_ (fun x y hx hy => s.range.add_mem hx hy)
    intro a ha b hb
    have av : (a - s (π a))*b = 0 :=
      Ideal.mem_bot.mp (hright ▸ Ideal.mul_mem_mul (delta a) hb)
    have bv : s (π a)*(b - s (π b)) = 0 :=
      Ideal.mem_bot.mp (hleft ▸ Ideal.mul_mem_mul (liftJ a ha) (delta b))
    rw [sub_mul, sub_eq_zero] at av
    rw [mul_sub, sub_eq_zero] at bv
    rw [av,bv,← map_mul]
    exact s.mem_range_self _
  apply hK
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨q, rfl⟩ := RingHom.mem_range.mp (inRange (hsq hx))
  have hq : q = 0 := (hs q).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  rw [hq,map_zero]
  exact Ideal.zero_mem _

/-- In a Noetherian ring with a least nonzero two-sided ideal, a central zero divisor
is nilpotent. Powers of a central multiplication have two-sided kernels and images. -/
theorem central_nilpotent_or_injective {R : Type*} [Ring R] [IsNoetherianRing R]
    (M : Ideal R) (hne : M ≠ ⊥)
    (hmin : ∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → M ≤ I)
    (a : R) (ha : ∀ r : R, Commute a r) :
    IsNilpotent a ∨ Function.Injective (fun x : R => x*a) := by
  let f := LinearMap.mulRight R a
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Module.End.eventually_disjoint_ker_pow_range_pow f)
  let t := N+1
  let g := LinearMap.mulRight R (a^t)
  have dis : Disjoint (LinearMap.ker g) (LinearMap.range g) := by
    simpa [f,g] using hN t (by dsimp [t]; omega)
  let kerTwo : Ideal.IsTwoSided (LinearMap.ker g) := by
    constructor
    intro x r hx
    change x * a^t = 0 at hx
    change x*r*a^t = 0
    rw [mul_assoc, ← ((ha r).pow_left t).eq, ← mul_assoc, hx, zero_mul]
  let ranTwo : Ideal.IsTwoSided (LinearMap.range g) := by
    constructor
    intro x r hx
    obtain ⟨v,rfl⟩ := hx
    refine ⟨v*r,?_⟩
    change v*r*a^t = v*a^t*r
    rw [mul_assoc, ← ((ha r).pow_left t).eq, ← mul_assoc]
  by_cases hk : LinearMap.ker g = ⊥
  · right
    intro x y heq
    apply LinearMap.ker_eq_bot.mp hk
    change x*a^t = y*a^t
    simpa only [t, pow_succ', ← mul_assoc] using congrArg (fun z => z*a^N) heq
  · left
    have hr : LinearMap.range g = ⊥ := by
      by_contra hb
      exact hne (le_antisymm ((le_inf (hmin _ hk) (hmin _ hb)).trans dis.le_bot) bot_le)
    refine ⟨t,?_⟩
    have hx : g 1 ∈ LinearMap.range g := ⟨1,rfl⟩
    rw [hr] at hx
    simpa [g] using hx

private theorem scalar_regularity_characteristic {R : Type*} [Ring R] [Nontrivial R]
    (hreg : ∀ a : ℕ, IsNilpotent (a:R) ∨ Function.Injective (fun x : R => x*(a:R))) :
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ ringChar R = p^e) ∨
    (∀ a : ℕ, 0 < a → Function.Injective (fun x : R => a • x)) := by
  by_cases hc : ringChar R = 0
  · right
    intro a ha
    rcases hreg a with ⟨k, hk⟩ | hinj
    · have hdiv := ringChar.dvd (R := R) (x := a^k) (by rwa [Nat.cast_pow])
      rw [hc, zero_dvd_iff] at hdiv
      exact False.elim ((pow_pos ha k).ne' hdiv)
    · intro x y heq
      apply hinj
      simpa only [nsmul_eq_mul, (Nat.cast_commute a x).eq, (Nat.cast_commute a y).eq] using heq
  · left
    obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd (CharP.ringChar_ne_one (R := R))
    rcases hreg p with ⟨k, hk⟩ | hinj
    · have hdiv := ringChar.dvd (R := R) (x := p^k) (by rwa [Nat.cast_pow])
      obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
      refine ⟨p,e,hp,?_,he⟩
      by_contra! hz
      have he0 : e = 0 := by omega
      exact CharP.ringChar_ne_one (R := R) (by simpa [he0] using he)
    · have hzero : (t:R) = 0 := by
        apply hinj
        change (t:R)*(p:R) = 0*(p:R)
        rw [zero_mul, ← Nat.cast_mul, Nat.mul_comm, ← ht, ringChar.Nat.cast_ringChar]
      have htpos : 0 < t := by
        by_contra! h
        have : t = 0 := by omega
        exact hc (by simpa [this] using ht)
      have hd := Nat.le_of_dvd htpos (ringChar.dvd hzero)
      have hlt : t < ringChar R := by
        rw [ht]
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt htpos
      omega

private theorem prime_kills_minimal_ideal {R : Type*} [Ring R] [Nontrivial R]
    (M : Ideal R) (hmin : ∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → M ≤ I)
    (p e : ℕ) (hchar : ringChar R = p^e) : ∀ x ∈ M, (p:R)*x = 0 := by
  let f := LinearMap.mulRight R (p:R)
  have kerTwo : Ideal.IsTwoSided (LinearMap.ker f) := by
    constructor
    intro x r hx
    change x*(p:R) = 0 at hx
    change x*r*(p:R) = 0
    rw [mul_assoc, ← (Nat.cast_commute p r).eq, ← mul_assoc, hx, zero_mul]
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro hempty
    have hinj := LinearMap.ker_eq_bot.mp hempty
    have hpow (k : ℕ) (hz : (p:R)^k = 0) : (1:R) = 0 := by
      induction k with
      | zero => simpa only [pow_zero] using hz
      | succ k ih =>
        apply ih
        apply hinj
        change (p:R)^k * (p:R) = 0 * (p:R)
        rw [← pow_succ, hz, zero_mul]
    apply one_ne_zero (hpow e ?_)
    rw [← Nat.cast_pow, ← hchar, ringChar.Nat.cast_ringChar]
  intro x hx
  have hk := hmin _ hker hx
  rw [(Nat.cast_commute p x).eq]
  exact hk

private theorem uniquely_divisible_minimal_ideal {R : Type*} [Ring R]
    (M : Ideal R) [M.IsTwoSided] (hne : M ≠ ⊥)
    (hmin : ∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → M ≤ I)
    (a : ℕ) (hinj : Function.Injective (fun x : R => a • x)) :
    ∀ x ∈ M, ∃! y : R, y ∈ M ∧ a • y = x := by
  let f : R →ₗ[R] R := a • LinearMap.id
  have himg : Ideal.IsTwoSided (Submodule.map f M) := by
    constructor
    intro x r hx
    obtain ⟨v,hv,rfl⟩ := hx
    refine ⟨v*r, M.mul_mem_right r hv, ?_⟩
    change a • (v*r) = (a • v)*r
    simp [nsmul_eq_mul, mul_assoc]
  have hneimg : Submodule.map f M ≠ ⊥ := by
    intro hzero
    apply hne
    refine le_antisymm ?_ bot_le
    intro v hv
    have hfv : f v ∈ Submodule.map f M := ⟨v,hv,rfl⟩
    rw [hzero] at hfv
    have hfz : a • v = 0 := hfv
    exact hinj (by simpa using hfz)
  intro x hx
  obtain ⟨v,hv,he⟩ := hmin _ hneimg hx
  refine ⟨v, ⟨hv,he⟩, ?_⟩
  rintro w ⟨_, hw⟩
  exact hinj (hw.trans he.symm)

/-- The positive-characteristic obstruction. The least nonzero two-sided ideal is a
square-zero bimodule of characteristic `p` in a nonsplit extension of characteristic `p^e`. -/
def H1 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M^2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ sectionMap : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (sectionMap q) = q) →
    ∀ p e : ℕ, p.Prime → 0 < e → ringChar S = p^e →
    (∀ x ∈ M, (p:S)*x = 0) → IsNilpotent (Ring.jacobson S)

/-- The characteristic-zero obstruction. The ring is additively torsion-free and
its least nonzero two-sided ideal is uniquely divisible as an additive group. -/
def H2 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M : Ideal S) [M.IsTwoSided], M ≠ ⊥ →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) →
    M^2 = 0 → Ring.jacobson S * M = 0 → M * Ring.jacobson S = 0 →
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) →
    (¬ ∃ sectionMap : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (sectionMap q) = q) →
    (∀ a : ℕ, 0 < a → Function.Injective (fun x : S => a • x)) →
    (∀ a : ℕ, 0 < a → ∀ x ∈ M, ∃! y : S, y ∈ M ∧ a • y = x) →
    IsNilpotent (Ring.jacobson S)

theorem main : H1 → H2 → OMA.R_Jacobson_jacobson_conjecture_R1.H2 := by
  intro posChar zeroChar R _ _ _ _ _
  by_contra hb
  obtain ⟨S,ringS,leftNoeth,rightNoeth,_,bad,quot⟩ :=
    maximal_failing_quotient (fun T _ => Jacobson.JacobsonConjectureFor T) R hb
  letI : Ring S := ringS
  let _ : IsNoetherianRing S := leftNoeth
  let _ : IsRightNoetherianRing S := rightNoeth
  obtain ⟨M,two,nonzero,hM,least⟩ := jac_intersection_monolith bad quot
  let _ : M.IsTwoSided := two
  have nontriv : Nontrivial S := by
    rcases subsingleton_or_nontrivial S with h|h
    · exfalso
      apply nonzero
      refine le_antisymm ?_ bot_le
      intro x _
      exact @Subsingleton.elim S h x 0
    · exact h
  have minimal (I : Ideal S) (ht : I.IsTwoSided) (hn : I ≠ 0) (_ : I ≤ M) : M ≤ I := least I hn
  have below (n : ℕ) : M ≤ (Ring.jacobson S)^n := hM ▸ iInf_le _ n
  have inside : M ≤ Ring.jacobson S := by simpa only [Submodule.pow_one] using below 1
  have leftKill := radical_mul_minimal_eq_zero M nonzero minimal
  have rightKill := minimal_ideal_mul_radical_eq_zero M nonzero least
  have square := minimal_radical_square_zero M nonzero inside minimal
  have nonsplit := quotient_no_ring_section _ M nonzero (below 2) leftKill rightKill
  have reg (a : ℕ) := central_nilpotent_or_injective M nonzero least (a:S) (Nat.cast_commute a)
  have nil : IsNilpotent (Ring.jacobson S) := by
    rcases scalar_regularity_characteristic reg with ⟨p,e,hp,he,hchar⟩ | hinj
    · exact posChar S M nonzero least square leftKill rightKill quot nonsplit p e hp he hchar
        (prime_kills_minimal_ideal M least p e hchar)
    · exact zeroChar S M nonzero least square leftKill rightKill quot nonsplit hinj
        (fun a ha => uniquely_divisible_minimal_ideal M nonzero least a (hinj a ha))
  obtain ⟨k,hk⟩ := nil
  exact nonzero (le_antisymm ((below k).trans hk.le) bot_le)

end OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1
