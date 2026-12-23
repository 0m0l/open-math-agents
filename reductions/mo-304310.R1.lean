import OMAStatements.S_mo_304310

/-! Transmission of finite projections. Credit: @bigdegenenergy.
The invariant case only needs the order on projections: the left projection
lies below p, and a corner coisometry extends by the identity on the difference.
The remaining case has a nonzero off-diagonal component (1 - p) * x * p.
-/

namespace OMA.R_mo_304310_R1

open OMA.S_mo_304310

/- We specify the support q by its right kernel, so no choice of annihilator
projection needs to commute with passage to a subring. The two cases are
formulated on small rings. For the open case we ask for transmission under
the countable Baer condition (annihilators of sequences), not just the full
Baer condition. This strengthening lets us localize at one coisometry. -/

/-- The invariant case needs only the indicated support, not global completeness. -/
def H1 : Prop :=
  ∀ (A : Type) [Ring A] [StarRing A] (p x q : A),
    IsFiniteProjection p → IsStarProjection q →
    (∀ b : A, star (x * p) * b = 0 ↔ q * b = 0) →
    x * p = p * x * p → IsFiniteProjection q

/-- Open remainder: the non-invariant case in small countably Baer star rings. -/
def H2 : Prop :=
  ∀ (A : Type) [Ring A] [StarRing A],
    (∀ s : ℕ → A, ∃ e : A, IsStarProjection e ∧
      ∀ b : A, (∀ n, s n * b = 0) ↔ e * b = b) →
    ∀ p x q : A, IsFiniteProjection p → IsStarProjection q →
      (∀ b : A, star (x * p) * b = 0 ↔ q * b = 0) →
      x * p ≠ p * x * p → IsFiniteProjection q

lemma support_kernel {A : Type*} [Ring A] [StarRing A] (hA : IsBaerStarRing A) (y : A) :
    IsStarProjection (leftProjection hA y) ∧
    ∀ b : A, star y * b = 0 ↔ leftProjection hA y * b = 0 := by
  have he := Classical.choose_spec (hA ({star y} : Set A))
  refine ⟨he.1.one_sub, fun b => ?_⟩
  unfold leftProjection
  rw [sub_mul, one_mul, sub_eq_zero]
  simpa using (he.2 b).trans eq_comm

lemma support_le {A : Type*} [Ring A] [StarRing A] {p y q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hk : ∀ b : A, star y * b = 0 ↔ q * b = 0) (hy : p * y = y) : p * q = q := by
  have hsp : star p = p := (isStarProjection_iff'.mp hp).2
  have hsy := congrArg star hy
  rw [star_mul, hsp] at hsy
  have hz : q * (1 - p) = 0 := (hk _).mp (by rw [mul_sub, mul_one, hsy, sub_self])
  rw [mul_sub, mul_one, sub_eq_zero] at hz
  have h := congrArg star hz.symm
  rw [star_mul, hsp, (isStarProjection_iff'.mp hq).2] at h
  exact h

/-- Finiteness descends along the projection order, even without the Baer condition. -/
lemma finite_below {A : Type*} [Ring A] [StarRing A] {p q : A}
    (hp : IsFiniteProjection p) (hq : IsStarProjection q) (hpq : p * q = q) :
    IsFiniteProjection q := by
  obtain ⟨hpp, hsp⟩ := isStarProjection_iff'.mp hp.1
  obtain ⟨hqq, hsq⟩ := isStarProjection_iff'.mp hq
  have hqp : q * p = q := by
    have h := congrArg star hpq
    rw [star_mul, hsq, hsp] at h
    exact h
  refine ⟨hq, ?_⟩
  rintro a ⟨ha, haa⟩
  have hqa : q * a = a := calc
    q * a = q * (q * a * q) := congrArg (q * ·) ha.symm
    _ = a := by rw [← mul_assoc, ← mul_assoc, hqq, ha]
  have haq : a * q = a := by rw [hqa] at ha; exact ha
  have hpa : p * a = a := calc
    p * a = p * (q * a) := congrArg (p * ·) hqa.symm
    _ = a := by rw [← mul_assoc, hpq, hqa]
  have hap : a * p = a := calc
    a * p = (a * q) * p := congrArg (· * p) haq.symm
    _ = a := by rw [mul_assoc, hqp, haq]
  let d := p - q
  have hsd : star d = d := by unfold d; rw [star_sub, hsp, hsq]
  have hpd : p * d = d := by unfold d; rw [mul_sub, hpp, hpq]
  have hdp : d * p = d := by unfold d; rw [sub_mul, hpp, hqp]
  have hdq : d * q = 0 := by unfold d; rw [sub_mul, hpq, hqq, sub_self]
  have hdd : d * d = d := by
    change d * (p - q) = d
    rw [mul_sub, hdp, hdq, sub_zero]
  have hda : d * a = 0 := by unfold d; rw [sub_mul, hpa, hqa, sub_self]
  have had : a * d = 0 := by unfold d; rw [mul_sub, hap, haq, sub_self]
  have hsad := congrArg star hda
  rw [star_mul, hsd, star_zero] at hsad
  have hdsa := congrArg star had
  rw [star_mul, hsd, star_zero] at hdsa
  have hsum : q + d = p := by unfold d; rw [add_comm, sub_add_cancel]
  have hcorner : p * (a + d) * p = a + d := by
    rw [mul_add, hpa, hpd, add_mul, hap, hdp]
  have hco : (a + d) * star (a + d) = p := by
    rw [star_add, hsd, add_mul, mul_add, mul_add, haa, had, hdsa, hdd, add_zero, zero_add, hsum]
  have hiso := hp.2 (a + d) ⟨hcorner, hco⟩
  rw [star_add, hsd, add_mul, mul_add, mul_add, hsad, hda, hdd, add_zero, zero_add] at hiso
  exact add_right_cancel (hiso.trans hsum.symm)

lemma invariant_case : H1 := by
  intro A _ _ p x q hp hq hk hx
  have hy : p * (x * p) = x * p := by rw [← mul_assoc]; exact hx.symm
  exact finite_below hp hq (support_le hp.1 hq hk hy)

/-- Values of well-founded expression trees form a small set closed under
all of the supplied countably infinitary operations. -/
lemma small_closed {A : Type*} {I J : Type} (v : I → A) (op : J → (ℕ → A) → A) :
    ∃ S : Set A, Small.{0} S ∧ (∀ i, v i ∈ S) ∧
      ∀ j (s : ℕ → A), (∀ n, s n ∈ S) → op j s ∈ S := by
  let ar : I ⊕ J → Type := Sum.elim (fun _ => Empty) (fun _ => ℕ)
  let alg : (Σ i, ar i → A) → A := fun t => by
    rcases t with ⟨i | j, f⟩
    · exact v i
    · exact op j f
  let ev : WType ar → A := WType.elim A alg
  refine ⟨Set.range ev, small_range ev, ?_, ?_⟩
  · intro i
    exact ⟨WType.mk (.inl i) Empty.elim, rfl⟩
  · intro j s hs
    choose t ht using hs
    refine ⟨WType.mk (.inr j) t, ?_⟩
    exact congrArg (op j) (funext ht)

/-- Close the four elements witnessing a potential failure under the ring
operations, star and countable right annihilator projections. -/
lemma small_subring {A : Type*} [Ring A] [StarRing A] (hA : IsBaerStarRing A)
    (p x q a : A) :
    ∃ S : StarSubalgebra ℤ A, Small.{0} S ∧ p ∈ S ∧ x ∈ S ∧ q ∈ S ∧ a ∈ S ∧
      ∀ s : ℕ → A, (∀ n, s n ∈ S) → Classical.choose (hA (Set.range s)) ∈ S := by
  let v : ℤ ⊕ Fin 4 → A := Sum.elim (algebraMap ℤ A) ![p, x, q, a]
  let op : Fin 4 → (ℕ → A) → A :=
    ![fun t => t 0 + t 1, fun t => t 0 * t 1, fun t => star (t 0),
      fun t => Classical.choose (hA (Set.range t))]
  obtain ⟨T, hT, hv, ho⟩ := small_closed v op
  have hz (z : ℤ) : algebraMap ℤ A z ∈ T := hv (.inl z)
  have pair {b c : A} (hb : b ∈ T) (hc : c ∈ T) :
      ∀ n : ℕ, (if n = 0 then b else c) ∈ T := by
    intro n
    split <;> assumption
  let S : StarSubalgebra ℤ A := {
    carrier := T
    zero_mem' := by simpa using hz 0
    one_mem' := by simpa using hz 1
    algebraMap_mem' := hz
    add_mem' := fun hb hc => ho 0 _ (pair hb hc)
    mul_mem' := fun hb hc => ho 1 _ (pair hb hc)
    star_mem' := fun {b} hb => ho 2 (fun _ => b) (fun _ => hb) }
  exact ⟨S, hT, hv (.inr 0), hv (.inr 1), hv (.inr 2), hv (.inr 3), ho 3⟩

lemma reflect_projection {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (f : B →+* A) (hi : Function.Injective f) (hs : ∀ z, f (star z) = star (f z))
    {b : B} (hb : IsStarProjection (f b)) : IsStarProjection b := by
  rw [isStarProjection_iff'] at hb ⊢
  constructor
  · apply hi; rw [map_mul, hb.1]
  · apply hi; rw [hs, hb.2]

lemma reflect_finite {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (f : B →+* A) (hi : Function.Injective f) (hs : ∀ z, f (star z) = star (f z))
    {b : B} (hb : IsFiniteProjection (f b)) : IsFiniteProjection b := by
  refine ⟨reflect_projection f hi hs hb.1, ?_⟩
  rintro a ⟨ha, hc⟩
  apply hi
  rw [map_mul, hs]
  apply hb.2
  constructor
  · simpa only [map_mul] using congrArg f ha
  · simpa only [map_mul, hs] using congrArg f hc

/-- Localize a single coisometry. The embedding need not preserve arbitrary
joins: it suffices to reflect the kernel equations and the corner equations. -/
lemma localize {A : Type*} [Ring A] [StarRing A] (hA : IsBaerStarRing A)
    (h₁ : H1) (h₂ : H2) {p x q : A} (hp : IsFiniteProjection p) (hq : IsStarProjection q)
    (hk : ∀ b : A, star (x * p) * b = 0 ↔ q * b = 0) : IsFiniteProjection q := by
  refine ⟨hq, ?_⟩
  rintro a ⟨ha, hc⟩
  obtain ⟨S, hS, hP, hX, hQ, hC, hcl⟩ := small_subring hA p x q a
  let _ : Small.{0} S := hS
  let B := Shrink.{0} S
  let e : B ≃ S := (equivShrink S).symm
  let _ : Ring B := e.ring
  let _ : StarRing B := e.starRing
  let f : B →+* A := S.toSubalgebra.val.toRingHom.comp e.ringEquiv.toRingHom
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  have hs (z : B) : f (star z) = star (f z) := by
    change ((e (e.symm (star (e z))) : S) : A) = _
    rw [e.apply_symm_apply]
    rfl
  have lift (z : A) (hz : z ∈ S) : ∃ w : B, f w = z := by
    refine ⟨e.symm ⟨z, hz⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
  obtain ⟨P, rfl⟩ := lift p hP
  obtain ⟨X, rfl⟩ := lift x hX
  obtain ⟨Q, rfl⟩ := lift q hQ
  obtain ⟨C, rfl⟩ := lift a hC
  have hb (s : ℕ → B) : ∃ d : B, IsStarProjection d ∧
      ∀ b : B, (∀ n, s n * b = 0) ↔ d * b = b := by
    obtain ⟨d, hd⟩ := lift _ (hcl (f ∘ s) (fun n => (e (s n)).property))
    have hall := Classical.choose_spec (hA (Set.range (f ∘ s)))
    rw [← hd] at hall
    refine ⟨d, reflect_projection f hi hs hall.1, fun b => ?_⟩
    rw [← hi.eq_iff (a := d * b), map_mul, ← hall.2]
    simp only [Set.forall_mem_range, Function.comp_apply, ← map_mul, map_eq_zero_iff f hi]
  have hk' (b : B) : star (X * P) * b = 0 ↔ Q * b = 0 := by
    rw [← hi.eq_iff, ← hi.eq_iff (a := Q * b), map_zero, map_mul, hs, map_mul, map_mul]
    exact hk (f b)
  have hp' := reflect_finite f hi hs hp
  have hq' := reflect_projection f hi hs hq
  have hfin : IsFiniteProjection Q := by
    by_cases hx : X * P = P * X * P
    · exact h₁ B P X Q hp' hq' hk' hx
    · exact h₂ B hb P X Q hp' hq' hk' hx
  have hcorner : Q * C * Q = C := by apply hi; rw [map_mul, map_mul]; exact ha
  have hco : C * star C = Q := by apply hi; rw [map_mul, hs]; exact hc
  simpa only [map_mul, hs] using congrArg f (hfin.2 C ⟨hcorner, hco⟩)

theorem main : H1 → H2 → type_of% @OMA.S_mo_304310.main := by
  intro h₁ h₂ A _ _ hA p hp x
  obtain ⟨hq, hk⟩ := support_kernel hA (x * p)
  exact localize hA h₁ h₂ hp hq hk

end OMA.R_mo_304310_R1
