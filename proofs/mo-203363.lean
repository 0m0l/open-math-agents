import OMAStatements.S_mo_203363
import Mathlib

namespace OMA_H_S
open OMA.S_mo_203363
open scoped OnePoint

lemma unit_eq_one {z : ℂ} {m n : ℕ} (h : Nat.Coprime m n) (a : z ^ m = 1) (b : z ^ n = 1) : z = 1 := by
  have x := orderOf_dvd_of_pow_eq_one a
  have y := orderOf_dvd_of_pow_eq_one b
  have := Nat.dvd_gcd x y
  rw [h.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
  exact this

lemma card_roots (k : ℕ) (hk : 0 < k) : Nat.card (rootsOfUnityCircle k) = k ∧ Finite (rootsOfUnityCircle k) := by
  haveI : NeZero k := ⟨hk.ne'⟩
  have e : rootsOfUnityCircle k ≃ rootsOfUnity k ℂ :=
    { toFun := fun z => ⟨Units.mk0 ((z.1 : Circle) : ℂ) (Circle.coe_ne_zero _), by
        rw [mem_rootsOfUnity]; ext; rw [Units.val_pow_eq_pow_val]; exact z.2⟩
      invFun := fun u => ⟨⟨(u.1 : ℂ), by
          have h : ((u.1 : ℂ)) ^ k = 1 := by
            have := (mem_rootsOfUnity k u.1).1 u.2
            simpa using congrArg Units.val this
          exact mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one h hk.ne')⟩, by
          have := (mem_rootsOfUnity k u.1).1 u.2
          show (u.1 : ℂ) ^ k = 1
          simpa using congrArg Units.val this⟩
      left_inv := fun z => by ext; rfl
      right_inv := fun u => by ext; rfl }
  refine ⟨?_, Finite.of_equiv _ e.symm⟩
  rw [Nat.card_congr e]
  exact Complex.card_rootsOfUnity k

lemma exists_root (k : ℕ) (hk : 0 < k) (c : ℂ) : ∃ z : ℂ, z ^ k = c :=
  IsAlgClosed.exists_pow_nat_eq c hk

lemma circle_of (z : ℂ) (h : ‖z‖ = 1) : ∃ u : Circle, (u : ℂ) = z :=
  ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

lemma norm_eq_of_pow {a b : ℂ} {k : ℕ} (hk : 0 < k) (h : a ^ k = b ^ k) : ‖a‖ = ‖b‖ := by
  have := congrArg norm h
  rw [norm_pow, norm_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk.ne').1 this

-- same invariant implies same orbit
lemma orbit_of_inv (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n) (p q : S3)
    (hp : p.1.1 ≠ 0) (hq : q.1.1 ≠ 0) (h : p.1.2 ^ m / p.1.1 ^ n = q.1.2 ^ m / q.1.1 ^ n) :
    ∃ z : Circle, (z : ℂ) ^ m * q.1.1 = p.1.1 ∧ (z : ℂ) ^ n * q.1.2 = p.1.2 := by
  have hnorm : ‖p.1.1‖ = ‖q.1.1‖ := by
    have key : ∀ a b : S3, a.1.1 ≠ 0 → b.1.1 ≠ 0 →
        ‖a.1.2 ^ m / a.1.1 ^ n‖ = ‖b.1.2 ^ m / b.1.1 ^ n‖ → ‖a.1.1‖ < ‖b.1.1‖ → False := by
      intro a b ha hb e lt
      have a0 : 0 < ‖a.1.1‖ := norm_pos_iff.2 ha
      have b0 : 0 < ‖b.1.1‖ := norm_pos_iff.2 hb
      have h2 : ‖b.1.2‖ ≤ ‖a.1.2‖ := by
        have := a.2; have := b.2
        have : ‖b.1.2‖ ^ 2 ≤ ‖a.1.2‖ ^ 2 := by nlinarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
      rw [norm_div, norm_div, norm_pow, norm_pow, norm_pow, norm_pow,
        div_eq_div_iff (by positivity) (by positivity)] at e
      have l1 : ‖a.1.1‖ ^ n < ‖b.1.1‖ ^ n := pow_lt_pow_left₀ lt a0.le hn.ne'
      have l2 : ‖b.1.2‖ ^ m ≤ ‖a.1.2‖ ^ m := pow_le_pow_left₀ (norm_nonneg _) h2 _
      have a2 : 0 < ‖a.1.2‖ := by
        rcases (norm_nonneg a.1.2).lt_or_eq with h | h
        · exact h
        · exfalso
          have : ‖b.1.2‖ = 0 := le_antisymm (h ▸ h2) (norm_nonneg _)
          have := a.2; have := b.2
          nlinarith
      have : ‖b.1.2‖ ^ m * ‖a.1.1‖ ^ n < ‖a.1.2‖ ^ m * ‖b.1.1‖ ^ n :=
        mul_lt_mul' l2 l1 (by positivity) (by positivity)
      linarith
    have e := congrArg norm h
    rcases lt_trichotomy ‖p.1.1‖ ‖q.1.1‖ with l | l | l
    · exact (key p q hp hq e l).elim
    · exact l
    · exact (key q p hq hp e.symm l).elim
  obtain ⟨a, ha⟩ := exists_root m hm (p.1.1 / q.1.1)
  have han : ‖a‖ = 1 := by
    have : ‖a‖ ^ m = 1 ^ m := by
      rw [← norm_pow, ha, norm_div, hnorm, div_self (norm_ne_zero_iff.2 hq), one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').1 this
  have a0 : a ≠ 0 := by rintro rfl; simp at han
  have hpa : p.1.1 = a ^ m * q.1.1 := by rw [ha, div_mul_cancel₀ _ hq]
  have h2 : p.1.2 ^ m = (a ^ n * q.1.2) ^ m := by
    rw [hpa, div_eq_div_iff (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ a0) hq)) (pow_ne_zero _ hq)] at h
    apply mul_right_cancel₀ (pow_ne_zero n hq)
    rw [h, mul_pow, mul_pow]
    ring
  -- adjust by an m-th root of unity
  obtain ⟨w, wm, wn⟩ : ∃ w : ℂ, w ^ m = 1 ∧ w ^ n * (a ^ n * q.1.2) = p.1.2 := by
    by_cases h0 : a ^ n * q.1.2 = 0
    · rw [h0, zero_pow hm.ne'] at h2
      exact ⟨1, one_pow _, by rw [h0, mul_zero, eq_zero_of_pow_eq_zero h2]⟩
    · haveI : NeZero m := ⟨hm.ne'⟩
      have hr : (p.1.2 / (a ^ n * q.1.2)) ^ m = 1 := by
        rw [div_pow, h2, div_self (pow_ne_zero _ h0)]
      obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm.ne'⟩
      have hζn : IsPrimitiveRoot (ζ ^ n) m := hζ.pow_of_coprime n hc.symm
      obtain ⟨i, _, hi⟩ := hζn.eq_pow_of_pow_eq_one hr
      refine ⟨ζ ^ i, ?_, ?_⟩
      · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      · rw [← pow_mul, mul_comm i n, pow_mul, hi, div_mul_cancel₀ _ h0]
  have wnorm : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one wm hm.ne'
  obtain ⟨z, hz⟩ := circle_of (w * a) (by rw [norm_mul, wnorm, han, one_mul])
  refine ⟨z, ?_, ?_⟩
  · rw [hz, mul_pow, wm, one_mul, hpa]
  · rw [hz, mul_pow, mul_assoc, wn]

lemma surj (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (c : ℂ) :
    ∃ p : S3, p.1.1 ≠ 0 ∧ p.1.2 ^ m / p.1.1 ^ n = c := by
  -- find t in (0,1] with (1 - t^2)^m = |c|^2 t^(2n)
  have : ∃ t ∈ Set.Ioc (0:ℝ) 1, ‖c‖ ^ 2 * (t ^ 2) ^ n = (1 - t ^ 2) ^ m := by
    have hcont : ContinuousOn (fun t : ℝ => ‖c‖ ^ 2 * (t ^ 2) ^ n - (1 - t ^ 2) ^ m) (Set.Icc 0 1) := by
      fun_prop
    have := intermediate_value_Icc zero_le_one hcont
    have h0 : (0:ℝ) ∈ Set.Icc ((fun t : ℝ => ‖c‖ ^ 2 * (t ^ 2) ^ n - (1 - t ^ 2) ^ m) 0)
        ((fun t : ℝ => ‖c‖ ^ 2 * (t ^ 2) ^ n - (1 - t ^ 2) ^ m) 1) := by
      constructor
      · simp [zero_pow hn.ne']
      · simp [zero_pow hm.ne']
    obtain ⟨t, ht, e⟩ := this h0
    refine ⟨t, ⟨?_, ht.2⟩, by simpa [sub_eq_zero] using e⟩
    rcases ht.1.lt_or_eq with h | h
    · exact h
    · subst h; simp [zero_pow hn.ne'] at e
  obtain ⟨t, ⟨t0, t1⟩, e⟩ := this
  obtain ⟨b, hb⟩ := exists_root m hm (c * (t:ℂ) ^ n)
  have hbn : ‖b‖ ^ 2 = 1 - t ^ 2 := by
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
    apply (pow_left_inj₀ (by positivity) h1 hm.ne').1
    rw [← e, ← pow_mul, mul_comm 2 m, pow_mul, ← norm_pow, hb, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg t0.le, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  refine ⟨⟨((t:ℂ), b), ?_⟩, ?_, ?_⟩
  · simp only [Complex.norm_real, Real.norm_of_nonneg t0.le, hbn]; ring
  · exact Complex.ofReal_ne_zero.2 t0.ne'
  · show b ^ m / (t:ℂ) ^ n = c
    rw [hb, mul_div_cancel_right₀]
    exact pow_ne_zero _ (by exact_mod_cast t0.ne')

instance : CompactSpace S3 := by
  apply isCompact_iff_compactSpace.1
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · apply (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset
    intro p hp
    have hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    constructor <;> nlinarith [norm_nonneg p.1, norm_nonneg p.2]

end OMA_H_S

open OMA.S_mo_203363 OMA_H_S in
open scoped OnePoint in
theorem OMA.solution : type_of% @OMA.S_mo_203363.main := by
  intro m n hm hn hc
  letI : MulAction Circle S3 := weightedAction m n
  letI : MulAction (rootsOfUnityCircle m) UnitDisk := diskAction m n
  letI : MulAction (rootsOfUnityCircle n) UnitDisk := diskAction n m
  have sm1 : ∀ (z : Circle) (p : S3), (z • p).1.1 = (z:ℂ)^m * p.1.1 := fun _ _ => rfl
  have sm2 : ∀ (z : Circle) (p : S3), (z • p).1.2 = (z:ℂ)^n * p.1.2 := fun _ _ => rfl
  have cs : ContinuousSMul Circle S3 := by
    constructor
    apply Continuous.subtype_mk
    change Continuous fun x : Circle × S3 => ((x.1 : ℂ) ^ m * x.2.1.1, (x.1 : ℂ) ^ n * x.2.1.2)
    fun_prop
  have dcs : ∀ r k : ℕ, 0 < r → letI := diskAction r k; ContinuousSMul (rootsOfUnityCircle r) UnitDisk := by
    intro r k _
    letI := diskAction r k
    constructor
    apply Continuous.subtype_mk
    change Continuous fun x : rootsOfUnityCircle r × UnitDisk => (((x.1 : Circle) : ℂ) ^ k * x.2.1)
    fun_prop
  have stab : ∀ (z : Circle) (p : S3), z ∈ MulAction.stabilizer Circle p ↔
      (z:ℂ)^m * p.1.1 = p.1.1 ∧ (z:ℂ)^n * p.1.2 = p.1.2 := by
    intro z p
    rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, Prod.ext_iff]
    rfl
  have mem : ∀ (k : ℕ) (z : Circle), z ∈ rootsOfUnityCircle k ↔ (z:ℂ)^k = 1 := fun _ _ => Iff.rfl
  have ne1 : ∀ p : S3, p.1.2 = 0 → p.1.1 ≠ 0 := by
    intro p h h'; have := p.2; rw [h, h'] at this; simp at this
  have s1 : ∀ p : S3, p.1.2 = 0 → MulAction.stabilizer Circle p = rootsOfUnityCircle m := by
    intro p h
    ext z
    rw [stab, mem, h, mul_zero, mul_left_eq_self₀]
    simp [ne1 p h]
  have s2 : ∀ p : S3, p.1.1 = 0 → MulAction.stabilizer Circle p = rootsOfUnityCircle n := by
    intro p h
    have h2 : p.1.2 ≠ 0 := fun h' => ne1 p h' h
    ext z
    rw [stab, mem, h, mul_zero, mul_left_eq_self₀]
    simp [h2]
  have s0 : ∀ p : S3, p.1.1 ≠ 0 → p.1.2 ≠ 0 → MulAction.stabilizer Circle p = ⊥ := by
    intro p h1 h2
    rw [eq_bot_iff]
    intro z hz
    rw [stab, mul_left_eq_self₀, mul_left_eq_self₀] at hz
    rw [Subgroup.mem_bot]
    apply Circle.ext
    rw [Circle.coe_one]
    exact unit_eq_one hc (hz.1.resolve_right h1) (hz.2.resolve_right h2)
  have disk : ∀ (r k : ℕ), 0 < r → Nat.Coprime r k →
      letI := diskAction r k
      ∀ ζ : rootsOfUnityCircle r, (∀ z : UnitDisk, ζ • z = z) → ζ = 1 := by
    intro r k hr hrk
    letI := diskAction r k
    intro ζ h
    have := congrArg Subtype.val (h ⟨1/2, by norm_num⟩)
    change ((ζ.1 : Circle) : ℂ)^k * (1/2) = 1/2 at this
    rw [mul_left_eq_self₀] at this
    have hk := this.resolve_right (by norm_num)
    apply Subtype.ext
    apply Circle.ext
    simpa using unit_eq_one hrk ζ.2 hk
  -- quotient map
  let f : S3 → OnePoint ℂ := fun p =>
    if p.1.1 = 0 then ∞ else ((p.1.2 ^ m / p.1.1 ^ n : ℂ) : OnePoint ℂ)
  have finv : ∀ (z : Circle) (p : S3), f (z • p) = f p := by
    intro z p
    have z0 : (z:ℂ) ≠ 0 := Circle.coe_ne_zero z
    simp only [f, sm1, sm2, mul_eq_zero, pow_eq_zero_iff hm.ne', z0, false_or]
    split
    · rfl
    · congr 1
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n m,
        mul_div_mul_left _ _ (pow_ne_zero _ z0)]
  have fcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h : p.1.1 = 0
    · have h2 : p.1.2 ≠ 0 := fun h' => ne1 p h' h
      have : ContinuousAt f p := by
        rw [ContinuousAt, show f p = ∞ by simp [f, h]]
        rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
        intro K hK
        obtain ⟨R, hR⟩ := hK.2.isBounded.subset_closedBall 0
        have p2 : ‖p.1.2‖ = 1 := by
          have := p.2
          rw [h, norm_zero] at this
          nlinarith [norm_nonneg p.1.2]
        have ev : ∀ᶠ q : S3 in nhds p, R * ‖q.1.1‖ ^ n < ‖q.1.2‖ ^ m := by
          apply (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
          show R * ‖p.1.1‖ ^ n < ‖p.1.2‖ ^ m
          simp [h, p2, zero_pow hn.ne']
        filter_upwards [ev] with q hq
        by_cases hq1 : q.1.1 = 0
        · right; simp [f, hq1]
        · left
          refine ⟨q.1.2 ^ m / q.1.1 ^ n, fun hmem => ?_, by simp [f, hq1]⟩
          have := hR hmem
          rw [mem_closedBall_zero_iff, norm_div, norm_pow, norm_pow,
            div_le_iff₀ (pow_pos (norm_pos_iff.2 hq1) _)] at this
          linarith
      exact this
    · have e : f =ᶠ[nhds p] fun q => ((q.1.2 ^ m / q.1.1 ^ n : ℂ) : OnePoint ℂ) := by
        have : ∀ᶠ q : S3 in nhds p, q.1.1 ≠ 0 :=
          (continuous_fst.comp continuous_subtype_val).continuousAt.eventually_ne h
        filter_upwards [this] with q hq
        simp [f, hq]
      refine ContinuousAt.congr ?_ e.symm
      refine OnePoint.continuous_coe.continuousAt.comp ?_
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ h)
  let fb : Quotient (MulAction.orbitRel Circle S3) → OnePoint ℂ :=
    Quotient.lift f (fun a b (hab : (MulAction.orbitRel Circle S3).r a b) => by
      obtain ⟨z, rfl⟩ := hab
      exact finv z b)
  have fbc : Continuous fb := fcont.quotient_lift _
  have rel : ∀ p q : S3, (∃ z : Circle, z • q = p) →
      (Quotient.mk _ p : Quotient (MulAction.orbitRel Circle S3)) = Quotient.mk _ q :=
    fun p q h => Quotient.sound h
  have act : ∀ (z : Circle) (p q : S3), (z:ℂ)^m * q.1.1 = p.1.1 → (z:ℂ)^n * q.1.2 = p.1.2 → z • q = p :=
    fun z p q a b => Subtype.ext (Prod.ext a b)
  have inj : Function.Injective fb := by
    intro x y
    induction x using Quotient.inductionOn with | _ p => ?_
    induction y using Quotient.inductionOn with | _ q => ?_
    intro h
    change f p = f q at h
    apply rel
    by_cases hp : p.1.1 = 0
    · by_cases hq : q.1.1 = 0
      · have nm : ∀ a : S3, a.1.1 = 0 → ‖a.1.2‖ = 1 := by
          intro a ha
          have := a.2
          rw [ha, norm_zero] at this
          nlinarith [norm_nonneg a.1.2]
        have q0 : q.1.2 ≠ 0 := by
          rw [← norm_ne_zero_iff, nm q hq]; norm_num
        obtain ⟨a, ha⟩ := exists_root n hn (p.1.2 / q.1.2)
        have an : ‖a‖ = 1 := by
          have : ‖a‖ ^ n = 1 ^ n := by rw [← norm_pow, ha, norm_div, nm p hp, nm q hq, div_one, one_pow]
          exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').1 this
        obtain ⟨z, hz⟩ := circle_of a an
        refine ⟨z, act _ _ _ (by rw [hp, hq, mul_zero]) ?_⟩
        rw [hz, ha, div_mul_cancel₀ _ q0]
      · simp [f, hp, hq] at h
    · by_cases hq : q.1.1 = 0
      · simp [f, hp, hq] at h
      · simp only [f, hp, hq, if_false, OnePoint.coe_eq_coe] at h
        obtain ⟨z, a, b⟩ := orbit_of_inv m n hm hn hc p q hp hq h
        exact ⟨z, act _ _ _ a b⟩
  have sur : Function.Surjective fb := by
    intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨Quotient.mk _ ⟨(0, 1), by simp⟩, by change f _ = _; simp [f]⟩
    | coe c =>
      obtain ⟨p, hp, e⟩ := surj m n hm hn c
      exact ⟨Quotient.mk _ p, by change f _ = _; simp [f, hp, e]⟩
  let π : Quotient (MulAction.orbitRel Circle S3) ≃ₜ OnePoint ℂ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fb ⟨inj, sur⟩) fbc
  have hπ : ∀ p : S3, π (Quotient.mk _ p) = f p := fun _ => rfl
  haveI : T2Space (Quotient (MulAction.orbitRel Circle S3)) := π.symm.t2Space
  have chart : ∀ (r k : ℕ) (V : Set (Quotient (MulAction.orbitRel Circle S3)))
      (h : ℂ → Quotient (MulAction.orbitRel Circle S3)), ContinuousOn h (Metric.closedBall 0 1) →
      (∀ w : ℂ, ‖w‖ ≤ 1 → (h w ∈ V ↔ ‖w‖ < 1)) →
      (∀ q ∈ V, ∃ w : ℂ, ‖w‖ < 1 ∧ h w = q) →
      letI := diskAction r k
      (∀ w w' : UnitDisk, h w.1 = h w'.1 ↔ ∃ ζ : rootsOfUnityCircle r, ζ • w' = w) →
      ∃ φ : Quotient (MulAction.orbitRel (rootsOfUnityCircle r) UnitDisk) ≃ₜ V,
        ∀ w : UnitDisk, (φ (Quotient.mk _ w)).1 = h w.1 := by
    intro r k V h hcont hV hsur
    letI := diskAction r k
    intro hinj
    have mV : ∀ w : UnitDisk, h w.1 ∈ V := fun w => (hV _ w.2.le).2 w.2
    let g : Quotient (MulAction.orbitRel (rootsOfUnityCircle r) UnitDisk) → V :=
      Quotient.lift (fun w => ⟨h w.1, mV w⟩) (fun a b hab => Subtype.ext ((hinj a b).2 hab))
    have gc : Continuous g := by
      refine Continuous.quotient_lift (Continuous.subtype_mk ?_ _) _
      exact hcont.comp_continuous continuous_subtype_val
        (fun w => mem_closedBall_zero_iff.2 w.2.le)
    have gi : Function.Injective g := by
      intro x y
      induction x using Quotient.inductionOn with | _ a => ?_
      induction y using Quotient.inductionOn with | _ b => ?_
      intro e
      exact Quotient.sound ((hinj a b).1 (congrArg Subtype.val e))
    have gs : Function.Surjective g := by
      intro q
      obtain ⟨w, hw, e⟩ := hsur q.1 q.2
      exact ⟨Quotient.mk _ ⟨w, hw⟩, Subtype.ext e⟩
    have gcl : IsClosedMap g := by
      intro C hC
      let C' : Set ℂ := Subtype.val '' ((Quotient.mk _) ⁻¹' C : Set UnitDisk)
      have sub : closure C' ⊆ Metric.closedBall 0 1 := by
        apply closure_minimal _ Metric.isClosed_closedBall
        rintro _ ⟨w, _, rfl⟩
        exact mem_closedBall_zero_iff.2 w.2.le
      have K : IsCompact (closure C') :=
        (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure sub
      have T : IsClosed (h '' closure C') := (K.image_of_continuousOn (hcont.mono sub)).isClosed
      have : g '' C = Subtype.val ⁻¹' (h '' closure C') := by
        ext q
        constructor
        · rintro ⟨x, hx, rfl⟩
          induction x using Quotient.inductionOn with | _ a => ?_
          exact ⟨a.1, subset_closure ⟨a, hx, rfl⟩, rfl⟩
        · rintro ⟨w, hw, e⟩
          have w1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 (sub hw)
          have w2 : ‖w‖ < 1 := (hV w w1).1 (e ▸ q.2)
          have hC' : IsClosed ((Quotient.mk _) ⁻¹' C : Set UnitDisk) := hC.preimage continuous_quotient_mk'
          have : (⟨w, w2⟩ : UnitDisk) ∈ closure ((Quotient.mk _) ⁻¹' C : Set UnitDisk) :=
            closure_subtype.2 hw
          rw [hC'.closure_eq] at this
          exact ⟨_, this, Subtype.ext e⟩
      rw [this]
      exact T.preimage continuous_subtype_val
    exact ⟨(Equiv.ofBijective g ⟨gi, gs⟩).toHomeomorphOfContinuousClosed gc gcl, fun w => rfl⟩
  have sq : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖((Real.sqrt (1 - ‖w‖^2) : ℝ) : ℂ)‖^2 = 1 - ‖w‖^2 := by
    intro w hw
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    nlinarith [norm_nonneg w]
  have sq0 : ∀ w : ℂ, ‖w‖ ≤ 1 → (((Real.sqrt (1 - ‖w‖^2) : ℝ) : ℂ) ≠ 0 ↔ ‖w‖ < 1) := by
    intro w hw
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by nlinarith [norm_nonneg w])]
    constructor
    · intro h
      rcases hw.lt_or_eq with l | l
      · exact l
      · exact (h (by rw [l]; norm_num)).elim
    · intro h e
      nlinarith [norm_nonneg w]
  -- real positive representative
  have rep : ∀ (k : ℕ), 0 < k → ∀ a : ℂ, a ≠ 0 → ∃ z : Circle, (z:ℂ)^k * a = ((‖a‖ : ℝ) : ℂ) := by
    intro k hk a ha
    obtain ⟨u, hu⟩ := exists_root k hk (((‖a‖ : ℝ) : ℂ) / a)
    have un : ‖u‖ = 1 := by
      have : ‖u‖ ^ k = 1 ^ k := by
        rw [← norm_pow, hu, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 ha), one_pow]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').1 this
    obtain ⟨z, hz⟩ := circle_of u un
    exact ⟨z, by rw [hz, hu, div_mul_cancel₀ _ ha]⟩
  have rt : ∀ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 → Real.sqrt (1 - ‖b‖^2) = ‖a‖ := by
    intro a b h
    rw [← h, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _)]
  let e1 : S3 := ⟨(1, 0), by simp⟩
  let e2 : S3 := ⟨(0, 1), by simp⟩
  let h1 : ℂ → S3 := fun w => if hw : ‖w‖ ≤ 1 then
    ⟨(((Real.sqrt (1 - ‖w‖^2) : ℝ) : ℂ), w), by show _ + ‖w‖^2 = 1; rw [sq w hw]; ring⟩ else e1
  let h2 : ℂ → S3 := fun w => if hw : ‖w‖ ≤ 1 then
    ⟨(w, ((Real.sqrt (1 - ‖w‖^2) : ℝ) : ℂ)), by show ‖w‖^2 + _ = 1; rw [sq w hw]; ring⟩ else e1
  have c1 : ContinuousOn h1 (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    have : (Metric.closedBall (0:ℂ) 1).restrict h1 = fun w => ⟨(((Real.sqrt (1 - ‖w.1‖^2) : ℝ) : ℂ), w.1), by
        show _ + ‖w.1‖^2 = 1; rw [sq w.1 (mem_closedBall_zero_iff.1 w.2)]; ring⟩ := by
      funext w
      exact dif_pos (mem_closedBall_zero_iff.1 w.2)
    refine (congrArg Continuous this).mpr ?_
    exact Continuous.subtype_mk (by fun_prop) _
  have c2 : ContinuousOn h2 (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    have : (Metric.closedBall (0:ℂ) 1).restrict h2 = fun w => ⟨(w.1, ((Real.sqrt (1 - ‖w.1‖^2) : ℝ) : ℂ)), by
        show ‖w.1‖^2 + _ = 1; rw [sq w.1 (mem_closedBall_zero_iff.1 w.2)]; ring⟩ := by
      funext w
      exact dif_pos (mem_closedBall_zero_iff.1 w.2)
    refine (congrArg Continuous this).mpr ?_
    exact Continuous.subtype_mk (by fun_prop) _
  have v11 : ∀ w : ℂ, ‖w‖ ≤ 1 → (h1 w).1.1 = ((Real.sqrt (1 - ‖w‖^2) : ℝ) : ℂ) ∧ (h1 w).1.2 = w := by
    intro w hw; simp only [h1, dif_pos hw, and_self]
  have v22 : ∀ w : ℂ, ‖w‖ ≤ 1 → (h2 w).1.1 = w ∧ (h2 w).1.2 = ((Real.sqrt (1 - ‖w‖^2) : ℝ) : ℂ) := by
    intro w hw; simp only [h2, dif_pos hw, and_self]
  have ninf : ∀ p : S3, f p ≠ ∞ ↔ p.1.1 ≠ 0 := by
    intro p
    by_cases h : p.1.1 = 0 <;> simp [f, h]
  have nz : ∀ p : S3, f p ≠ ((0:ℂ) : OnePoint ℂ) ↔ p.1.2 ≠ 0 := by
    intro p
    by_cases h : p.1.1 = 0
    · have : p.1.2 ≠ 0 := fun h' => ne1 p h' h
      simp [f, h, this]
    · simp [f, h, OnePoint.coe_eq_coe, hm.ne']
  have ch1 := chart m n {q | π q ≠ ∞} (fun w => Quotient.mk _ (h1 w))
    (continuous_quotient_mk'.comp_continuousOn c1)
    (fun w hw => by
      show f (h1 w) ≠ ∞ ↔ _
      rw [ninf, (v11 w hw).1]; exact sq0 w hw)
    (fun q => by
      induction q using Quotient.inductionOn with | _ p => ?_
      intro hp
      replace hp : p.1.1 ≠ 0 := (ninf p).1 hp
      obtain ⟨z, hz⟩ := rep m hm p.1.1 hp
      have nw : ‖(z • p).1.2‖ = ‖p.1.2‖ := by rw [sm2, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
      have lt : ‖(z • p).1.2‖ < 1 := by
        rw [nw]
        have := p.2
        have := pow_pos (norm_pos_iff.2 hp) 2
        nlinarith [norm_nonneg p.1.2]
      refine ⟨_, lt, rel _ _ ⟨z, act _ _ _ ?_ ?_⟩⟩
      · rw [(v11 _ lt.le).1, nw, rt _ _ p.2, hz]
      · rw [(v11 _ lt.le).2, sm2])
    (by
      intro w w'
      have a := v11 w.1 w.2.le
      have b := v11 w'.1 w'.2.le
      constructor
      · intro e
        obtain ⟨z, hz⟩ := Quotient.exact e
        have x := congrArg (fun p : S3 => p.1.1) hz
        have y := congrArg (fun p : S3 => p.1.2) hz
        simp only [sm1, sm2, a.1, a.2, b.1, b.2] at x y
        have s' := (sq0 w'.1 w'.2.le).2 w'.2
        have nn : ‖w'.1‖ = ‖w.1‖ := by
          rw [← y, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
        rw [← nn, mul_left_eq_self₀] at x
        exact ⟨⟨z, x.resolve_right s'⟩, Subtype.ext y⟩
      · rintro ⟨ζ, rfl⟩
        refine rel _ _ ⟨ζ.1, act _ _ _ ?_ ?_⟩
        · have nn : ‖(ζ • w').1‖ = ‖w'.1‖ := by
            change ‖((ζ.1 : Circle) : ℂ)^n * w'.1‖ = _
            rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
          rw [a.1, b.1, nn, show ((ζ.1 : Circle) : ℂ)^m = 1 from ζ.2, one_mul]
        · rw [a.2, b.2]; rfl)
  have ch2 := chart n m {q | π q ≠ ((0:ℂ) : OnePoint ℂ)} (fun w => Quotient.mk _ (h2 w))
    (continuous_quotient_mk'.comp_continuousOn c2)
    (fun w hw => by
      show f (h2 w) ≠ ((0:ℂ) : OnePoint ℂ) ↔ _
      rw [nz, (v22 w hw).2]; exact sq0 w hw)
    (fun q => by
      induction q using Quotient.inductionOn with | _ p => ?_
      intro hp
      replace hp : p.1.2 ≠ 0 := (nz p).1 hp
      obtain ⟨z, hz⟩ := rep n hn p.1.2 hp
      have nw : ‖(z • p).1.1‖ = ‖p.1.1‖ := by rw [sm1, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
      have lt : ‖(z • p).1.1‖ < 1 := by
        rw [nw]
        have := p.2
        have := pow_pos (norm_pos_iff.2 hp) 2
        nlinarith [norm_nonneg p.1.1]
      refine ⟨_, lt, rel _ _ ⟨z, act _ _ _ ?_ ?_⟩⟩
      · rw [(v22 _ lt.le).1, sm1]
      · rw [(v22 _ lt.le).2, nw, rt _ _ (by rw [add_comm]; exact p.2), hz])
    (by
      intro w w'
      have a := v22 w.1 w.2.le
      have b := v22 w'.1 w'.2.le
      constructor
      · intro e
        obtain ⟨z, hz⟩ := Quotient.exact e
        have x := congrArg (fun p : S3 => p.1.1) hz
        have y := congrArg (fun p : S3 => p.1.2) hz
        simp only [sm1, sm2, a.1, a.2, b.1, b.2] at x y
        have s' := (sq0 w'.1 w'.2.le).2 w'.2
        have nn : ‖w'.1‖ = ‖w.1‖ := by
          rw [← x, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
        rw [← nn, mul_left_eq_self₀] at y
        exact ⟨⟨z, y.resolve_right s'⟩, Subtype.ext x⟩
      · rintro ⟨ζ, rfl⟩
        refine rel _ _ ⟨ζ.1, act _ _ _ ?_ ?_⟩
        · rw [a.1, b.1]; rfl
        · have nn : ‖(ζ • w').1‖ = ‖w'.1‖ := by
            change ‖((ζ.1 : Circle) : ℂ)^m * w'.1‖ = _
            rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
          rw [a.2, b.2, nn, show ((ζ.1 : Circle) : ℂ)^n = 1 from ζ.2, one_mul])
  obtain ⟨φ1, hφ1⟩ := ch1
  obtain ⟨φ2, hφ2⟩ := ch2
  refine ⟨cs, ?_, ?_, s0, fun p h => ⟨s1 p h, by rw [s1 p h]; exact (card_roots m hm).1⟩,
    fun p h => ⟨s2 p h, by rw [s2 p h]; exact (card_roots n hn).1⟩, dcs m n hm, dcs n m hn,
    disk m n hm hc, disk n m hn hc.symm, ⟨π, hπ, ⟨φ1, ?_⟩, ⟨φ2, ?_⟩⟩, ?_⟩
  · intro z h
    have a := congrArg (fun p : S3 => p.1.1) (h e1)
    have b := congrArg (fun p : S3 => p.1.2) (h e2)
    simp only [sm1, sm2, e1, e2, mul_one] at a b
    apply Circle.ext
    rw [Circle.coe_one]
    exact unit_eq_one hc a b
  · intro p
    by_cases a : p.1.1 = 0
    · rw [s2 p a]; exact (card_roots n hn).2
    by_cases b : p.1.2 = 0
    · rw [s1 p b]; exact (card_roots m hm).2
    rw [s0 p a b]; infer_instance
  · rw [hφ1]
    congr 1
    apply Subtype.ext
    have := v11 0 (by simp)
    exact Prod.ext (by rw [this.1]; simp) this.2
  · rw [hφ2]
    congr 1
    apply Subtype.ext
    have := v22 0 (by simp)
    exact Prod.ext this.1 (by rw [this.2]; simp)
  · intro hne
    refine ⟨fun e => hne ?_⟩
    have := Nat.card_congr e.toEquiv
    rw [s1 _ rfl, s2 _ rfl, (card_roots m hm).1, (card_roots n hn).1] at this
    exact this
