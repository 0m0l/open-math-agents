import OMAStatements.S_mo_87155
import Mathlib
-- Credit: @pankajarm

open Polynomial Filter

namespace OMA.X290W1

open OMA.S_mo_87155

lemma axis_surj : Function.Surjective axis := by
  intro f
  refine ⟨⟨(f, fun _ => f.eval 0), ?_⟩, rfl⟩
  show ∀ᶠ n in atTop, f.eval 0 = f.eval 0
  simp

lemma mem_y (r : R) : r ∈ y.asIdeal ↔ (r.val.1).eval 0 = 0 := Iff.rfl

noncomputable def evn (n : ℕ) : R →+* ℚ where
  toFun r := r.val.2 n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def qn (n : ℕ) : PrimeSpectrum R := ⟨RingHom.ker (evn n), RingHom.ker_isPrime _⟩

noncomputable def en (n : ℕ) : R := ⟨(0, Pi.single n 1), by
  show ∀ᶠ m in atTop, (Pi.single n (1 : ℚ) : ℕ → ℚ) m = (0 : ℚ[X]).eval 0
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne']⟩

lemma v_mem_y : v ∈ y.asIdeal := by
  show (X : ℚ[X]).eval 0 = 0
  simp

lemma v_not_ker : v ∉ RingHom.ker axis := by
  intro h
  have : (X : ℚ[X]) = 0 := h
  exact X_ne_zero this

lemma ker_le_y : RingHom.ker axis ≤ y.asIdeal := by
  intro r hr
  have : r.val.1 = 0 := hr
  show (r.val.1).eval 0 = 0
  rw [this]; simp

noncomputable def P0 : PrimeSpectrum R := ⟨RingHom.ker axis, RingHom.ker_isPrime _⟩

lemma P0_lt : P0 < y := by
  refine lt_of_le_of_ne ker_le_y ?_
  intro h
  apply v_not_ker
  have h' : RingHom.ker axis = y.asIdeal := congrArg PrimeSpectrum.asIdeal h
  rw [h']; exact v_mem_y

lemma ker_le_of_le (p : PrimeSpectrum R) (hp : p ≤ y) : RingHom.ker axis ≤ p.asIdeal := by
  intro r hr
  have h1 : r.val.1 = 0 := hr
  have h2 := r.property
  change ∀ᶠ n in atTop, r.val.2 n = r.val.1.eval 0 at h2
  rw [h1] at h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  let u : R := ⟨(1, fun n => if N ≤ n then 1 else 0), by
    show ∀ᶠ n in atTop, (if N ≤ n then (1:ℚ) else 0) = (1 : ℚ[X]).eval 0
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [hn]⟩
  have hu : u ∉ p.asIdeal := by
    intro h
    have := hp h
    rw [mem_y] at this
    simp [u] at this
  have hur : u * r = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · show 1 * r.val.1 = 0
      rw [h1]; simp
    · funext n
      show (if N ≤ n then (1:ℚ) else 0) * r.val.2 n = 0
      by_cases hn : N ≤ n
      · simp [hN n hn]
      · simp [hn]
  have : u * r ∈ p.asIdeal := by rw [hur]; exact p.asIdeal.zero_mem
  exact (p.isPrime.mem_or_mem this).resolve_left hu

lemma eq_P0 (p : PrimeSpectrum R) (hp : p < y) : p = P0 := by
  have hle : p ≤ y := hp.le
  have hk := ker_le_of_le p hle
  have hpr : (p.asIdeal.map axis).IsPrime := Ideal.map_isPrime_of_surjective axis_surj hk
  have hcm : (p.asIdeal.map axis).comap axis = p.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ axis_surj]
    refine le_antisymm (sup_le le_rfl ?_) le_sup_left
    intro r hr
    exact hk hr
  have hcy : (y.asIdeal.map axis).comap axis = y.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ axis_surj]
    refine le_antisymm (sup_le le_rfl ?_) le_sup_left
    intro r hr
    exact ker_le_y hr
  by_cases hb : p.asIdeal.map axis = ⊥
  · apply PrimeSpectrum.ext
    rw [← hcm, hb]
    rfl
  · exfalso
    have hmax : (p.asIdeal.map axis).IsMaximal := hpr.isMaximal hb
    have hle2 : p.asIdeal.map axis ≤ y.asIdeal.map axis := Ideal.map_mono hle
    have hyne : y.asIdeal.map axis ≠ ⊤ := by
      intro h
      have : (y.asIdeal.map axis).comap axis = ⊤ := by rw [h]; rfl
      rw [hcy] at this
      exact y.isPrime.ne_top this
    have heq := hmax.eq_of_le hyne hle2
    apply hp.ne
    apply PrimeSpectrum.ext
    rw [← hcm, ← hcy, heq]

lemma p_ne_top (p : PrimeSpectrum R) : (1 : R) ∉ p.asIdeal :=
  fun h => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

lemma closed_eq (p : ClosedPart) (h : p.val ≤ y) : p.val = y := by
  by_contra hne
  have := eq_P0 p.val (lt_of_le_of_ne h hne)
  apply v_not_ker
  have hv := p.property
  rw [this] at hv
  exact hv

end OMA.X290W1

open OMA.S_mo_87155 OMA.X290W1 in
theorem OMA.solution : type_of% @OMA.S_mo_87155.main := by
  refine ⟨?_, ⟨P0, P0_lt, fun p hp => eq_P0 p hp⟩, closed_eq, ?_, ?_⟩
  · exact RingHom.ker_isMaximal_of_surjective _ (fun q => ⟨⟨(C q, fun _ => q), by
      show ∀ᶠ n in atTop, q = (C q).eval 0
      simp⟩, by simp [origin, axis]⟩)
  · constructor
    intro f g
    suffices h : ∀ f : Sections ClosedPart (fun p => p.val), ∀ p, f.val p = 0 by
      apply Subtype.ext; funext p; rw [h f p, h g p]
    intro f p
    by_cases hp : p.val = y
    · obtain ⟨r, hr, hloc⟩ := f.property.1 p
      have hr' : r ∉ y.asIdeal := by rw [← hp]; exact hr
      rw [mem_y] at hr'
      have h2 := r.property
      change ∀ᶠ n in atTop, r.val.2 n = r.val.1.eval 0 at h2
      obtain ⟨N, hN⟩ := eventually_atTop.1 h2
      have hvq : v ∈ (qn N).asIdeal := by
        show (0 : ℕ → ℚ) N = 0
        rfl
      have hrq : r ∉ (qn N).asIdeal := by
        intro h
        have h' : r.val.2 N = 0 := h
        rw [hN N le_rfl] at h'
        exact hr' h'
      have hne : qn N ≠ y := by
        intro h
        have : en N ∈ y.asIdeal := by
          rw [mem_y]; simp [en]
        rw [← h] at this
        have h' : (Pi.single N (1:ℚ) : ℕ → ℚ) N = 0 := this
        simp at h'
      have := hloc ⟨qn N, hvq⟩ hrq
      rw [← this]
      exact f.property.2 ⟨qn N, hvq⟩ hne
    · exact f.property.2 p hp
  · let s0 : Sections LocalPart (fun p => p.val.val) :=
      ⟨fun _ => 0, fun _ => ⟨1, fun h => (p_ne_top _) h, fun _ _ => rfl⟩,
        fun _ _ => rfl⟩
    let s1 : Sections LocalPart (fun p => p.val.val) :=
      ⟨fun _ => 1, fun _ => ⟨1, fun h => (p_ne_top _) h, fun _ _ => rfl⟩,
        fun p hp => absurd (closed_eq p.val p.property) hp⟩
    refine ⟨s0, s1, fun h => ?_⟩
    have := congrArg (fun s => s.val ⟨⟨y, v_mem_y⟩, le_rfl⟩) h
    simp [s0, s1] at this
