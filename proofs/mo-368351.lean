import OMAStatements.S_mo_368351
import Mathlib.Algebra.Polynomial.Degree.Operations

open OMA.S_mo_368351

namespace OMA.P_mo_368351

variable {A B : Type} [CommRing A] [CommRing B]
variable (FA : DescFiltration A) (FB : DescFiltration B)
variable (f : A →+* B) (hf : IsFilteredHom FA FB f)

def rep (n : ℕ) (a : A) (ha : a ∈ FA.F n) : grPiece FA n :=
  (⟨a, ha⟩ : (FA.F n).toAddSubgroup)

lemma rep_surj (n : ℕ) (q : grPiece FA n) :
    ∃ a : A, ∃ ha : a ∈ FA.F n, rep FA n a ha = q := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨x.1, x.2, hx⟩

lemma rep_eq (n : ℕ) {a b : A} (ha : a ∈ FA.F n) (hb : b ∈ FA.F n) :
    rep FA n a ha = rep FA n b hb ↔ a - b ∈ FA.F (n+1) := by
  exact QuotientAddGroup.eq_iff_sub_mem

lemma gr_rep (n : ℕ) (a : A) (ha : a ∈ FA.F n) :
    grMap FA FB f hf n (rep FA n a ha) = rep FB n (f a) (hf n a ha) := rfl

lemma top_mem (a : A) : a ∈ FA.F 0 := by rw [FA.top_zero]; trivial

lemma gr_inj (n : ℕ)
    (h : ∀ a ∈ FA.F n, f a ∈ FB.F (n+1) → a ∈ FA.F (n+1)) :
    Function.Injective (grMap FA FB f hf n) := by
  intro q r he
  obtain ⟨a, ha, rfl⟩ := rep_surj FA n q
  obtain ⟨b, hb, rfl⟩ := rep_surj FA n r
  rw [gr_rep, gr_rep, rep_eq] at he
  apply (rep_eq FA n ha hb).2
  apply h _ (Ideal.sub_mem _ ha hb)
  rwa [map_sub]

lemma reflect_step (n : ℕ) (hi : Function.Injective (grMap FA FB f hf n))
    (a : A) (ha : a ∈ FA.F n) (hfa : f a ∈ FB.F (n+1)) :
    a ∈ FA.F (n+1) := by
  have h := (rep_eq FB n (hf n a ha) (hf n 0 (Ideal.zero_mem _))).2
    (by simpa using hfa)
  rw [← gr_rep, ← gr_rep] at h
  simpa using (rep_eq FA n ha (Ideal.zero_mem _)).1 (hi h)

lemma approx (n : ℕ) (hs : Function.Surjective (grMap FA FB f hf n))
    (b : B) (hb : b ∈ FB.F n) :
    ∃ a ∈ FA.F n, b - f a ∈ FB.F (n+1) := by
  obtain ⟨q, hq⟩ := hs (rep FB n b hb)
  obtain ⟨a, ha, rfl⟩ := rep_surj FA n q
  rw [gr_rep, eq_comm, rep_eq] at hq
  exact ⟨a, ha, hq⟩

lemma reflect (hi : ∀ n, Function.Injective (grMap FA FB f hf n))
    (n : ℕ) (a : A) (ha : f a ∈ FB.F n) : a ∈ FA.F n := by
  induction n with
  | zero => exact top_mem FA a
  | succ n ih => exact reflect_step FA FB f hf n (hi n) a (ih (FB.antitone n ha)) ha

lemma first : part1_strict_iso_implies_gr_iso := by
  intro A B _ _ FA FB f hf hstrict hbij n
  constructor
  · apply gr_inj FA FB f hf n
    intro a ha hfa
    obtain ⟨a', ha', he⟩ := hstrict (n+1) a hfa
    rwa [← hbij.1 he]
  · intro q
    obtain ⟨b, hb, rfl⟩ := rep_surj FB n q
    obtain ⟨a, rfl⟩ := hbij.2 b
    obtain ⟨a', ha', he⟩ := hstrict n a hb
    refine ⟨rep FA n a' ha', ?_⟩
    rw [gr_rep, rep_eq, he, sub_self]
    exact Ideal.zero_mem _

lemma second : part2_gr_inj_implies_inj_and_strict := by
  intro A B _ _ FA FB f hf hsep hi
  constructor
  · intro a b he
    apply sub_eq_zero.mp
    apply hsep
    intro n
    apply reflect FA FB f hf hi n
    rw [map_sub, he, sub_self]
    exact Ideal.zero_mem _
  · intro n a ha
    exact ⟨a, reflect FA FB f hf hi n a ha, rfl⟩

lemma third : part3_complete_gr_surj_implies_surj := by
  classical
  intro A B _ _ FA FB f hf hcomplete hsep hs b
  let v (n : ℕ) (a : A) : A :=
    if h : b - f a ∈ FB.F n then Classical.choose (approx FA FB f hf n (hs n) _ h) else 0
  have hv (n : ℕ) (a : A) (h : b - f a ∈ FB.F n) :
      v n a ∈ FA.F n ∧ b - f a - f (v n a) ∈ FB.F (n+1) := by
    simpa only [v, dif_pos h] using Classical.choose_spec (approx FA FB f hf n (hs n) _ h)
  let u : ℕ → A := Nat.rec 0 (fun n a => a + v n a)
  have hu (n : ℕ) : b - f (u n) ∈ FB.F n := by
    induction n with
    | zero => exact top_mem FB _
    | succ n ih =>
      change b - f (u n + v n (u n)) ∈ FB.F (n+1)
      rw [map_add, ← sub_sub]
      exact (hv n (u n) ih).2
  obtain ⟨a, ha⟩ := hcomplete u (fun n => by
    change u n + v n (u n) - u n ∈ FA.F n
    rw [add_sub_cancel_left]
    exact (hv n (u n) (hu n)).1)
  refine ⟨a, sub_eq_zero.mp (hsep (f a - b) ?_)⟩
  intro n
  have h := hf n _ (ha n)
  rw [map_sub] at h
  convert Ideal.sub_mem _ h (hu n) using 1
  abel

lemma fourth : part4_polynomial_power_series_obstruction := by
  let f := Polynomial.coeToPowerSeries.ringHom (R := ℤ)
  have hc (p : Polynomial ℤ) (k : ℕ) : PowerSeries.coeff k (f p) = p.coeff k :=
    Polynomial.coeff_coe p k
  have hmem (p : Polynomial ℤ) (n : ℕ) :
      f p ∈ powerSeriesXAdicFiltration.F n ↔ p ∈ polyXAdicFiltration.F n := by
    change (∀ k < n, PowerSeries.coeff k (f p) = 0) ↔ (∀ k < n, p.coeff k = 0)
    simp only [hc]
  have hf : IsFilteredHom polyXAdicFiltration powerSeriesXAdicFiltration f :=
    fun n p hp => (hmem p n).2 hp
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · intro p hp
    ext k
    simpa using hp (k+1) k (Nat.lt_succ_self k)
  · intro p hp
    ext k
    simpa using hp (k+1) k (Nat.lt_succ_self k)
  · intro n
    constructor
    · apply gr_inj _ _ f hf n
      intro a _ ha
      exact (hmem a (n+1)).1 ha
    · intro q
      obtain ⟨b, hb, rfl⟩ := rep_surj powerSeriesXAdicFiltration n q
      let a := Polynomial.monomial n (PowerSeries.coeff n b)
      have ha : a ∈ polyXAdicFiltration.F n := by
        intro k hk
        simp [a, Polynomial.coeff_monomial, ne_of_gt hk]
      refine ⟨rep polyXAdicFiltration n a ha, ?_⟩
      rw [gr_rep, rep_eq]
      intro k hk
      rw [map_sub, hc]
      by_cases h : k = n
      · subst k
        simp [a]
      · have hlt : k < n := by omega
        simp [a, Polynomial.coeff_monomial, ne_of_gt hlt, hb k hlt]
  · intro hs
    obtain ⟨p, hp⟩ := hs (PowerSeries.mk fun _ => 1)
    have h := hc p (p.natDegree+1)
    rw [hp, PowerSeries.coeff_mk, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at h
    omega

end OMA.P_mo_368351

theorem OMA.solution : type_of% @OMA.S_mo_368351.main :=
  ⟨OMA.P_mo_368351.first, OMA.P_mo_368351.second, OMA.P_mo_368351.third, OMA.P_mo_368351.fourth⟩
