import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2
import Mathlib

namespace OMA.CNW

lemma card_split {β : Type*} [DecidableEq β] (T : Finset β) (P : β → Prop) [DecidablePred P]
    (g : β → β) (hg : ∀ v, g (g v) = v) (hT : ∀ v ∈ T, g v ∈ T)
    (hP : ∀ v ∈ T, (¬ P v ↔ P (g v))) : T.card = 2 * (T.filter P).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := T) P
  have h2 : T.filter (fun v => ¬ P v) = (T.filter P).image g := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hv, hnp⟩
      exact ⟨g v, ⟨hT v hv, (hP v hv).1 hnp⟩, hg v⟩
    · rintro ⟨w, ⟨hw, hpw⟩, rfl⟩
      refine ⟨hT w hw, ?_⟩
      intro hgw
      exact (hP w hw).2 hgw hpw
  rw [h2, Finset.card_image_of_injective _ (Function.LeftInverse.injective hg)] at h1
  omega

lemma le_sq (x : ℤ) : x ≤ x ^ 2 ∧ -x ≤ x ^ 2 := by
  rcases le_or_gt x 0 with h | h
  · constructor <;> nlinarith
  · constructor <;> nlinarith

lemma sq_mod8 (y : ℤ) : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
  have : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨ y % 8 = 4 ∨ y % 8 = 5 ∨
      y % 8 = 6 ∨ y % 8 = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

lemma uniq (p : ℕ) (hp : p.Prime) (a b c d : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp1 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hdiv : (p:ℤ) ∣ (a*c+b*d) * (a*d+b*c) :=
    ⟨a*b + c*d, by linear_combination (c*d) * h1 + (a*b) * h2⟩
  rcases hpz.dvd_or_dvd hdiv with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hsq : (a*c+b*d)^2 + (a*d-b*c)^2 = (p:ℤ)^2 := by
      linear_combination (a^2+b^2) * h2 + (p:ℤ) * h1
    have hm1 : m = 1 := by
      have hpos : 0 < a*c+b*d := by positivity
      have : 0 < m := by
        by_contra hneg; push Not at hneg; nlinarith
      by_contra hne
      have : 2 ≤ m := by omega
      have h3 : 2 * (p:ℤ) ≤ a*c+b*d := by rw [hm]; nlinarith
      have h4 := mul_le_mul h3 h3 (by positivity) (by positivity)
      nlinarith [sq_nonneg (a*d-b*c)]
    subst hm1
    have h0 : (a*d-b*c)^2 = 0 := by nlinarith
    have had : a*d = b*c := by
      have := pow_eq_zero_iff (n := 2) (a := a*d-b*c) two_ne_zero |>.mp h0
      linarith
    have hbd : b ^ 2 = d ^ 2 := by
      have : b^2 * (p:ℤ) = d^2 * p := by
        linear_combination (-(b^2)) * h2 + d^2 * h1 - (a*d + b*c) * had
      exact mul_right_cancel₀ (by positivity) this
    have hbd' : b = d := (sq_eq_sq₀ hb.le hd.le).mp hbd
    subst hbd'
    have : a ^ 2 = c ^ 2 := by linarith
    left; constructor
    · exact (sq_eq_sq₀ ha.le hc.le).mp this
    · rfl
  · have hsq : (a*d+b*c)^2 + (a*c-b*d)^2 = (p:ℤ)^2 := by
      linear_combination (a^2+b^2) * h2 + (p:ℤ) * h1
    have hm1 : m = 1 := by
      have hpos : 0 < a*d+b*c := by positivity
      have : 0 < m := by
        by_contra hneg; push Not at hneg; nlinarith
      by_contra hne
      have : 2 ≤ m := by omega
      have h3 : 2 * (p:ℤ) ≤ a*d+b*c := by rw [hm]; nlinarith
      have h4 := mul_le_mul h3 h3 (by positivity) (by positivity)
      nlinarith [sq_nonneg (a*c-b*d)]
    subst hm1
    have h0 : (a*c-b*d)^2 = 0 := by nlinarith
    have had : a*c = b*d := by
      have := pow_eq_zero_iff (n := 2) (a := a*c-b*d) two_ne_zero |>.mp h0
      linarith
    have hbd : b ^ 2 = c ^ 2 := by
      have : b^2 * (p:ℤ) = c^2 * p := by
        linear_combination (-(b^2)) * h2 + c^2 * h1 - (a*c + b*d) * had
      exact mul_right_cancel₀ (by positivity) this
    have hbd' : b = c := (sq_eq_sq₀ hb.le hc.le).mp hbd
    subst hbd'
    have : a ^ 2 = d ^ 2 := by linarith
    right; constructor
    · exact (sq_eq_sq₀ ha.le hd.le).mp this
    · rfl

lemma not_sq (p : ℕ) (hp : p.Prime) (b : ℕ) (h : b ^ 2 = p) : False := by
  rcases Nat.Prime.eq_one_or_self_of_dvd hp b ⟨b, by rw [← h]; ring⟩ with h1 | h1
  · subst h1; simp at h; exact hp.one_lt.ne h
  · have := hp.two_le
    rw [h1] at h
    nlinarith

lemma rep (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 5) :
    ∃ x0 y0 : ℤ, 0 < x0 ∧ 0 < y0 ∧ (p:ℤ) = 4 * x0 ^ 2 + y0 ^ 2 ∧ y0 % 2 = 1 := by
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
    rcases Nat.even_or_odd b with ⟨s, hs⟩ | ⟨s, hs⟩
  · subst hr hs
    have : p = 2 * (2 * r ^ 2 + 2 * s ^ 2) := by rw [← hab]; ring
    omega
  · subst hr hs
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; exact (not_sq p hp (2 * s + 1) (by rw [← hab]; ring)).elim
    refine ⟨r, 2 * s + 1, by exact_mod_cast h0, by positivity, ?_, by omega⟩
    rw [← hab]; push_cast; ring
  · subst hr hs
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; exact (not_sq p hp (2 * r + 1) (by rw [← hab]; ring)).elim
    refine ⟨s, 2 * r + 1, by exact_mod_cast h0, by positivity, ?_, by omega⟩
    rw [← hab]; push_cast; ring
  · subst hr hs
    have : p = 2 * (2 * r ^ 2 + 2 * s ^ 2 + 2 * r + 2 * s + 1) := by rw [← hab]; ring
    omega

lemma count (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 5) (j : ℤ) (hj : 0 ≤ j)
    (T : Finset (ℤ × ℤ × ℤ))
    (hT : ∀ v, v ∈ T ↔ (p:ℤ) = 4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * j * v.2.2 ^ 2) :
    T.card % 8 = 4 := by
  have hp8 : (p:ℤ) % 8 = 5 := by omega
  have hy : ∀ v ∈ T, v.2.1 ≠ 0 := by
    intro v hv h0
    rw [hT, h0] at hv
    have h2 : (p:ℤ) = 2 * (2 * v.1 ^ 2 + 4 * j * v.2.2 ^ 2) := by rw [hv]; ring
    generalize (2 * v.1 ^ 2 + 4 * j * v.2.2 ^ 2) = w at h2
    omega
  have hx : ∀ v ∈ T, v.1 ≠ 0 := by
    intro v hv h0
    rw [hT, h0] at hv
    have h2 : v.2.1 ^ 2 = (p:ℤ) - 8 * (j * v.2.2 ^ 2) := by rw [hv]; ring
    have h3 := sq_mod8 v.2.1
    generalize (j * v.2.2 ^ 2) = w at h2
    generalize v.2.1 ^ 2 = s at h2 h3
    omega
  set T1 := T.filter (fun v => 0 < v.2.1) with hT1
  have e1 : T.card = 2 * T1.card := by
    apply card_split T _ (fun v => (v.1, -v.2.1, v.2.2)) (by intro v; simp)
    · intro v hv
      rw [hT] at hv ⊢
      simp only [neg_sq]; exact hv
    · intro v hv
      have := hy v hv
      simp only
      omega
  set T2 := T1.filter (fun v => 0 < v.1) with hT2
  have e2 : T1.card = 2 * T2.card := by
    apply card_split T1 _ (fun v => (-v.1, v.2.1, v.2.2)) (by intro v; simp)
    · intro v hv
      rw [hT1, Finset.mem_filter] at hv ⊢
      refine ⟨?_, hv.2⟩
      rw [hT] at hv ⊢
      simp only [neg_sq]; exact hv.1
    · intro v hv
      rw [hT1, Finset.mem_filter] at hv
      have := hx v hv.1
      simp only
      omega
  have e3 := Finset.card_filter_add_card_filter_not (s := T2) (fun v => v.2.2 = 0)
  set T3 := T2.filter (fun v => ¬ v.2.2 = 0) with hT3
  have e4 : T3.card = 2 * (T3.filter (fun v => 0 < v.2.2)).card := by
    apply card_split T3 _ (fun v => (v.1, v.2.1, -v.2.2)) (by intro v; simp)
    · intro v hv
      rw [hT3, hT2, hT1, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hv ⊢
      refine ⟨⟨⟨?_, hv.1.1.2⟩, hv.1.2⟩, by simpa using hv.2⟩
      rw [hT] at hv ⊢
      simp only [neg_sq]; exact hv.1.1.1
    · intro v hv
      rw [hT3, Finset.mem_filter] at hv
      have := hv.2
      simp only
      omega
  obtain ⟨x0, y0, hx0, hy0, hrep, hodd⟩ := rep p hp h8
  have e5 : (T2.filter (fun v => v.2.2 = 0)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨(x0, y0, 0), ?_⟩
    ext v
    rw [Finset.mem_singleton, Finset.mem_filter, hT2, Finset.mem_filter, hT1,
      Finset.mem_filter, hT]
    constructor
    · rintro ⟨⟨⟨hv, hvy⟩, hvx⟩, hvz⟩
      rw [hvz] at hv
      rcases uniq p hp (2 * v.1) v.2.1 (2 * x0) y0 (by omega) hvy (by omega) hy0
        (by rw [hv]; ring) (by rw [hrep]; ring) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨a, b, c⟩ := v
        simp only at h1 h2 hvz
        rw [h2, hvz]
        simp only [Prod.mk.injEq, and_true]
        omega
      · omega
    · rintro rfl
      simp only
      refine ⟨⟨⟨by rw [hrep]; ring, hy0⟩, hx0⟩, by simp⟩
  omega

lemma count_set (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 5) (j : ℤ) (hj : 1 ≤ j)
    (S : Set (ℤ × ℤ × ℤ))
    (hS : ∀ v, v ∈ S ↔ (p:ℤ) = 4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * j * v.2.2 ^ 2) :
    S.ncard % 8 = 4 := by
  let T := ((Finset.Icc (-(p:ℤ)) p) ×ˢ (Finset.Icc (-(p:ℤ)) p) ×ˢ
    (Finset.Icc (-(p:ℤ)) p)).filter
    (fun v => (p:ℤ) = 4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * j * v.2.2 ^ 2)
  have hT : ∀ v, v ∈ T ↔ (p:ℤ) = 4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * j * v.2.2 ^ 2 := by
    intro v
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;>
      nlinarith [le_sq v.1, le_sq v.2.1, le_sq v.2.2, sq_nonneg v.1, sq_nonneg v.2.1,
        sq_nonneg v.2.2, mul_le_mul_of_nonneg_right hj (sq_nonneg v.2.2)]
  have : S = ↑T := by
    ext v
    rw [hS, Finset.mem_coe, hT]
  rw [this, Set.ncard_coe_finset]
  exact count p hp h8 j (by omega) T hT

end OMA.CNW

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2.H1 := by
  intro p hp h8
  have hC := OMA.CNW.count_set p hp h8 4 (by norm_num) (CongruentNumber.C (2 * p)) (by
    rintro ⟨x, y, z⟩
    simp only [CongruentNumber.C, Set.mem_setOf_eq]
    push_cast
    constructor <;> intro h <;> linarith)
  have hD := OMA.CNW.count_set p hp h8 1 (by norm_num) (CongruentNumber.D (2 * p)) (by
    rintro ⟨x, y, z⟩
    simp only [CongruentNumber.D, Set.mem_setOf_eq]
    push_cast
    constructor <;> intro h <;> linarith)
  omega
