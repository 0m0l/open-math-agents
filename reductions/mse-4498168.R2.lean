import OMAStatements.S_mse_4498168

-- Credit: @faddat
-- Use the reduced slope of the two differences of fourth powers.
-- H1 excludes four ordinary fourth powers among the bilinear forms.
-- H2 handles doubled fourth powers, with all four parameters odd.

namespace OMA.R_mse_4498168_R2

def H1 : Prop :=
  ∀ p q u v : ℕ, 0 < q → q < p → 0 < u → 0 < v → Nat.Coprime p q →
    p*u < q*v → q*v + p*u ≤ p*v - q*u →
    ¬ ((∃ x : ℕ, q*v - p*u = x^4) ∧ (∃ x : ℕ, q*v + p*u = x^4) ∧
       (∃ x : ℕ, p*v - q*u = x^4) ∧ (∃ x : ℕ, p*v + q*u = x^4))

def H2 : Prop :=
  ∀ p q u v : ℕ, 0 < q → q < p → 0 < u → 0 < v → Nat.Coprime p q →
    Odd p → Odd q → Odd u → Odd v →
    p*u < q*v → q*v + p*u ≤ p*v - q*u →
    ¬ ((∃ x : ℕ, q*v - p*u = 2*x^4) ∧ (∃ x : ℕ, q*v + p*u = 2*x^4) ∧
       (∃ x : ℕ, p*v - q*u = 2*x^4) ∧ (∃ x : ℕ, p*v + q*u = 2*x^4))

lemma scale_parity {p q u v : ℕ} (hc : Nat.Coprime p q)
    (hl : Even (q*v + p*u)) (hr : Even (p*v + q*u)) :
    (Even u ∧ Even v) ∨ (Odd p ∧ Odd q ∧ Odd u ∧ Odd v) := by
  have hnot : ¬ (Even p ∧ Even q) := by
    rintro ⟨hp,hq⟩
    have hd := Nat.dvd_gcd (even_iff_two_dvd.mp hp) (even_iff_two_dvd.mp hq)
    rw [hc.gcd_eq_one] at hd
    exact (by decide : ¬ (2 : ℕ) ∣ 1) hd
  simp only [Nat.even_add, Nat.even_mul] at hl hr
  simp only [← Nat.not_even_iff_odd]
  tauto

lemma slope {s t x y : ℕ} (hs : 0 < s) (ht : s < t)
    (hx : 0 < x) (hy : 0 < y) (he : x*s = y*t) :
    ∃ p q u v : ℕ, 0 < q ∧ q < p ∧ 0 < u ∧ 0 < v ∧ Nat.Coprime p q ∧
      x = p*u ∧ y = q*u ∧ s = q*v ∧ t = p*v := by
  obtain ⟨p,q,hc,hp,hq⟩ := Nat.exists_coprime x y
  let u := x.gcd y
  change x = p*u at hp
  change y = q*u at hq
  have hu : 0 < u := Nat.gcd_pos_of_pos_left _ hx
  have hq0 : 0 < q := Nat.pos_of_mul_pos_right (hq ▸ hy : 0 < q*u)
  have h : p*s = q*t := by
    apply Nat.mul_right_cancel hu
    calc
      p*s*u = p*u*s := by ring
      _ = q*u*t := by rw [← hp, ← hq, he]
      _ = q*t*u := by ring
  have hqs : q ∣ s := hc.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_right q t : q ∣ p*s)
  obtain ⟨v,hv⟩ := hqs
  have hv0 : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ hs : 0 < q*v)
  have htv : t = p*v := by
    apply Nat.mul_left_cancel hq0
    rw [← h, hv]
    ring
  have hpq : q < p := by
    rw [hv, htv] at ht
    exact (Nat.mul_lt_mul_right hv0).mp ht
  exact ⟨p,q,u,v,hq0,hpq,hu,hv0,hc,hp,hq,hv,htv⟩

lemma ordered (h1 : H1) (h2 : H2) {a b c d : ℕ}
    (ha : 0 < a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (he : a^8 + b^8 = c^8 + d^8) : False := by
  have hA : 0 < a^4 := pow_pos ha _
  have hAC := Nat.pow_lt_pow_left hac (by decide : 4 ≠ 0)
  have hCD := Nat.pow_le_pow_left hcd 4
  have hDB := Nat.pow_lt_pow_left hdb (by decide : 4 ≠ 0)
  have hprod : (c^4-a^4)*(c^4+a^4) = (b^4-d^4)*(b^4+d^4) := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [show c^4*c^4 = c^8 by ring, show a^4*a^4 = a^8 by ring,
      show b^4*b^4 = b^8 by ring, show d^4*d^4 = d^8 by ring,
      Nat.mul_comm (c^4) (a^4), Nat.mul_comm (b^4) (d^4)]
    omega
  obtain ⟨p,q,u,v,hq,hpq,hu,hv,hc,hx,hy,hs,ht⟩ :=
    slope (by omega) (by omega) (by omega) (by omega) hprod
  have hl : Even (q*v + p*u) := ⟨c^4, by omega⟩
  have hr : Even (p*v + q*u) := ⟨b^4, by omega⟩
  rcases scale_parity hc hl hr with ⟨⟨r,hr'⟩,⟨w,hw⟩⟩ | ⟨hp',hq',hu',hv'⟩
  · rw [hr', Nat.mul_add] at hx hy
    rw [hw, Nat.mul_add] at hs ht
    apply h1 p q r w hq hpq (by omega) (by omega) hc (by omega) (by omega)
    exact ⟨⟨a, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩, ⟨b, by omega⟩⟩
  · apply h2 p q u v hq hpq hu hv hc hp' hq' hu' hv' (by omega) (by omega)
    exact ⟨⟨a, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩, ⟨b, by omega⟩⟩

lemma sorted (h1 : H1) (h2 : H2) {a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d)
    (he : a^8 + b^8 = c^8 + d^8) : a = c ∧ b = d := by
  rcases lt_trichotomy a c with h | h | h
  · have he' := Nat.pow_lt_pow_left h (by decide : 8 ≠ 0)
    have hdb : d < b := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn 8
      omega
    exact (ordered h1 h2 ha h hcd hdb he).elim
  · subst c
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy b d with h | h | h
    · have := Nat.pow_lt_pow_left h (by decide : 8 ≠ 0)
      omega
    · exact h
    · have := Nat.pow_lt_pow_left h (by decide : 8 ≠ 0)
      omega
  · have he' := Nat.pow_lt_pow_left h (by decide : 8 ≠ 0)
    have hbd : b < d := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn 8
      omega
    exact (ordered h1 h2 hc h hab hbd he.symm).elim

theorem main : H1 → H2 → type_of% @OMA.S_mse_4498168.main := by
  intro h1 h2 a b c d ha hb hc hd he
  rcases le_total a b with hab|hba <;> rcases le_total c d with hcd|hdc
  · exact Or.inl (sorted h1 h2 ha hc hab hcd he)
  · rw [Nat.add_comm (c^8)] at he
    exact Or.inr (sorted h1 h2 ha hd hab hdc he)
  · rw [Nat.add_comm (a^8)] at he
    exact Or.inr (sorted h1 h2 hb hc hba hcd he).symm
  · rw [Nat.add_comm (a^8), Nat.add_comm (c^8)] at he
    exact Or.inl (sorted h1 h2 hb hd hba hdc he).symm

end OMA.R_mse_4498168_R2
