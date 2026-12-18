import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

namespace E7R3H2

theorem exists_unit (p : ℕ) (hp : p.Prime) (Q : ℕ) (hQ : Nat.Coprime p Q) (d : ℤ)
    (hd : ¬ (p : ℤ) ∣ d) :
    ∃ u : ℤ, (p : ℤ) ∣ u * d - 1 ∧ IsCoprime u (p : ℤ) ∧ IsCoprime u (Q : ℤ) := by
  have hpd : IsCoprime (p : ℤ) d :=
    (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hd
  have hpQ : IsCoprime (p : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hQ
  obtain ⟨a, b, hab⟩ := (hpQ.mul_right hpd).symm
  have hdiv : (1 + (Q : ℤ) * (a * (1 - d))) * d - 1 = (p : ℤ) * ((d - 1) * b) := by
    linear_combination (1 - d) * hab
  refine ⟨1 + (Q : ℤ) * (a * (1 - d)), ⟨(d - 1) * b, hdiv⟩, ⟨d, -((d - 1) * b), ?_⟩,
    ⟨1, -(a * (1 - d)), by ring⟩⟩
  linear_combination hdiv

theorem not_dvd_one (p : ℕ) (hp3 : 3 ≤ p) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.le_of_dvd one_pos h
  omega

end E7R3H2

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H2 := by
  unfold OMA.R_Erdos7_erdos_7_R3.H2
  dsimp only
  intro p F hF
  classical
  obtain ⟨hp, hp3, hcov, hmod, hcard, hdist, huniq⟩ := hF
  obtain ⟨x, y, hxy, hxyF⟩ := Finset.card_eq_two.mp hcard
  have hxmem : x ∈ F.filter (fun c => c.1 = p) := by rw [hxyF]; simp
  have hymem : y ∈ F.filter (fun c => c.1 = p) := by rw [hxyF]; simp
  rw [Finset.mem_filter] at hxmem hymem
  have hd : ¬ (p : ℤ) ∣ y.2 - x.2 :=
    hdist y hymem.1 x hxmem.1 hymem.2 hxmem.2 (Ne.symm hxy)
  have hpQ : Nat.Coprime p (∏ c ∈ F, c.1 / p ^ c.1.factorization p) :=
    Nat.Coprime.prod_right fun c hc =>
      Nat.coprime_ordCompl hp (by have := (hmod c hc).1; omega)
  obtain ⟨u, hud, hup, huQ⟩ := E7R3H2.exists_unit p hp _ hpQ (y.2 - x.2) hd
  have hucop : ∀ c ∈ F, IsCoprime u (c.1 : ℤ) := by
    intro c hc
    have hsplit : (c.1 : ℤ) =
        (p : ℤ) ^ (c.1.factorization p) * ((c.1 / p ^ c.1.factorization p : ℕ) : ℤ) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
    rw [hsplit]
    refine IsCoprime.mul_right hup.pow_right ?_
    exact huQ.of_isCoprime_of_dvd_right
      (Int.natCast_dvd_natCast.mpr
        (Finset.dvd_prod_of_mem (fun c : ℕ × ℤ => c.1 / p ^ c.1.factorization p) hc))
  obtain ⟨α, β, hαβ⟩ : IsCoprime u (∏ c ∈ F, (c.1 : ℤ)) := IsCoprime.prod_right hucop
  have hp1 : (1 : ℤ) < p := by exact_mod_cast (by omega : 1 < p)
  let φ : ℕ × ℤ → ℕ × ℤ := fun c => (c.1, (u * c.2 + -(u * x.2)) % (c.1 : ℤ))
  have hφx : φ x = (p, 0) := by
    show (x.1, (u * x.2 + -(u * x.2)) % (x.1 : ℤ)) = (p, 0)
    rw [hxmem.2, add_neg_cancel, Int.zero_emod]
  have hφy : φ y = (p, 1) := by
    obtain ⟨k, hk⟩ := hud
    have h1 : u * y.2 + -(u * x.2) = 1 + (p : ℤ) * k := by linear_combination hk
    show (y.1, (u * y.2 + -(u * x.2)) % (y.1 : ℤ)) = (p, 1)
    rw [hymem.2, h1, Int.add_mul_emod_self_left]
    exact Prod.ext rfl (Int.emod_eq_of_lt (by norm_num) hp1)
  have hfil : (F.image φ).filter (fun c => c.1 = p) = {(p, 0), (p, 1)} := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hcp⟩
      have hcf : c ∈ F.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hc, hcp⟩
      rw [hxyF, Finset.mem_insert, Finset.mem_singleton] at hcf
      rcases hcf with h | h
      · left; rw [h]; exact hφx
      · right; rw [h]; exact hφy
    · rintro (h | h)
      · exact ⟨⟨x, hxmem.1, hφx.trans h.symm⟩, by rw [h]⟩
      · exact ⟨⟨y, hymem.1, hφy.trans h.symm⟩, by rw [h]⟩
  refine ⟨F.image φ, ⟨hp, hp3, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    obtain ⟨c, hc, hdc⟩ := hcov (α * (z - -(u * x.2)))
    refine ⟨φ c, Finset.mem_image_of_mem φ hc, ?_⟩
    show (c.1 : ℤ) ∣ z - (u * c.2 + -(u * x.2)) % (c.1 : ℤ)
    have hcP : (c.1 : ℤ) ∣ ∏ c ∈ F, (c.1 : ℤ) :=
      Finset.dvd_prod_of_mem (fun c : ℕ × ℤ => (c.1 : ℤ)) hc
    have hid : z - (u * c.2 + -(u * x.2)) % (c.1 : ℤ) =
        (z - -(u * x.2)) * β * ∏ c ∈ F, (c.1 : ℤ) + u * (α * (z - -(u * x.2)) - c.2) +
          (c.1 : ℤ) * ((u * c.2 + -(u * x.2)) / (c.1 : ℤ)) := by
      rw [Int.emod_def]
      linear_combination (-(z - -(u * x.2))) * hαβ
    rw [hid]
    exact dvd_add (dvd_add (Dvd.dvd.mul_left hcP _) (Dvd.dvd.mul_left hdc _))
      (dvd_mul_right _ _)
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    exact hmod c hc
  · rw [hfil]
    exact Finset.card_pair (by simp)
  · intro c' hc' d' hd' hcp hdp hne
    have hc'' : c' ∈ (F.image φ).filter (fun c => c.1 = p) :=
      Finset.mem_filter.mpr ⟨hc', hcp⟩
    have hd'' : d' ∈ (F.image φ).filter (fun c => c.1 = p) :=
      Finset.mem_filter.mpr ⟨hd', hdp⟩
    rw [hfil, Finset.mem_insert, Finset.mem_singleton] at hc'' hd''
    have h1 := E7R3H2.not_dvd_one p hp3
    rcases hc'' with rfl | rfl <;> rcases hd'' with rfl | rfl
    · exact absurd rfl hne
    · intro h
      exact h1 (by simpa using h)
    · intro h
      exact h1 (by simpa using h)
    · exact absurd rfl hne
  · intro c' hc' d' hd' heq hne
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
    rw [huniq c hc d hd heq hne]
  · exact Finset.mem_image.mpr ⟨x, hxmem.1, hφx⟩
  · exact Finset.mem_image.mpr ⟨y, hymem.1, hφy⟩
