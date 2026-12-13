import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

-- Step Erdos7.erdos_7.R3.H2: hypothesis H2 of reduction Erdos7.erdos_7.R3
-- Credit: @<owner>
-- Reuse: the two-modulus CRT helper `crt_exists` is taken from `proofs/Erdos7.erdos_7.R4.H2.lean`
-- (step `Erdos7.erdos_7.R4.H2` of the same root problem, Erdos7.erdos_7.R4).

/-!
# Affine normalisation of the repeated-prime double cover (R3.H2)

`Erdos7.erdos_7.R3.H2` asks: given a finite covering of `ℤ` whose moduli are odd,
squarefree, distinct except that a prime `p ≥ 3` occurs exactly twice (in two different
residue classes mod `p`), there is another such covering with the *same* multiset of
moduli and with the two classes mod `p` sitting at residue `0` and residue `1`.

This is the Hammer--Harrington--Marotta residue-swapping normalisation used at the start of
Harrington--Sun--Wong, *Covering systems with odd moduli* (arXiv:2104.00602), Theorem 3.2.

## Mathematical proof (blueprint)

Let `L` be the lcm of the moduli, `a`, `b` the residues of the two classes mod `p`
(`p ∤ (a - b)`).  Choose integers `s`, `t` with

* `s ≡ (b - a)⁻¹  (mod p)`,  `s ≡ 1 (mod q)` for every prime `q ≠ p`, `q ∣ L`;
* `t ≡ -s·a (mod p)`,        `t ≡ 0 (mod q)` for every prime `q ≠ p`, `q ∣ L`.

Then `gcd (s, L) = 1`: `s` is a unit modulo every modulus.  The map `ψ x = s*x + t` is a
bijection of `ℤ/L`, hence of the residue classes mod `L`, and it carries the congruence
class `r (mod d)` to the congruence class `s*r + t (mod d)`.  Replacing every class
`(d, r)` by `(d, s*r + t)` therefore keeps the covering property (same moduli), and the two
`p`-classes land at `0` and `1` because `s*a + t ≡ 0` and `s*b + t ≡ s*(b-a) ≡ 1 (mod p)`.

## Subgoals (each is one named lemma below)

* `exists_two_p_classes` — extract the two classes of modulus `p` and their distinct residues.
* `affine_shift_exists`  — the CRT choice of the unit `s` and the shift `t`.
* `transport`            — build the image family and verify all six clauses of `IsDoubleCover`.

No `sorry`, no axioms, no `native_decide`.
-/

namespace R3H2

/-- The finite double-cover predicate of reduction `Erdos7.erdos_7.R3` (`H1`/`H2` body). -/
def IsDoubleCover (p : ℕ) (F : Finset (ℕ × ℤ)) : Prop :=
  p.Prime ∧ 3 ≤ p ∧
    (∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2) ∧
    (∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1) ∧
    ((F.filter fun c => c.1 = p).card = 2) ∧
    (∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
    (∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)

/-- The residue substitution `r ↦ s*r + t`, with the two classes of modulus `p` normalised to
residues `0` and `1`. -/
def swapFun (p : ℕ) (x : ℕ × ℤ) (s t : ℤ) (c : ℕ × ℤ) : ℕ × ℤ :=
  if c.1 = p then (p, if (p : ℤ) ∣ c.2 - x.2 then (0 : ℤ) else 1) else (c.1, s * c.2 + t)

@[simp] lemma swapFun_fst (p : ℕ) (x : ℕ × ℤ) (s t : ℤ) (c : ℕ × ℤ) :
    (swapFun p x s t c).1 = c.1 := by
  unfold swapFun
  split <;> simp_all

lemma swapFun_of_eq (p : ℕ) (x : ℕ × ℤ) (s t : ℤ) (c : ℕ × ℤ) (hc : c.1 = p) :
    swapFun p x s t c = (p, if (p : ℤ) ∣ c.2 - x.2 then (0 : ℤ) else 1) := by
  simp [swapFun, hc]

lemma swapFun_of_ne (p : ℕ) (x : ℕ × ℤ) (s t : ℤ) (c : ℕ × ℤ) (hc : c.1 ≠ p) :
    swapFun p x s t c = (c.1, s * c.2 + t) := by
  simp [swapFun, hc]

/-- **Subgoal 1.** A double cover has exactly two classes of modulus `p`, and their
residues are incongruent mod `p`. -/
lemma exists_two_p_classes (p : ℕ) (F : Finset (ℕ × ℤ)) (hF : IsDoubleCover p F) :
    ∃ x ∈ F, ∃ y ∈ F, x.1 = p ∧ y.1 = p ∧ x ≠ y ∧
      (∀ c ∈ F, c.1 = p → c = x ∨ c = y) ∧ ¬ (p : ℤ) ∣ x.2 - y.2 := by
  classical
  obtain ⟨-, -, -, -, hcard, hdist, -⟩ := hF
  have hpos : 0 < (F.filter (fun c : ℕ × ℤ => c.1 = p)).card := by rw [hcard]; norm_num
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hpos2 : 0 < ((F.filter (fun c : ℕ × ℤ => c.1 = p)).erase x).card := by
    rw [Finset.card_erase_of_mem hx, hcard]
    norm_num
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos2
  have hyf : y ∈ F.filter (fun c : ℕ × ℤ => c.1 = p) := Finset.mem_of_mem_erase hy
  have hxy : x ≠ y := by
    have h1 := (Finset.mem_erase.mp hy).1
    exact fun h => h1 h.symm
  have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
  have hyF : y ∈ F := (Finset.mem_filter.mp hyf).1
  have hxp : x.1 = p := (Finset.mem_filter.mp hx).2
  have hyp : y.1 = p := (Finset.mem_filter.mp hyf).2
  refine ⟨x, hxF, y, hyF, hxp, hyp, hxy, ?_, ?_⟩
  · intro c hc hcp
    have hcf : c ∈ F.filter (fun c : ℕ × ℤ => c.1 = p) := Finset.mem_filter.mpr ⟨hc, hcp⟩
    have hsub2 : ({x, y} : Finset (ℕ × ℤ)) ⊆ F.filter (fun c : ℕ × ℤ => c.1 = p) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hx
      · exact hyf
    have hsub : F.filter (fun c : ℕ × ℤ => c.1 = p) ⊆ {x, y} := by
      have hc2 : ({x, y} : Finset (ℕ × ℤ)).card = 2 := Finset.card_pair hxy
      have := Finset.eq_of_subset_of_card_le hsub2 (by rw [hc2, hcard])
      rw [this]
    have hmem := hsub hcf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  · exact hdist x hxF y hyF hxp hyp hxy


/-- Two-modulus CRT over `ℤ` targets: for coprime `a b : ℕ` and any integers `x y` there is `c`
with `a ∣ c - x` and `b ∣ c - y`. Source of this helper: `proofs/Erdos7.erdos_7.R4.H2.lean`
(step `Erdos7.erdos_7.R4.H2` of the same root problem). -/
lemma crt_exists (a b : ℕ) (x y : ℤ) (hcop : a.Coprime b) :
    ∃ c : ℤ, (a : ℤ) ∣ c - x ∧ (b : ℤ) ∣ c - y := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  refine ⟨x * v * b + y * u * a, ⟨u * (y - x), ?_⟩, ⟨v * (x - y), ?_⟩⟩
  · linear_combination x * huv
  · linear_combination y * huv

/-- **Subgoal 2 (CRT).** There are `s t : ℤ` such that `s` is a unit modulo every modulus
occurring in `F`, the class of residue `x.2` is sent to `0` mod `p`, and the class of
residue `y.2` is sent to `1` mod `p`. -/
lemma affine_shift_exists (p : ℕ) (F : Finset (ℕ × ℤ)) (x y : ℕ × ℤ)
    (hp : p.Prime) (h3 : 3 ≤ p)
    (hodd : ∀ c ∈ F, Odd c.1) (hsq : ∀ c ∈ F, Squarefree c.1)
    (hx : x ∈ F) (hy : y ∈ F) (hxp : x.1 = p) (hyp : y.1 = p)
    (hxy : ¬ (p : ℤ) ∣ x.2 - y.2) :
    ∃ s t u : ℤ,
      (∀ c ∈ F, (c.1 : ℤ) ∣ u * s - 1) ∧
      (p : ℤ) ∣ s * x.2 + t ∧
      (p : ℤ) ∣ s * y.2 + t - 1 := by
  classical
  -- the inverse of `y.2 - x.2` modulo the prime `p`
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℤ, (p : ℤ) ∣ c₀ * (y.2 - x.2) - 1 := by
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero p := ⟨by omega⟩
    have hbz : ((y.2 - x.2 : ℤ) : ZMod p) ≠ 0 := by
      intro h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      exact hxy (by simpa using dvd_neg.mpr h)
    refine ⟨((((y.2 - x.2 : ℤ) : ZMod p)⁻¹).val : ℕ), ?_⟩
    have hnat : (((((y.2 - x.2 : ℤ) : ZMod p)⁻¹).val : ℕ) : ZMod p)
        * ((y.2 - x.2 : ℤ) : ZMod p) = 1 := by
      rw [ZMod.natCast_zmod_val]
      exact inv_mul_cancel₀ hbz
    have hzero : (((((((y.2 - x.2 : ℤ) : ZMod p)⁻¹).val : ℕ) : ℤ) * (y.2 - x.2) - 1 : ℤ) : ZMod p) = 0 := by
      rw [show ((((((y.2 - x.2 : ℤ) : ZMod p)⁻¹).val : ℕ) : ℤ) * (y.2 - x.2) - 1 : ℤ)
            = (((((y.2 - x.2 : ℤ) : ZMod p)⁻¹).val : ℕ) : ZMod p) * ((y.2 - x.2 : ℤ) : ZMod p) - 1 by
        push_cast
        ring]
      rw [hnat]
      ring
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  -- the product of the moduli with one factor `p` removed
  set Q : ℕ := F.prod (fun c : ℕ × ℤ => if p ∣ c.1 then c.1 / p else c.1) with hQ
  have hcopPQ : Nat.Coprime p Q := by
    rw [hQ, Nat.coprime_prod_right_iff]
    intro c hc
    by_cases hpd : p ∣ c.1
    · rw [if_pos hpd]
      exact hp.coprime_iff_not_dvd.mpr (by
        intro h2
        have h1 : p * p ∣ c.1 := (Nat.dvd_div_iff_mul_dvd hpd).1 h2
        exact (Nat.squarefree_iff_prime_squarefree.mp (hsq c hc)) p hp h1)
    · rw [if_neg hpd]
      exact hp.coprime_iff_not_dvd.mpr hpd
  have hcopQ : Nat.Coprime Q p := hcopPQ.symm
  have hdQp : ∀ c ∈ F, c.1 ∣ Q * p := by
    intro c hc
    have hfac : (if p ∣ c.1 then c.1 / p else c.1) ∣ Q := by
      rw [hQ]
      exact Finset.dvd_prod_of_mem _ hc
    by_cases hpd : p ∣ c.1
    · rw [if_pos hpd] at hfac
      have hd_eq : c.1 = p * (c.1 / p) := (Nat.mul_div_cancel' hpd).symm
      rw [hd_eq, Nat.mul_comm Q p]
      exact mul_dvd_mul_left p hfac
    · rw [if_neg hpd] at hfac
      exact dvd_mul_of_dvd_left hfac p
  have hcopInt : IsCoprime (Q : ℤ) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
    exact_mod_cast hcopQ
  obtain ⟨s, hs1, hs2⟩ := crt_exists p Q c₀ 1 hcopPQ
  obtain ⟨u, hu1, hu2⟩ := crt_exists p Q (y.2 - x.2) 1 hcopPQ
  obtain ⟨t, ht1, ht2⟩ := crt_exists p Q (-(s * x.2)) 0 hcopPQ
  refine ⟨s, t, u, ?_, ?_, ?_⟩
  · intro c hc
    have hQdvd : (Q : ℤ) ∣ u * s - 1 := by
      obtain ⟨a1, ha1⟩ := hu2
      obtain ⟨a2, ha2⟩ := hs2
      exact ⟨a1 * s + a2, by linear_combination s * ha1 + ha2⟩
    have hpdvd : (p : ℤ) ∣ u * s - 1 := by
      obtain ⟨b1, hb1⟩ := hu1
      obtain ⟨b2, hb2⟩ := hs1
      obtain ⟨b3, hb3⟩ := hc₀
      exact ⟨b1 * s + (y.2 - x.2) * b2 + b3, by
        linear_combination s * hb1 + (y.2 - x.2) * hb2 + hb3⟩
    have hQp : ((Q * p : ℕ) : ℤ) ∣ u * s - 1 := by
      have h := hcopInt.mul_dvd hQdvd hpdvd
      simpa [Nat.cast_mul] using h
    have hdd : (c.1 : ℤ) ∣ ((Q * p : ℕ) : ℤ) := by
      exact_mod_cast hdQp c hc
    exact dvd_trans hdd hQp
  · obtain ⟨k, hk⟩ := ht1
    exact ⟨k, by linear_combination hk⟩
  · obtain ⟨b2, hb2⟩ := hs1
    obtain ⟨b3, hb3⟩ := hc₀
    obtain ⟨k, hk⟩ := ht1
    exact ⟨b2 * (y.2 - x.2) + b3 + k, by
      linear_combination (y.2 - x.2) * hb2 + hb3 + hk⟩


/-- **Subgoal 3 (transport).** Given a unit `s` mod every modulus (with inverse `u`), a shift `t`
sending the two `p`-classes to `0` and `1`, the family obtained by the substitution
`r ↦ s*r + t` is a double cover with the two `p`-classes at `0` and `1`. -/
lemma transport (p : ℕ) (F : Finset (ℕ × ℤ)) (x y : ℕ × ℤ) (s t u : ℤ)
    (hF : IsDoubleCover p F)
    (hx : x ∈ F) (hy : y ∈ F) (hxp : x.1 = p) (hyp : y.1 = p) (hxy_ne : x ≠ y)
    (honly : ∀ c ∈ F, c.1 = p → c = x ∨ c = y)
    (hu : ∀ c ∈ F, (c.1 : ℤ) ∣ u * s - 1)
    (hx0 : (p : ℤ) ∣ s * x.2 + t) (hy1 : (p : ℤ) ∣ s * y.2 + t - 1) :
    ∃ F' : Finset (ℕ × ℤ), IsDoubleCover p F' ∧ (p, (0 : ℤ)) ∈ F' ∧ (p, (1 : ℤ)) ∈ F' := by
  classical
  obtain ⟨hpp, hp3, hcov, hvalid, hcard, hdist, hinj⟩ := hF
  have hp1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro h
    have h' : p ∣ 1 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hb : ¬ (p : ℤ) ∣ y.2 - x.2 := by
    have h1 : ¬ (p : ℤ) ∣ x.2 - y.2 := hdist x hx y hy hxp hyp hxy_ne
    intro h2
    exact h1 (by simpa using dvd_neg.mpr h2)
  have hgx : swapFun p x s t x = (p, (0 : ℤ)) := by
    rw [swapFun_of_eq p x s t x hxp]
    simp
  have hgy : swapFun p x s t y = (p, (1 : ℤ)) := by
    rw [swapFun_of_eq p x s t y hyp]
    simp [hb]
  have hchar : ∀ c' ∈ F.image (swapFun p x s t), c'.1 = p →
      c' = (p, (0 : ℤ)) ∨ c' = (p, (1 : ℤ)) := by
    intro c' hc' hcp
    obtain ⟨c, hc, hgc⟩ := Finset.mem_image.mp hc'
    rw [← hgc] at hcp ⊢
    rw [swapFun_fst] at hcp
    rcases honly c hc hcp with hcx | hcy
    · rw [hcx] at *; exact Or.inl hgx
    · rw [hcy] at *; exact Or.inr hgy
  refine ⟨F.image (swapFun p x s t), ?_, ?_, ?_⟩
  · refine ⟨hpp, hp3, ?_, ?_, ?_, ?_, ?_⟩
    · -- covering
      intro z
      obtain ⟨c, hc, hcz⟩ := hcov (u * (z - t))
      have hus : (c.1 : ℤ) ∣ u * s - 1 := hu c hc
      have key : (c.1 : ℤ) ∣ (z - t) - s * c.2 := by
        obtain ⟨K, hK⟩ := hcz
        obtain ⟨J, hJ⟩ := hus
        exact ⟨s * K - J * (z - t), by linear_combination s * hK - (z - t) * hJ⟩
      by_cases hcp : c.1 = p
      · rcases honly c hc hcp with hcx | hcy
        · have hc2 : c.2 = x.2 := by rw [hcx]
          rw [hcp, hc2] at key
          refine ⟨swapFun p x s t x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
          rw [hgx]
          have hfin : (p : ℤ) ∣ z - 0 := by
            have h := dvd_add key hx0
            have heq : (z - t) - s * x.2 + (s * x.2 + t) = z - 0 := by ring
            rwa [heq] at h
          simpa using hfin
        · have hc2 : c.2 = y.2 := by rw [hcy]
          rw [hcp, hc2] at key
          refine ⟨swapFun p x s t y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
          rw [hgy]
          have hfin : (p : ℤ) ∣ z - 1 := by
            have h := dvd_add key hy1
            have heq : (z - t) - s * y.2 + (s * y.2 + t - 1) = z - 1 := by ring
            rwa [heq] at h
          simpa using hfin
      · refine ⟨swapFun p x s t c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
        rw [swapFun_of_ne p x s t c hcp]
        have heq : z - (s * c.2 + t) = z - t - s * c.2 := by ring
        rwa [heq]
    · -- odd / squarefree / > 1 moduli
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      rw [swapFun_fst]
      exact hvalid c hc
    · -- the filter of classes of modulus p has card 2
      have hfilter : (F.image (swapFun p x s t)).filter (fun c' => c'.1 = p)
          = {(p, (0 : ℤ)), (p, (1 : ℤ))} := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hc', hcp⟩
          exact hchar c' hc' hcp
        · rintro (rfl | rfl)
          · exact ⟨Finset.mem_image.mpr ⟨x, hx, hgx⟩, rfl⟩
          · exact ⟨Finset.mem_image.mpr ⟨y, hy, hgy⟩, rfl⟩
      rw [hfilter]
      simp [show (p, (0 : ℤ)) ≠ (p, (1 : ℤ)) by simp]
    · -- the two classes of modulus p are incongruent mod p
      intro c' hc' d' hd' hcp hdp hne
      have hc2 := hchar c' hc' hcp
      have hd2 := hchar d' hd' hdp
      rcases hc2 with rfl | rfl <;> rcases hd2 with rfl | rfl
      · exact absurd rfl hne
      · simpa [sub_zero] using hp1
      · simpa using hp1
      · exact absurd rfl hne
    · -- moduli other than p remain distinct
      intro c' hc' d' hd' hmod hne_p
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
      have hmod' : c.1 = d.1 := by simpa using hmod
      have hne_p' : c.1 ≠ p := by simpa using hne_p
      have hcd : c = d := hinj c hc d hd hmod' hne_p'
      rw [hcd]
  · exact Finset.mem_image.mpr ⟨x, hx, hgx⟩
  · exact Finset.mem_image.mpr ⟨y, hy, hgy⟩

/-- **Assembly.** `R3.H2` from the three subgoals. -/
lemma main (p : ℕ) (F : Finset (ℕ × ℤ)) (hF : IsDoubleCover p F) :
    ∃ F' : Finset (ℕ × ℤ), IsDoubleCover p F' ∧ (p, (0 : ℤ)) ∈ F' ∧ (p, (1 : ℤ)) ∈ F' := by
  obtain ⟨x, hx, y, hy, hxp, hyp, hxy_ne, honly, hres⟩ := exists_two_p_classes p F hF
  obtain ⟨hpp, hp3, hcov, hvalid, hcard, hdist, hinj⟩ := hF
  obtain ⟨s, t, u, hinv, hx0, hy1⟩ :=
    affine_shift_exists p F x y hpp hp3 (fun c hc => (hvalid c hc).2.1)
      (fun c hc => (hvalid c hc).2.2) hx hy hxp hyp hres
  exact transport p F x y s t u ⟨hpp, hp3, hcov, hvalid, hcard, hdist, hinj⟩ hx hy hxp hyp
    hxy_ne honly hinv hx0 hy1

end R3H2

/-- The step `Erdos7.erdos_7.R3.H2`. -/
theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H2 := R3H2.main
