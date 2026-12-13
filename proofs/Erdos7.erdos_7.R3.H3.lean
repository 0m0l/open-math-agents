import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

-- Step Erdos7.erdos_7.R3.H3: CRT extraction of the fibre coverings (HSW arXiv:2104.00602, Thm 3.2).
-- Credit: @MBimrose
-- Source: the `IsDoubleCover`/`IsNormalizedDoubleCover` statement bodies are the let-bodies of
-- reductions/Erdos7.erdos_7.R3.lean; the CRT argument follows Harrington--Sun--Wong,
-- *Covering systems with odd moduli*, arXiv:2104.00602, Theorem 3.2 (proof).

/-!
# H3: fibre extraction (delete the factor p)

Target (exact): `OMA.R_Erdos7_erdos_7_R3.H3`.
Given a normalized double cover `F` (odd squarefree moduli, `p` twice at residues 0 and 1), build
`B` (p-free classes) and `L ξ` (p-stripped classes whose residue is ξ mod p) such that for every
`ξ ≥ 2`, `B ∪ L ξ` covers `ℤ`.

Construction (paper Thm 3.2):
* `B  = F.filter (fun c => ¬ p ∣ c.1)`
* `L ξ = (F.filter (fun c => p ∣ c.1 ∧ c.1 ≠ p ∧ c.2 % p = ξ)).image (fun c => (c.1 / p, c.2))`
Classes of `F` with `p ∣ c.1` and residue 0 or 1 mod p are redundant (contained in `(p,0)`/`(p,1)`)
and are omitted. Coverage of `B ∪ L ξ` uses `n ≡ ξ (mod p)`, `n ≡ z (mod lcm)` and the cover `F`.
-/

namespace Erdos7R3H3

/-- The exact double-cover predicate of reduction `Erdos7.erdos_7.R3` (H1/H2 body). -/
def IsDoubleCover (p : ℕ) (F : Finset (ℕ × ℤ)) : Prop :=
  p.Prime ∧ 3 ≤ p ∧
    (∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2) ∧
    (∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1) ∧
    ((F.filter fun c => c.1 = p).card = 2) ∧
    (∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
    (∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)

/-- The normalized predicate of reduction `Erdos7.erdos_7.R3` (H3 body, first two lets). -/
def IsNormalizedDoubleCover (p : ℕ) (F : Finset (ℕ × ℤ)) : Prop :=
  IsDoubleCover p F ∧ (p, (0 : ℤ)) ∈ F ∧ (p, (1 : ℤ)) ∈ F

/-- The p-free base family. -/
noncomputable def baseSet (p : ℕ) (F : Finset (ℕ × ℤ)) : Finset (ℕ × ℤ) :=
  F.filter fun c => ¬ p ∣ c.1

/-- The p-stripped fibre family at residue `ξ`. -/
noncomputable def fiberSet (p : ℕ) (F : Finset (ℕ × ℤ)) (ξ : Fin p) : Finset (ℕ × ℤ) :=
  (F.filter fun c => p ∣ c.1 ∧ c.1 ≠ p ∧ c.2 % (p : ℤ) = (ξ.val : ℤ)) |>.image
    fun c => (c.1 / p, c.2)

/-- Any right factor of an odd natural number is odd (applied with `p * (d / p) = d`). -/
private lemma odd_of_mul_eq (p : ℕ) {m d : ℕ} (hdvd : p * m = d) (hodd : Odd d) : Odd m :=
  Nat.Odd.of_mul_right (hdvd ▸ hodd)

/-- If `p` is prime and divides `d`, then it does not divide `d / p` when `d` is squarefree. -/
private lemma prime_not_dvd_div (p : ℕ) (hp : p.Prime) {d : ℕ} (hsq : Squarefree d) (hpd : p ∣ d) :
    ¬ p ∣ d / p := by
  -- `p * (d / p) = d` (`Nat.mul_div_cancel'`), and `p * p ∣ d` would contradict squarefreeness
  -- (`Nat.squarefree_iff_prime_squarefree`).
  have hdvd : p * (d / p) = d := Nat.mul_div_cancel' hpd
  intro hdiv
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) (hdvd ▸ mul_dvd_mul_left p hdiv)

/-- A divisor `p` of `d > 1` with `d ≠ p` satisfies `1 < d / p`. -/
private lemma one_lt_div (p : ℕ) {d : ℕ} (h1 : 1 < d) (hne : d ≠ p) (hpd : p ∣ d) :
    1 < d / p := by
  have hdvd : p * (d / p) = d := Nat.mul_div_cancel' hpd
  have hpos : 0 < d / p := by
    rcases Nat.eq_zero_or_pos (d / p) with h | h
    · rw [h, Nat.mul_zero] at hdvd
      omega
    · exact h
  have hne1 : d / p ≠ 1 := by
    intro h
    rw [h, Nat.mul_one] at hdvd
    exact hne hdvd.symm
  omega

/-- **OB1 (validity).** B and all L ξ have moduli `> 1`, odd, and not divisible by `p`. -/
lemma base_fiber_valid (p : ℕ) (F : Finset (ℕ × ℤ)) (hF : IsNormalizedDoubleCover p F) :
    (∀ c ∈ baseSet p F, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
    (∀ ξ : Fin p, ∀ c ∈ fiberSet p F ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) := by
  classical
  obtain ⟨hD, -, -⟩ := hF
  obtain ⟨hpp, -, -, hval, -, -, -⟩ := hD
  refine ⟨?_, ?_⟩
  -- ## the base family
  · intro c hc
    simp only [baseSet, Finset.mem_filter] at hc
    obtain ⟨hcF, hpc⟩ := hc
    obtain ⟨h1, hodd, -⟩ := hval c hcF
    exact ⟨h1, hodd, hpc⟩
  -- ## the fibre families
  · intro ξ c hc
    simp only [fiberSet] at hc
    obtain ⟨c₀, hc₀, hceq⟩ := Finset.mem_image.mp hc
    simp only [Finset.mem_filter] at hc₀
    obtain ⟨hc₀F, hpc₀, hne₀, -⟩ := hc₀
    obtain ⟨h1, hodd, hsq⟩ := hval c₀ hc₀F
    have hc1 : c.1 = c₀.1 / p := by rw [← hceq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hc1]
      exact one_lt_div p h1 hne₀ hpc₀
    · rw [hc1]
      exact odd_of_mul_eq p (Nat.mul_div_cancel' hpc₀) hodd
    · rw [hc1]
      exact prime_not_dvd_div p hpp hsq hpc₀

/-- **OB2 (distinctness).** Moduli in `B` are distinct, and a common modulus can occur in `L`
only in the same fibre and the same class. -/
lemma base_fiber_nodup (p : ℕ) (F : Finset (ℕ × ℤ)) (hF : IsNormalizedDoubleCover p F) :
    (∀ c ∈ baseSet p F, ∀ d ∈ baseSet p F, c.1 = d.1 → c = d) ∧
    (∀ ξ η : Fin p, ∀ c ∈ fiberSet p F ξ, ∀ d ∈ fiberSet p F η,
      c.1 = d.1 → ξ = η ∧ c = d) := by
  -- the distinctness clause of the double-cover hypothesis
  have hdist : ∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d := by
    have h := hF.1
    simp only [IsDoubleCover] at h
    exact h.2.2.2.2.2.2
  constructor
  · -- `B`: moduli are not divisible by `p`, hence differ from `p`
    intro c hc d hd hcd
    simp only [baseSet, Finset.mem_filter] at hc hd
    exact hdist c hc.1 d hd.1 hcd (fun h => hc.2 (h ▸ dvd_refl p))
  · -- fibres: unpack the images down to classes of `F`
    intro ξ η c hc d hd hcd
    simp only [fiberSet, Finset.mem_image, Finset.mem_filter] at hc hd
    obtain ⟨c', ⟨hc'F, hpc', hc'ne, hc'res⟩, hc'val⟩ := hc
    obtain ⟨d', ⟨hd'F, hpd', hd'ne, hd'res⟩, hd'val⟩ := hd
    rw [← hc'val, ← hd'val] at hcd ⊢
    -- equal stripped moduli give equal moduli
    have hmod : c'.1 = d'.1 := by
      have h := congrArg (fun x => p * x) hcd
      rwa [Nat.mul_div_cancel' hpc', Nat.mul_div_cancel' hpd'] at h
    -- hence equal classes of `F` (both moduli are `≠ p`)
    have hcls : c' = d' := hdist c' hc'F d' hd'F hmod hc'ne
    constructor
    · apply Fin.ext
      have h : ((ξ.val : ℤ)) = ((η.val : ℤ)) := by rw [← hc'res, hcls, hd'res]
      exact_mod_cast h
    · rw [hcls]

/-- The two classes of modulus `p` in a normalized cover are exactly `(p,0)` and `(p,1)`. -/
lemma p_classes_eq (p : ℕ) (F : Finset (ℕ × ℤ)) (hF : IsNormalizedDoubleCover p F)
    (c : ℕ × ℤ) (hc : c ∈ F) (hcp : c.1 = p) :
    c = (p, (0 : ℤ)) ∨ c = (p, (1 : ℤ)) := by
  obtain ⟨⟨hpp, hp3, hcov, hval, hcard, hdist, hinj⟩, hp0mem, hp1mem⟩ := hF
  have hsub : ({(p, (0 : ℤ)), (p, (1 : ℤ))} : Finset (ℕ × ℤ)) ⊆
      F.filter (fun c => c.1 = p) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨hp0mem, rfl⟩
    · exact ⟨hp1mem, rfl⟩
  have hcard2 : ({(p, (0 : ℤ)), (p, (1 : ℤ))} : Finset (ℕ × ℤ)).card = 2 := by simp
  have heq : ({(p, (0 : ℤ)), (p, (1 : ℤ))} : Finset (ℕ × ℤ)) =
      F.filter (fun c => c.1 = p) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard2]
    exact hcard.le
  have hmem : c ∈ ({(p, (0 : ℤ)), (p, (1 : ℤ))} : Finset (ℕ × ℤ)) := by
    rw [heq]
    simp only [Finset.mem_filter]
    exact ⟨hc, hcp⟩
  simpa using hmem

/-- **OB3 (coverage core).** For every `ξ ≥ 2`, `B ∪ L ξ` covers `ℤ`.
Paper proof: pick `n ≡ ξ (mod p)`, `n ≡ z (mod lcm of B ∪ L ξ)`; the cover `F` at `n` cannot use
a `p`-class (`ξ ≥ 2`) and lands in `B` or in `L ξ` after deleting `p`. -/
lemma base_fiber_cover (p : ℕ) (F : Finset (ℕ × ℤ)) (hF : IsNormalizedDoubleCover p F) :
    ∀ ξ : Fin p, 2 ≤ ξ.val → ∀ z : ℤ,
      (∃ c ∈ baseSet p F, (c.1 : ℤ) ∣ z - c.2) ∨
        ∃ c ∈ fiberSet p F ξ, (c.1 : ℤ) ∣ z - c.2 := by
  classical
  have htwo := p_classes_eq p F hF
  obtain ⟨⟨hpp, hp3, hcov, hval, _hcard, _hdist, _hinj⟩, _hp0mem, _hp1mem⟩ := hF
  -- the `p`-free part of a modulus, and the product of all of them
  set g : ℕ × ℤ → ℕ := fun c => if p ∣ c.1 then c.1 / p else c.1 with hg
  set m : ℕ := ∏ c ∈ F, g c with hm
  have hg_dvd : ∀ c ∈ F, g c ∣ m := by
    intro c hc
    rw [hm]
    exact Finset.dvd_prod_of_mem g hc
  have hg_coprime : ∀ c ∈ F, ¬ p ∣ g c := by
    intro c hc
    obtain ⟨h1, hodd, hsq⟩ := hval c hc
    by_cases hpc : p ∣ c.1
    · have hgc : g c = c.1 / p := by rw [hg]; simp only [hpc, if_true]
      rw [hgc]
      have hdvd : p * (c.1 / p) = c.1 := Nat.mul_div_cancel' hpc
      intro hdiv
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hpp)
        (hdvd ▸ mul_dvd_mul_left p hdiv)
    · have hgc : g c = c.1 := by rw [hg]; simp only [hpc, if_false]
      rw [hgc]
      exact hpc
  have hpm : ¬ p ∣ m := by
    rw [hm]
    exact Prime.not_dvd_finsetProd (Nat.prime_iff.mp hpp) hg_coprime
  have hcop : m.Coprime p := by
    rw [Nat.coprime_comm]
    exact hpp.coprime_iff_not_dvd.mpr hpm
  have hbez : (1 : ℤ) = (m : ℤ) * (m.gcdA p) + (p : ℤ) * (m.gcdB p) := by
    have h := Nat.gcd_eq_gcd_ab m p
    rw [show m.gcd p = 1 from hcop] at h
    simpa using h
  intro ξ hξ z
  -- the CRT witness: `n ≡ z (mod m)` and `n ≡ ξ (mod p)`
  set k : ℤ := ((ξ.val : ℤ) - z) * (m.gcdA p) with hk
  set n : ℤ := z + (m : ℤ) * k with hn
  have hn_z : (m : ℤ) ∣ n - z := ⟨k, by rw [hn]; ring⟩
  have hmA : (1 : ℤ) - (m : ℤ) * (m.gcdA p) = (p : ℤ) * (m.gcdB p) := by linarith
  have hn_ξ : (p : ℤ) ∣ n - (ξ.val : ℤ) := by
    have h1 : n - (ξ.val : ℤ) =
        (z - (ξ.val : ℤ)) * (1 - (m : ℤ) * (m.gcdA p)) := by
      rw [hn, hk]; ring
    rw [h1, hmA]
    exact dvd_mul_of_dvd_right (dvd_mul_right (p : ℤ) (m.gcdB p)) _
  obtain ⟨c, hcF, hcdvd⟩ := hcov n
  have hltZ : (ξ.val : ℤ) < (p : ℤ) := by exact_mod_cast ξ.isLt
  have hgeZ : (2 : ℤ) ≤ (ξ.val : ℤ) := by exact_mod_cast hξ
  have hnonneg : (0 : ℤ) ≤ (ξ.val : ℤ) := by exact_mod_cast Nat.zero_le ξ.val
  by_cases hpc : p ∣ c.1
  · -- lifted class: `p ∣ c.1`, and then `c.1 ≠ p` because `ξ ∉ {0,1} (mod p)`
    have hne_p : c.1 ≠ p := by
      intro hcp
      have h2 : (p : ℤ) ∣ n - c.2 := by
        have h2' : (p : ℤ) ∣ (c.1 : ℤ) := by rw [hcp]
        exact dvd_trans h2' hcdvd
      rcases htwo c hcF hcp with h0 | h1
      · have hc2 : c.2 = (0 : ℤ) := by rw [h0]
        rw [hc2] at h2
        have h3 : (p : ℤ) ∣ (ξ.val : ℤ) := by
          have he : (ξ.val : ℤ) = -((n - (ξ.val : ℤ)) - (n - (0 : ℤ))) := by ring
          rw [he]
          exact dvd_neg.mpr (dvd_sub hn_ξ h2)
        have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt hnonneg hltZ h3
        omega
      · have hc2 : c.2 = (1 : ℤ) := by rw [h1]
        rw [hc2] at h2
        have h3 : (p : ℤ) ∣ (ξ.val : ℤ) - 1 := by
          have he : (ξ.val : ℤ) - 1 = -((n - (ξ.val : ℤ)) - (n - 1)) := by ring
          rw [he]
          exact dvd_neg.mpr (dvd_sub hn_ξ h2)
        have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) h3
        omega
    have hpcZ : (p : ℤ) ∣ (c.1 : ℤ) := Int.natCast_dvd_natCast.mpr hpc
    have hres : (p : ℤ) ∣ c.2 - (ξ.val : ℤ) := by
      have h2 : (p : ℤ) ∣ n - c.2 := dvd_trans hpcZ hcdvd
      have he : c.2 - (ξ.val : ℤ) = -(n - c.2) + (n - (ξ.val : ℤ)) := by ring
      rw [he]
      exact dvd_add (dvd_neg.mpr h2) hn_ξ
    -- `c.2 ≡ ξ (mod p)` with `0 ≤ ξ < p` gives the residue condition of `fiberSet`
    have hmod : c.2 % (p : ℤ) = (ξ.val : ℤ) := by
      rw [← Int.emod_eq_of_lt hnonneg hltZ]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hres)
    right
    refine ⟨(c.1 / p, c.2), ?_, ?_⟩
    · simp only [fiberSet, Finset.mem_image, Finset.mem_filter]
      exact ⟨c, ⟨hcF, hpc, hne_p, hmod⟩, rfl⟩
    · have hgc : g c = c.1 / p := by rw [hg]; simp only [hpc, if_true]
      have h1 : ((c.1 / p : ℕ) : ℤ) ∣ n - c.2 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hpc)) hcdvd
      have h2 : ((c.1 / p : ℕ) : ℤ) ∣ n - z := by
        rw [← hgc]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr (hg_dvd c hcF)) hn_z
      have he : z - c.2 = (n - c.2) - (n - z) := by ring
      rw [he]
      exact dvd_sub h1 h2
  · -- base class: `¬ p ∣ c.1`
    left
    refine ⟨c, ?_, ?_⟩
    · simp only [baseSet, Finset.mem_filter]
      exact ⟨hcF, hpc⟩
    · have hgc : g c = c.1 := by rw [hg]; simp only [hpc, if_false]
      have h2 : (c.1 : ℤ) ∣ n - z := by
        rw [← hgc]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr (hg_dvd c hcF)) hn_z
      have he : z - c.2 = (n - c.2) - (n - z) := by ring
      rw [he]
      exact dvd_sub hcdvd h2



end Erdos7R3H3

/-- **OB4 (assembly).** Combine OB1--OB3 into the exact `H3` target.
Declared at root as `OMA.solution` (the checker looks for `_root_.OMA.solution`). -/
theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H3 := by
  -- `H3` is a `let`-chain; OB1--OB3 are exactly its clauses.
  intro p F hF
  obtain ⟨hval, hLvalid⟩ := Erdos7R3H3.base_fiber_valid p F hF
  obtain ⟨hbnodup, hLnodup⟩ := Erdos7R3H3.base_fiber_nodup p F hF
  refine ⟨Erdos7R3H3.baseSet p F, Erdos7R3H3.fiberSet p F, hF.1.1, hF.1.2.1, hval, hLvalid,
    Erdos7R3H3.base_fiber_cover p F hF, hbnodup, hLnodup⟩
