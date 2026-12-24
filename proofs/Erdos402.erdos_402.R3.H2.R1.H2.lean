import OMAReductions.R_Erdos402_erdos_402_R3_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! A residue-class pigeonhole proof of the gcd bound. -/

namespace Erdos402Residue

private theorem bound {p x y : ℕ} (hp : p.Prime) (hy : 0 < y)
    (hlt : y < x) (heq : y ≡ x [MOD p]) (hn : ¬ p ∣ x) :
    (p + 1) * x.gcd y ≤ x := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hy
  have hgx : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hgy : g * (y / g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hpg : p.Coprime g := (hp.coprime_iff_not_dvd.mpr hn).of_dvd_right (Nat.gcd_dvd_left x y)
  have hdiv : y / g < x / g := by
    by_contra h
    have := Nat.mul_le_mul_left g (not_lt.mp h)
    omega
  have hmod : y / g ≡ x / g [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime hpg.gcd_eq_one
    rwa [hgy, hgx]
  have hpos : 0 < y / g := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)) hg
  have hbound : p + 1 ≤ x / g := by
    have := hmod.add_le_of_lt hdiv
    omega
  calc
    (p + 1) * x.gcd y = g * (p + 1) := Nat.mul_comm _ _
    _ ≤ g * (x / g) := Nat.mul_le_mul_left _ hbound
    _ = x := hgx

private theorem residue (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hp : p.Prime)
    (hcard : p ≤ A.card)
    (hval : ∀ x ∈ A, ∀ y ∈ A, x.factorization p = y.factorization p) :
    ∃ a ∈ A, ∃ b ∈ A, (p + 1) * a.gcd b ≤ a := by
  have hA : A.Nonempty := Finset.card_pos.mp (hp.pos.trans_le hcard)
  obtain ⟨z, hz⟩ := hA
  let s := p ^ z.factorization p
  let u := fun x : ℕ => x / s
  have hs : 0 < s := pow_pos hp.pos _
  have hx0 {x : ℕ} (hx : x ∈ A) : x ≠ 0 := fun he => h0 (he ▸ hx)
  have hrepr {x : ℕ} (hx : x ∈ A) : s * u x = x := by
    have : s = p ^ x.factorization p := by simp only [s, hval z hz x hx]
    simpa [u, this] using Nat.ordProj_mul_ordCompl_eq_self x p
  have hnot {x : ℕ} (hx : x ∈ A) : ¬ p ∣ u x := by
    have : s = p ^ x.factorization p := by simp only [s, hval z hz x hx]
    simpa [u, this] using Nat.not_dvd_ordCompl hp (hx0 hx)
  let f := fun x : ℕ => u x % p
  have hmap : Set.MapsTo f (↑A) (↑(Finset.Ico 1 p)) := by
    intro x hx
    apply Finset.mem_Ico.mpr
    exact ⟨Nat.one_le_iff_ne_zero.mpr (fun he => hnot hx (Nat.dvd_iff_mod_eq_zero.mpr he)), Nat.mod_lt _ hp.pos⟩
  have hlt : (Finset.Ico 1 p).card < A.card := by
    rw [Nat.card_Ico]
    have := hp.pos
    omega
  obtain ⟨x, hx, y, hy, hne, hmod⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
  have hu0 {x : ℕ} (hx : x ∈ A) : 0 < u x := by
    by_contra hn
    have hu : u x = 0 := Nat.eq_zero_of_not_pos hn
    have he := hrepr hx
    rw [hu, mul_zero] at he
    exact hx0 hx he.symm
  have huinj : u x ≠ u y := by
    intro he
    apply hne
    calc
      x = s * u x := (hrepr hx).symm
      _ = s * u y := by rw [he]
      _ = y := hrepr hy
  have hbound {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hlt : u y < u x)
      (he : f y = f x) : (p + 1) * x.gcd y ≤ x := by
    have hm : u y ≡ u x [MOD p] := he
    have hb := bound hp (hu0 hy) hlt hm (hnot hx)
    calc
      (p + 1) * x.gcd y = s * ((p + 1) * (u x).gcd (u y)) := by
        have hg : x.gcd y = s * (u x).gcd (u y) := by
          calc
            x.gcd y = (s * u x).gcd (s * u y) := by rw [hrepr hx, hrepr hy]
            _ = _ := Nat.gcd_mul_left _ _ _
        rw [hg]
        ring
      _ ≤ s * u x := Nat.mul_le_mul_left _ hb
      _ = x := hrepr hx
  rcases lt_or_gt_of_ne huinj with h | h
  · exact ⟨y, hy, x, hx, hbound hy hx h hmod⟩
  · exact ⟨x, hx, y, hy, hbound hx hy h hmod.symm⟩

end Erdos402Residue

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R3_H2_R1.H2 := by
  exact Erdos402Residue.residue
