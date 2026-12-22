import OMAReductions.R_oeis_a275083_R1

/-!
Close the scale-divisible part of the positive-representation direction
for A275083. The multipliers 8, 125, and 729 are cubes and sums of two
squares. They preserve representations, and every listed exception
has an explicit representation after each scaling.
Source: https://oeis.org/A275083
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a275083_R1_H1_R1

open OMA.S_oeis_a275083

private theorem scale {d c a b n : ℕ} (hc : d = c ^ 3)
    (hab : d = a ^ 2 + b ^ 2) (h : Rep n) : Rep (d * n) := by
  obtain ⟨x,y,z,rfl⟩ := h
  have hc' : (d : ℤ) = (c : ℤ)^3 := by exact_mod_cast hc
  have hab' : (d : ℤ) = (a : ℤ)^2 + (b : ℤ)^2 := by exact_mod_cast hab
  by_cases hle : a*z ≤ b*y
  · refine ⟨c*x, a*y+b*z, b*y-a*z, ?_⟩
    zify [hle]
    linear_combination (x : ℤ)^3 * hc' + ((y : ℤ)^2 + (z : ℤ)^2) * hab'
  · have hle' : b*y ≤ a*z := by omega
    refine ⟨c*x, a*y+b*z, a*z-b*y, ?_⟩
    zify [hle']
    linear_combination (x : ℤ)^3 * hc' + ((y : ℤ)^2 + (z : ℤ)^2) * hab'

private structure Row where
  n : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

private theorem replay (d : ℕ) (rs : List Row)
    (cover : (rs.map Row.n).toFinset = known)
    (check : rs.all (fun t => decide (d*t.n = t.x^3 + t.y^2 + t.z^2)) = true)
    {n : ℕ} (hn : n ∈ known) : Rep (d*n) := by
  have hmem : n ∈ rs.map Row.n := by
    simpa only [← cover, List.mem_toFinset] using hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
  exact ⟨t.x, t.y, t.z, of_decide_eq_true (List.all_eq_true.mp check t ht)⟩

private def rows8 : List Row := [
  ⟨120, 7, 16, 19⟩, ⟨312, 7, 28, 37⟩, ⟨813, 7, 44, 65⟩,
  ⟨2136, 7, 19, 128⟩, ⟨2680, 7, 19, 144⟩, ⟨3224, 3, 22, 159⟩,
  ⟨4404, 19, 22, 167⟩, ⟨5340, 11, 58, 195⟩, ⟨6420, 7, 29, 224⟩,
  ⟨10060, 31, 8, 225⟩, ⟨11320, 3, 202, 223⟩, ⟨11824, 3, 113, 286⟩,
  ⟨14008, 7, 205, 264⟩, ⟨15856, 7, 51, 352⟩, ⟨26544, 11, 114, 445⟩,
  ⟨28804, 7, 317, 360⟩, ⟨34392, 31, 137, 476⟩, ⟨47984, 11, 275, 554⟩
]

private def rows125 : List Row := [
  ⟨120, 2, 76, 96⟩, ⟨312, 2, 24, 196⟩, ⟨813, 4, 205, 244⟩,
  ⟨2136, 11, 50, 513⟩, ⟨2680, 3, 203, 542⟩, ⟨3224, 3, 213, 598⟩,
  ⟨4404, 11, 337, 660⟩, ⟨5340, 7, 454, 679⟩, ⟨6420, 4, 610, 656⟩,
  ⟨10060, 22, 624, 926⟩, ⟨11320, 18, 212, 1168⟩, ⟨11824, 7, 296, 1179⟩,
  ⟨14008, 7, 871, 996⟩, ⟨15856, 18, 278, 1378⟩, ⟨26544, 23, 688, 1683⟩,
  ⟨28804, 3, 413, 1852⟩, ⟨34392, 11, 113, 2070⟩, ⟨47984, 26, 518, 2390⟩
]

private def rows729 : List Row := [
  ⟨120, 19, 190, 211⟩, ⟨312, 7, 23, 476⟩, ⟨813, 5, 386, 666⟩,
  ⟨2136, 34, 4, 1232⟩, ⟨2680, 7, 136, 1391⟩, ⟨3224, 2, 692, 1368⟩,
  ⟨4404, 19, 56, 1789⟩, ⟨5340, 2, 586, 1884⟩, ⟨6420, 19, 589, 2080⟩,
  ⟨10060, 7, 994, 2519⟩, ⟨11320, 7, 1169, 2624⟩, ⟨11824, 7, 1192, 2683⟩,
  ⟨14008, 10, 1376, 2884⟩, ⟨15856, 7, 1091, 3220⟩, ⟨26544, 2, 1698, 4058⟩,
  ⟨28804, 4, 664, 4534⟩, ⟨34392, 7, 376, 4993⟩, ⟨47984, 7, 3203, 4972⟩
]

private theorem scale_or_known {d n : ℕ} (hd : d = 8 ∨ d = 125 ∨ d = 729)
    (h : Rep n ∨ n ∈ known) : Rep (d*n) := by
  rcases hd with hd | hd | hd
  · subst d
    exact h.elim (scale (c:=2) (a:=2) (b:=2) (by decide) (by decide))
      (replay 8 rows8 (by decide) (by decide))
  · subst d
    exact h.elim (scale (c:=5) (a:=2) (b:=11) (by decide) (by decide))
      (replay 125 rows125 (by decide) (by decide))
  · subst d
    exact h.elim (scale (c:=9) (a:=27) (b:=0) (by decide) (by decide))
      (replay 729 rows729 (by decide) (by decide))

private theorem represent (core : ∀ n : ℕ, 0 < n → (n % 4 = 0 ∨ n % 4 = 1) → n ∉ known →
  ¬ (8 ∣ n ∧ ((n / 8) % 4 = 0 ∨ (n / 8) % 4 = 1)) →
  ¬ 125 ∣ n → ¬ 729 ∣ n → Rep n) (n : ℕ) (hn : 0 < n)
    (hr : n % 4 = 0 ∨ n % 4 = 1) (hk : n ∉ known) : Rep n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have descend {d m : ℕ} (hd : d = 8 ∨ d = 125 ∨ d = 729)
        (hm : 0 < m) (hmn : m < n) (he : n = d * m)
        (hg : m % 4 = 0 ∨ m % 4 = 1) : Rep n := by
      rw [he]
      apply scale_or_known hd
      by_cases hmK : m ∈ known
      · exact Or.inr hmK
      · exact Or.inl (ih m hmn hm hg hmK)
    by_cases h8 : 8 ∣ n ∧ ((n / 8) % 4 = 0 ∨ (n / 8) % 4 = 1)
    · exact descend (d:=8) (m:=n/8) (Or.inl rfl)
        (by omega) (by omega) (by omega) h8.2
    by_cases h125 : 125 ∣ n
    · exact descend (d:=125) (m:=n/125) (Or.inr (Or.inl rfl))
        (by omega) (by omega) (by omega) (by omega)
    by_cases h729 : 729 ∣ n
    · exact descend (d:=729) (m:=n/729) (Or.inr (Or.inr rfl))
        (by omega) (by omega) (by omega) (by omega)
    exact core n hn hr hk h8 h125 h729

/-- The listed exceptions are genuinely unrepresented. -/
def H1 : Prop := ∀ n : ℕ, n ∈ known → ¬ Rep n

/-- Represent only the indices that cannot descend by a certified multiplier. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → (n % 4 = 0 ∨ n % 4 = 1) → n ∉ known →
  ¬ (8 ∣ n ∧ ((n / 8) % 4 = 0 ∨ (n / 8) % 4 = 1)) →
  ¬ 125 ∣ n → ¬ 729 ∣ n → Rep n

theorem main : H1 → H2 → OMA.R_oeis_a275083_R1.H1 := by
  intro exceptions core n hn hr
  constructor
  · intro h
    by_contra hk
    exact h (represent core n hn hr hk)
  · exact exceptions n

end OMA.R_oeis_a275083_R1_H1_R1

