import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R1

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H3.R1.H3: each subclass r (mod 16384) descends: T^[k] (2^k * x + r) = 3^t * x + T^[k] r.
-- Credit: @tugayabdulla

open Function

private lemma descend {T : ℕ → ℕ}
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (k c r n : ℕ) (hn : 2048 < n) (hmod : n % 16384 = r)
    (hk : 2 ^ k * c = 16384) (hlt : T^[k] r < r)
    (hgt : T^[k] (2 ^ k + r) < 2 ^ k + T^[k] r) :
    ∃ j, T^[j] n < n := by
  obtain ⟨a, ha⟩ :=
    OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine T hT k r
  have h1 : T^[k] (2 ^ k + r) = a + T^[k] r := by simpa using ha 1
  have halt : a < 2 ^ k := by omega
  refine ⟨k, ?_⟩
  have hq : n = 16384 * (n / 16384) + r := by omega
  have hn' : n = 2 ^ k * (c * (n / 16384)) + r := by
    conv_lhs => rw [hq]
    rw [← hk]
    ring
  rw [hn', ha]
  have hmul : a * (c * (n / 16384)) ≤ 2 ^ k * (c * (n / 16384)) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt halt)
  omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  simp only [OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R1.H3]
  intro n hn hmem
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  change ∃ k, T^[k] n < n
  have hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := fun x => rfl
  let L : List (ℕ × ℕ) := [(13, 4223), (13, 12415), (13, 191), (13, 1215), (12, 2239), (12, 6335), (13, 8383), (13, 9407), (12, 10431), (12, 14527), (13, 1247), (13, 2271), (12, 3295), (12, 7391), (13, 9439), (13, 10463), (12, 11487), (12, 15583), (13, 255), (13, 8447), (13, 5439), (13, 13631), (12, 383), (13, 2431), (13, 3455), (12, 4479), (12, 8575), (13, 10623), (13, 11647), (12, 12671), (13, 6559), (13, 14751), (13, 3551), (13, 11743), (13, 543), (13, 1567), (12, 2591), (12, 6687), (13, 8735), (13, 9759), (12, 10783), (12, 14879), (13, 6815), (13, 15007), (13, 1727), (13, 9919), (13, 799), (12, 1823), (12, 5919), (13, 7967), (13, 8991), (12, 10015), (12, 14111), (13, 16159), (12, 1855), (13, 3903), (13, 4927), (12, 5951), (12, 10047), (13, 12095), (13, 13119), (12, 14143), (13, 3967), (13, 12159), (12, 2975), (13, 5023), (13, 6047), (12, 7071), (12, 11167), (13, 13215), (13, 14239), (12, 15263), (13, 1983), (13, 10175), (13, 2015), (13, 3039), (12, 4063), (12, 8159), (13, 10207), (13, 11231), (12, 12255), (12, 16351)]
  have hgood : ∀ p ∈ L, T^[p.1] p.2 < p.2 ∧
      T^[p.1] (2 ^ p.1 + p.2) < 2 ^ p.1 + T^[p.1] p.2 ∧ 2 ^ p.1 * (16384 / 2 ^ p.1) = 16384 := by
    decide +kernel
  have hmem' : n % 16384 ∈ L.map (·.2) := by simpa [L] using hmem
  obtain ⟨p, hp, hp2⟩ := List.mem_map.mp hmem'
  obtain ⟨hlt, hgt, hk⟩ := hgood p hp
  exact descend hT p.1 (16384 / 2 ^ p.1) p.2 n hn hp2.symm hk hlt hgt
