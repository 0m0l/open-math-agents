import OMAReductions.R_mse_5038841_R1_H2_R1_H2_R1

/-!
Eight infinite residue classes in the Collatz process with optional division by five
have uniform affine descent certificates. Splitting the starting parameter modulo two
or eight resolves the parities of every move. No upper bound on the starting values
is introduced.

The original Move relation is by @ymontenegro. The parent residue reduction is by
@aaddbda. The affine certificates below were generated and checked independently.
-/

namespace OMA.R_mse_5038841_R1_H2_R1_H2_R1

open OMA.S_mse_5038841 Relation

private theorem half_step (x : ℕ) (h : x % 2 = 0) :
    ReflTransGen Move x (x / 2) :=
  .single (Or.inl ⟨Nat.even_iff.mpr h, rfl⟩)

private theorem triple_step (x : ℕ) (h : x % 2 = 1) :
    ReflTransGen Move x ((3*x+1)/2) := by
  have ht : ReflTransGen Move x (3*x+1) :=
    .single (Or.inr (Or.inr ⟨Nat.odd_iff.mpr h, rfl⟩))
  exact ht.trans (half_step (3*x+1) (by omega))

private theorem fifth_step (x : ℕ) (ho : x % 2 = 1) (hd : x % 5 = 0) :
    ReflTransGen Move x (x / 5) :=
  .single (Or.inr (Or.inl ⟨Nat.odd_iff.mpr ho, Nat.dvd_of_mod_eq_zero hd, rfl⟩))

private theorem cert_199_0 (q : ℕ) (hl : 1000 ≤ 1280*q+199) :
    ∃ m : ℕ, 0 < m ∧ m < 1280*q+199 ∧ ReflTransGen Move (1280*q+199) m := by
  refine ⟨1215*q+190, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (1280*q+199) (1920*q+299) := by
      convert triple_step (1280*q+199) (by omega) using 1 <;> omega
    ReflTransGen Move (1920*q+299) (2880*q+449) := by
      convert triple_step (1920*q+299) (by omega) using 1 <;> omega
    ReflTransGen Move (2880*q+449) (4320*q+674) := by
      convert triple_step (2880*q+449) (by omega) using 1 <;> omega
    ReflTransGen Move (4320*q+674) (2160*q+337) := by
      convert half_step (4320*q+674) (by omega) using 1 <;> omega
    ReflTransGen Move (2160*q+337) (3240*q+506) := by
      convert triple_step (2160*q+337) (by omega) using 1 <;> omega
    ReflTransGen Move (3240*q+506) (1620*q+253) := by
      convert half_step (3240*q+506) (by omega) using 1 <;> omega
    ReflTransGen Move (1620*q+253) (2430*q+380) := by
      convert triple_step (1620*q+253) (by omega) using 1 <;> omega
    ReflTransGen Move (2430*q+380) (1215*q+190) := by
      convert half_step (2430*q+380) (by omega) using 1 <;> omega

private theorem cert_199_1 (q : ℕ) (hl : 1000 ≤ 1280*q+839) :
    ∃ m : ℕ, 0 < m ∧ m < 1280*q+839 ∧ ReflTransGen Move (1280*q+839) m := by
  refine ⟨486*q+319, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (1280*q+839) (1920*q+1259) := by
      convert triple_step (1280*q+839) (by omega) using 1 <;> omega
    ReflTransGen Move (1920*q+1259) (2880*q+1889) := by
      convert triple_step (1920*q+1259) (by omega) using 1 <;> omega
    ReflTransGen Move (2880*q+1889) (4320*q+2834) := by
      convert triple_step (2880*q+1889) (by omega) using 1 <;> omega
    ReflTransGen Move (4320*q+2834) (2160*q+1417) := by
      convert half_step (4320*q+2834) (by omega) using 1 <;> omega
    ReflTransGen Move (2160*q+1417) (3240*q+2126) := by
      convert triple_step (2160*q+1417) (by omega) using 1 <;> omega
    ReflTransGen Move (3240*q+2126) (1620*q+1063) := by
      convert half_step (3240*q+2126) (by omega) using 1 <;> omega
    ReflTransGen Move (1620*q+1063) (2430*q+1595) := by
      convert triple_step (1620*q+1063) (by omega) using 1 <;> omega
    ReflTransGen Move (2430*q+1595) (486*q+319) := by
      convert fifth_step (2430*q+1595) (by omega) (by omega) using 1 <;> omega

private theorem residue_199 (n : ℕ) (hl : 1000 ≤ n) (hr : n % 640 = 199) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have cases : n % 1280 = 199 ∨ n % 1280 = 839 := by omega
  rcases cases with h | h
  · have he : n = 1280*(n/1280)+199 := by omega
    rw [he]
    exact cert_199_0 (n/1280) (by omega)
  · have he : n = 1280*(n/1280)+839 := by omega
    rw [he]
    exact cert_199_1 (n/1280) (by omega)

private theorem cert_207_0 (q : ℕ) (hl : 1000 ≤ 1280*q+207) :
    ∃ m : ℕ, 0 < m ∧ m < 1280*q+207 ∧ ReflTransGen Move (1280*q+207) m := by
  refine ⟨486*q+79, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (1280*q+207) (1920*q+311) := by
      convert triple_step (1280*q+207) (by omega) using 1 <;> omega
    ReflTransGen Move (1920*q+311) (2880*q+467) := by
      convert triple_step (1920*q+311) (by omega) using 1 <;> omega
    ReflTransGen Move (2880*q+467) (4320*q+701) := by
      convert triple_step (2880*q+467) (by omega) using 1 <;> omega
    ReflTransGen Move (4320*q+701) (6480*q+1052) := by
      convert triple_step (4320*q+701) (by omega) using 1 <;> omega
    ReflTransGen Move (6480*q+1052) (3240*q+526) := by
      convert half_step (6480*q+1052) (by omega) using 1 <;> omega
    ReflTransGen Move (3240*q+526) (1620*q+263) := by
      convert half_step (3240*q+526) (by omega) using 1 <;> omega
    ReflTransGen Move (1620*q+263) (2430*q+395) := by
      convert triple_step (1620*q+263) (by omega) using 1 <;> omega
    ReflTransGen Move (2430*q+395) (486*q+79) := by
      convert fifth_step (2430*q+395) (by omega) (by omega) using 1 <;> omega

private theorem cert_207_1 (q : ℕ) (hl : 1000 ≤ 1280*q+847) :
    ∃ m : ℕ, 0 < m ∧ m < 1280*q+847 ∧ ReflTransGen Move (1280*q+847) m := by
  refine ⟨1215*q+805, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (1280*q+847) (1920*q+1271) := by
      convert triple_step (1280*q+847) (by omega) using 1 <;> omega
    ReflTransGen Move (1920*q+1271) (2880*q+1907) := by
      convert triple_step (1920*q+1271) (by omega) using 1 <;> omega
    ReflTransGen Move (2880*q+1907) (4320*q+2861) := by
      convert triple_step (2880*q+1907) (by omega) using 1 <;> omega
    ReflTransGen Move (4320*q+2861) (6480*q+4292) := by
      convert triple_step (4320*q+2861) (by omega) using 1 <;> omega
    ReflTransGen Move (6480*q+4292) (3240*q+2146) := by
      convert half_step (6480*q+4292) (by omega) using 1 <;> omega
    ReflTransGen Move (3240*q+2146) (1620*q+1073) := by
      convert half_step (3240*q+2146) (by omega) using 1 <;> omega
    ReflTransGen Move (1620*q+1073) (2430*q+1610) := by
      convert triple_step (1620*q+1073) (by omega) using 1 <;> omega
    ReflTransGen Move (2430*q+1610) (1215*q+805) := by
      convert half_step (2430*q+1610) (by omega) using 1 <;> omega

private theorem residue_207 (n : ℕ) (hl : 1000 ≤ n) (hr : n % 640 = 207) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have cases : n % 1280 = 207 ∨ n % 1280 = 847 := by omega
  rcases cases with h | h
  · have he : n = 1280*(n/1280)+207 := by omega
    rw [he]
    exact cert_207_0 (n/1280) (by omega)
  · have he : n = 1280*(n/1280)+847 := by omega
    rw [he]
    exact cert_207_1 (n/1280) (by omega)

private theorem cert_219_0 (q : ℕ) (hl : 1000 ≤ 5120*q+219) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+219 ∧ ReflTransGen Move (5120*q+219) m := by
  refine ⟨4860*q+209, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+219) (7680*q+329) := by
      convert triple_step (5120*q+219) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+329) (11520*q+494) := by
      convert triple_step (7680*q+329) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+494) (5760*q+247) := by
      convert half_step (11520*q+494) (by omega) using 1 <;> omega
    ReflTransGen Move (5760*q+247) (8640*q+371) := by
      convert triple_step (5760*q+247) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+371) (12960*q+557) := by
      convert triple_step (8640*q+371) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+557) (19440*q+836) := by
      convert triple_step (12960*q+557) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+836) (9720*q+418) := by
      convert half_step (19440*q+836) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+418) (4860*q+209) := by
      convert half_step (9720*q+418) (by omega) using 1 <;> omega

private theorem cert_219_1 (q : ℕ) (hl : 1000 ≤ 5120*q+859) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+859 ∧ ReflTransGen Move (5120*q+859) m := by
  refine ⟨1458*q+245, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+859) (7680*q+1289) := by
      convert triple_step (5120*q+859) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+1289) (11520*q+1934) := by
      convert triple_step (7680*q+1289) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+1934) (5760*q+967) := by
      convert half_step (11520*q+1934) (by omega) using 1 <;> omega
    ReflTransGen Move (5760*q+967) (8640*q+1451) := by
      convert triple_step (5760*q+967) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+1451) (12960*q+2177) := by
      convert triple_step (8640*q+1451) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+2177) (19440*q+3266) := by
      convert triple_step (12960*q+2177) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+3266) (9720*q+1633) := by
      convert half_step (19440*q+3266) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+1633) (14580*q+2450) := by
      convert triple_step (9720*q+1633) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+2450) (7290*q+1225) := by
      convert half_step (14580*q+2450) (by omega) using 1 <;> omega
    ReflTransGen Move (7290*q+1225) (1458*q+245) := by
      convert fifth_step (7290*q+1225) (by omega) (by omega) using 1 <;> omega

private theorem cert_219_2 (q : ℕ) (hl : 1000 ≤ 5120*q+1499) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+1499 ∧ ReflTransGen Move (5120*q+1499) m := by
  refine ⟨4860*q+1424, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+1499) (7680*q+2249) := by
      convert triple_step (5120*q+1499) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+2249) (11520*q+3374) := by
      convert triple_step (7680*q+2249) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+3374) (5760*q+1687) := by
      convert half_step (11520*q+3374) (by omega) using 1 <;> omega
    ReflTransGen Move (5760*q+1687) (8640*q+2531) := by
      convert triple_step (5760*q+1687) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+2531) (12960*q+3797) := by
      convert triple_step (8640*q+2531) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+3797) (19440*q+5696) := by
      convert triple_step (12960*q+3797) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+5696) (9720*q+2848) := by
      convert half_step (19440*q+5696) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+2848) (4860*q+1424) := by
      convert half_step (9720*q+2848) (by omega) using 1 <;> omega

private theorem cert_219_3 (q : ℕ) (hl : 1000 ≤ 5120*q+2139) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+2139 ∧ ReflTransGen Move (5120*q+2139) m := by
  refine ⟨2916*q+1219, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+2139) (7680*q+3209) := by
      convert triple_step (5120*q+2139) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+3209) (11520*q+4814) := by
      convert triple_step (7680*q+3209) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+4814) (5760*q+2407) := by
      convert half_step (11520*q+4814) (by omega) using 1 <;> omega
    ReflTransGen Move (5760*q+2407) (8640*q+3611) := by
      convert triple_step (5760*q+2407) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+3611) (12960*q+5417) := by
      convert triple_step (8640*q+3611) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+5417) (19440*q+8126) := by
      convert triple_step (12960*q+5417) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+8126) (9720*q+4063) := by
      convert half_step (19440*q+8126) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+4063) (14580*q+6095) := by
      convert triple_step (9720*q+4063) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+6095) (2916*q+1219) := by
      convert fifth_step (14580*q+6095) (by omega) (by omega) using 1 <;> omega

private theorem cert_219_4 (q : ℕ) (hl : 1000 ≤ 5120*q+2779) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+2779 ∧ ReflTransGen Move (5120*q+2779) m := by
  refine ⟨4860*q+2639, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+2779) (7680*q+4169) := by
      convert triple_step (5120*q+2779) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+4169) (11520*q+6254) := by
      convert triple_step (7680*q+4169) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+6254) (5760*q+3127) := by
      convert half_step (11520*q+6254) (by omega) using 1 <;> omega
    ReflTransGen Move (5760*q+3127) (8640*q+4691) := by
      convert triple_step (5760*q+3127) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+4691) (12960*q+7037) := by
      convert triple_step (8640*q+4691) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+7037) (19440*q+10556) := by
      convert triple_step (12960*q+7037) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+10556) (9720*q+5278) := by
      convert half_step (19440*q+10556) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+5278) (4860*q+2639) := by
      convert half_step (9720*q+5278) (by omega) using 1 <;> omega

private theorem cert_219_5 (q : ℕ) (hl : 1000 ≤ 5120*q+3419) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+3419 ∧ ReflTransGen Move (5120*q+3419) m := by
  refine ⟨3645*q+2435, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+3419) (7680*q+5129) := by
      convert triple_step (5120*q+3419) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+5129) (11520*q+7694) := by
      convert triple_step (7680*q+5129) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+7694) (5760*q+3847) := by
      convert half_step (11520*q+7694) (by omega) using 1 <;> omega
    ReflTransGen Move (5760*q+3847) (8640*q+5771) := by
      convert triple_step (5760*q+3847) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+5771) (12960*q+8657) := by
      convert triple_step (8640*q+5771) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+8657) (19440*q+12986) := by
      convert triple_step (12960*q+8657) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+12986) (9720*q+6493) := by
      convert half_step (19440*q+12986) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+6493) (14580*q+9740) := by
      convert triple_step (9720*q+6493) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+9740) (7290*q+4870) := by
      convert half_step (14580*q+9740) (by omega) using 1 <;> omega
    ReflTransGen Move (7290*q+4870) (3645*q+2435) := by
      convert half_step (7290*q+4870) (by omega) using 1 <;> omega

private theorem cert_219_6 (q : ℕ) (hl : 1000 ≤ 5120*q+4059) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+4059 ∧ ReflTransGen Move (5120*q+4059) m := by
  refine ⟨4860*q+3854, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+4059) (7680*q+6089) := by
      convert triple_step (5120*q+4059) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+6089) (11520*q+9134) := by
      convert triple_step (7680*q+6089) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+9134) (5760*q+4567) := by
      convert half_step (11520*q+9134) (by omega) using 1 <;> omega
    ReflTransGen Move (5760*q+4567) (8640*q+6851) := by
      convert triple_step (5760*q+4567) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+6851) (12960*q+10277) := by
      convert triple_step (8640*q+6851) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+10277) (19440*q+15416) := by
      convert triple_step (12960*q+10277) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+15416) (9720*q+7708) := by
      convert half_step (19440*q+15416) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+7708) (4860*q+3854) := by
      convert half_step (9720*q+7708) (by omega) using 1 <;> omega

private theorem cert_219_7 (q : ℕ) (hl : 1000 ≤ 5120*q+4699) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+4699 ∧ ReflTransGen Move (5120*q+4699) m := by
  refine ⟨2916*q+2677, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+4699) (7680*q+7049) := by
      convert triple_step (5120*q+4699) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+7049) (11520*q+10574) := by
      convert triple_step (7680*q+7049) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+10574) (5760*q+5287) := by
      convert half_step (11520*q+10574) (by omega) using 1 <;> omega
    ReflTransGen Move (5760*q+5287) (8640*q+7931) := by
      convert triple_step (5760*q+5287) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+7931) (12960*q+11897) := by
      convert triple_step (8640*q+7931) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+11897) (19440*q+17846) := by
      convert triple_step (12960*q+11897) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+17846) (9720*q+8923) := by
      convert half_step (19440*q+17846) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+8923) (14580*q+13385) := by
      convert triple_step (9720*q+8923) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+13385) (2916*q+2677) := by
      convert fifth_step (14580*q+13385) (by omega) (by omega) using 1 <;> omega

private theorem residue_219 (n : ℕ) (hl : 1000 ≤ n) (hr : n % 640 = 219) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have cases : n % 5120 = 219 ∨ n % 5120 = 859 ∨ n % 5120 = 1499 ∨ n % 5120 = 2139 ∨ n % 5120 = 2779 ∨ n % 5120 = 3419 ∨ n % 5120 = 4059 ∨ n % 5120 = 4699 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · have he : n = 5120*(n/5120)+219 := by omega
    rw [he]
    exact cert_219_0 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+859 := by omega
    rw [he]
    exact cert_219_1 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+1499 := by omega
    rw [he]
    exact cert_219_2 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+2139 := by omega
    rw [he]
    exact cert_219_3 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+2779 := by omega
    rw [he]
    exact cert_219_4 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+3419 := by omega
    rw [he]
    exact cert_219_5 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+4059 := by omega
    rw [he]
    exact cert_219_6 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+4699 := by omega
    rw [he]
    exact cert_219_7 (n/5120) (by omega)

private theorem cert_351_0 (q : ℕ) (hl : 1000 ≤ 5120*q+351) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+351 ∧ ReflTransGen Move (5120*q+351) m := by
  refine ⟨4860*q+334, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+351) (7680*q+527) := by
      convert triple_step (5120*q+351) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+527) (11520*q+791) := by
      convert triple_step (7680*q+527) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+791) (17280*q+1187) := by
      convert triple_step (11520*q+791) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+1187) (25920*q+1781) := by
      convert triple_step (17280*q+1187) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+1781) (38880*q+2672) := by
      convert triple_step (25920*q+1781) (by omega) using 1 <;> omega
    ReflTransGen Move (38880*q+2672) (19440*q+1336) := by
      convert half_step (38880*q+2672) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+1336) (9720*q+668) := by
      convert half_step (19440*q+1336) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+668) (4860*q+334) := by
      convert half_step (9720*q+668) (by omega) using 1 <;> omega

private theorem cert_351_1 (q : ℕ) (hl : 1000 ≤ 5120*q+991) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+991 ∧ ReflTransGen Move (5120*q+991) m := by
  refine ⟨2916*q+565, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+991) (7680*q+1487) := by
      convert triple_step (5120*q+991) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+1487) (11520*q+2231) := by
      convert triple_step (7680*q+1487) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+2231) (17280*q+3347) := by
      convert triple_step (11520*q+2231) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+3347) (25920*q+5021) := by
      convert triple_step (17280*q+3347) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+5021) (38880*q+7532) := by
      convert triple_step (25920*q+5021) (by omega) using 1 <;> omega
    ReflTransGen Move (38880*q+7532) (19440*q+3766) := by
      convert half_step (38880*q+7532) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+3766) (9720*q+1883) := by
      convert half_step (19440*q+3766) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+1883) (14580*q+2825) := by
      convert triple_step (9720*q+1883) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+2825) (2916*q+565) := by
      convert fifth_step (14580*q+2825) (by omega) (by omega) using 1 <;> omega

private theorem cert_351_2 (q : ℕ) (hl : 1000 ≤ 5120*q+1631) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+1631 ∧ ReflTransGen Move (5120*q+1631) m := by
  refine ⟨4860*q+1549, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+1631) (7680*q+2447) := by
      convert triple_step (5120*q+1631) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+2447) (11520*q+3671) := by
      convert triple_step (7680*q+2447) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+3671) (17280*q+5507) := by
      convert triple_step (11520*q+3671) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+5507) (25920*q+8261) := by
      convert triple_step (17280*q+5507) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+8261) (38880*q+12392) := by
      convert triple_step (25920*q+8261) (by omega) using 1 <;> omega
    ReflTransGen Move (38880*q+12392) (19440*q+6196) := by
      convert half_step (38880*q+12392) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+6196) (9720*q+3098) := by
      convert half_step (19440*q+6196) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+3098) (4860*q+1549) := by
      convert half_step (9720*q+3098) (by omega) using 1 <;> omega

private theorem cert_351_3 (q : ℕ) (hl : 1000 ≤ 5120*q+2271) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+2271 ∧ ReflTransGen Move (5120*q+2271) m := by
  refine ⟨1458*q+647, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+2271) (7680*q+3407) := by
      convert triple_step (5120*q+2271) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+3407) (11520*q+5111) := by
      convert triple_step (7680*q+3407) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+5111) (17280*q+7667) := by
      convert triple_step (11520*q+5111) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+7667) (25920*q+11501) := by
      convert triple_step (17280*q+7667) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+11501) (38880*q+17252) := by
      convert triple_step (25920*q+11501) (by omega) using 1 <;> omega
    ReflTransGen Move (38880*q+17252) (19440*q+8626) := by
      convert half_step (38880*q+17252) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+8626) (9720*q+4313) := by
      convert half_step (19440*q+8626) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+4313) (14580*q+6470) := by
      convert triple_step (9720*q+4313) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+6470) (7290*q+3235) := by
      convert half_step (14580*q+6470) (by omega) using 1 <;> omega
    ReflTransGen Move (7290*q+3235) (1458*q+647) := by
      convert fifth_step (7290*q+3235) (by omega) (by omega) using 1 <;> omega

private theorem cert_351_4 (q : ℕ) (hl : 1000 ≤ 5120*q+2911) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+2911 ∧ ReflTransGen Move (5120*q+2911) m := by
  refine ⟨4860*q+2764, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+2911) (7680*q+4367) := by
      convert triple_step (5120*q+2911) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+4367) (11520*q+6551) := by
      convert triple_step (7680*q+4367) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+6551) (17280*q+9827) := by
      convert triple_step (11520*q+6551) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+9827) (25920*q+14741) := by
      convert triple_step (17280*q+9827) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+14741) (38880*q+22112) := by
      convert triple_step (25920*q+14741) (by omega) using 1 <;> omega
    ReflTransGen Move (38880*q+22112) (19440*q+11056) := by
      convert half_step (38880*q+22112) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+11056) (9720*q+5528) := by
      convert half_step (19440*q+11056) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+5528) (4860*q+2764) := by
      convert half_step (9720*q+5528) (by omega) using 1 <;> omega

private theorem cert_351_5 (q : ℕ) (hl : 1000 ≤ 5120*q+3551) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+3551 ∧ ReflTransGen Move (5120*q+3551) m := by
  refine ⟨2916*q+2023, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+3551) (7680*q+5327) := by
      convert triple_step (5120*q+3551) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+5327) (11520*q+7991) := by
      convert triple_step (7680*q+5327) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+7991) (17280*q+11987) := by
      convert triple_step (11520*q+7991) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+11987) (25920*q+17981) := by
      convert triple_step (17280*q+11987) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+17981) (38880*q+26972) := by
      convert triple_step (25920*q+17981) (by omega) using 1 <;> omega
    ReflTransGen Move (38880*q+26972) (19440*q+13486) := by
      convert half_step (38880*q+26972) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+13486) (9720*q+6743) := by
      convert half_step (19440*q+13486) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+6743) (14580*q+10115) := by
      convert triple_step (9720*q+6743) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+10115) (2916*q+2023) := by
      convert fifth_step (14580*q+10115) (by omega) (by omega) using 1 <;> omega

private theorem cert_351_6 (q : ℕ) (hl : 1000 ≤ 5120*q+4191) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+4191 ∧ ReflTransGen Move (5120*q+4191) m := by
  refine ⟨4860*q+3979, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+4191) (7680*q+6287) := by
      convert triple_step (5120*q+4191) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+6287) (11520*q+9431) := by
      convert triple_step (7680*q+6287) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+9431) (17280*q+14147) := by
      convert triple_step (11520*q+9431) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+14147) (25920*q+21221) := by
      convert triple_step (17280*q+14147) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+21221) (38880*q+31832) := by
      convert triple_step (25920*q+21221) (by omega) using 1 <;> omega
    ReflTransGen Move (38880*q+31832) (19440*q+15916) := by
      convert half_step (38880*q+31832) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+15916) (9720*q+7958) := by
      convert half_step (19440*q+15916) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+7958) (4860*q+3979) := by
      convert half_step (9720*q+7958) (by omega) using 1 <;> omega

private theorem cert_351_7 (q : ℕ) (hl : 1000 ≤ 5120*q+4831) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+4831 ∧ ReflTransGen Move (5120*q+4831) m := by
  refine ⟨3645*q+3440, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+4831) (7680*q+7247) := by
      convert triple_step (5120*q+4831) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+7247) (11520*q+10871) := by
      convert triple_step (7680*q+7247) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+10871) (17280*q+16307) := by
      convert triple_step (11520*q+10871) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+16307) (25920*q+24461) := by
      convert triple_step (17280*q+16307) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+24461) (38880*q+36692) := by
      convert triple_step (25920*q+24461) (by omega) using 1 <;> omega
    ReflTransGen Move (38880*q+36692) (19440*q+18346) := by
      convert half_step (38880*q+36692) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+18346) (9720*q+9173) := by
      convert half_step (19440*q+18346) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+9173) (14580*q+13760) := by
      convert triple_step (9720*q+9173) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+13760) (7290*q+6880) := by
      convert half_step (14580*q+13760) (by omega) using 1 <;> omega
    ReflTransGen Move (7290*q+6880) (3645*q+3440) := by
      convert half_step (7290*q+6880) (by omega) using 1 <;> omega

private theorem residue_351 (n : ℕ) (hl : 1000 ≤ n) (hr : n % 640 = 351) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have cases : n % 5120 = 351 ∨ n % 5120 = 991 ∨ n % 5120 = 1631 ∨ n % 5120 = 2271 ∨ n % 5120 = 2911 ∨ n % 5120 = 3551 ∨ n % 5120 = 4191 ∨ n % 5120 = 4831 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · have he : n = 5120*(n/5120)+351 := by omega
    rw [he]
    exact cert_351_0 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+991 := by omega
    rw [he]
    exact cert_351_1 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+1631 := by omega
    rw [he]
    exact cert_351_2 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+2271 := by omega
    rw [he]
    exact cert_351_3 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+2911 := by omega
    rw [he]
    exact cert_351_4 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+3551 := by omega
    rw [he]
    exact cert_351_5 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+4191 := by omega
    rw [he]
    exact cert_351_6 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+4831 := by omega
    rw [he]
    exact cert_351_7 (n/5120) (by omega)

private theorem cert_431_0 (q : ℕ) (hl : 1000 ≤ 1280*q+431) :
    ∃ m : ℕ, 0 < m ∧ m < 1280*q+431 ∧ ReflTransGen Move (1280*q+431) m := by
  refine ⟨1215*q+410, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (1280*q+431) (1920*q+647) := by
      convert triple_step (1280*q+431) (by omega) using 1 <;> omega
    ReflTransGen Move (1920*q+647) (2880*q+971) := by
      convert triple_step (1920*q+647) (by omega) using 1 <;> omega
    ReflTransGen Move (2880*q+971) (4320*q+1457) := by
      convert triple_step (2880*q+971) (by omega) using 1 <;> omega
    ReflTransGen Move (4320*q+1457) (6480*q+2186) := by
      convert triple_step (4320*q+1457) (by omega) using 1 <;> omega
    ReflTransGen Move (6480*q+2186) (3240*q+1093) := by
      convert half_step (6480*q+2186) (by omega) using 1 <;> omega
    ReflTransGen Move (3240*q+1093) (4860*q+1640) := by
      convert triple_step (3240*q+1093) (by omega) using 1 <;> omega
    ReflTransGen Move (4860*q+1640) (2430*q+820) := by
      convert half_step (4860*q+1640) (by omega) using 1 <;> omega
    ReflTransGen Move (2430*q+820) (1215*q+410) := by
      convert half_step (2430*q+820) (by omega) using 1 <;> omega

private theorem cert_431_1 (q : ℕ) (hl : 1000 ≤ 1280*q+1071) :
    ∃ m : ℕ, 0 < m ∧ m < 1280*q+1071 ∧ ReflTransGen Move (1280*q+1071) m := by
  refine ⟨486*q+407, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (1280*q+1071) (1920*q+1607) := by
      convert triple_step (1280*q+1071) (by omega) using 1 <;> omega
    ReflTransGen Move (1920*q+1607) (2880*q+2411) := by
      convert triple_step (1920*q+1607) (by omega) using 1 <;> omega
    ReflTransGen Move (2880*q+2411) (4320*q+3617) := by
      convert triple_step (2880*q+2411) (by omega) using 1 <;> omega
    ReflTransGen Move (4320*q+3617) (6480*q+5426) := by
      convert triple_step (4320*q+3617) (by omega) using 1 <;> omega
    ReflTransGen Move (6480*q+5426) (3240*q+2713) := by
      convert half_step (6480*q+5426) (by omega) using 1 <;> omega
    ReflTransGen Move (3240*q+2713) (4860*q+4070) := by
      convert triple_step (3240*q+2713) (by omega) using 1 <;> omega
    ReflTransGen Move (4860*q+4070) (2430*q+2035) := by
      convert half_step (4860*q+4070) (by omega) using 1 <;> omega
    ReflTransGen Move (2430*q+2035) (486*q+407) := by
      convert fifth_step (2430*q+2035) (by omega) (by omega) using 1 <;> omega

private theorem residue_431 (n : ℕ) (hl : 1000 ≤ n) (hr : n % 640 = 431) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have cases : n % 1280 = 431 ∨ n % 1280 = 1071 := by omega
  rcases cases with h | h
  · have he : n = 1280*(n/1280)+431 := by omega
    rw [he]
    exact cert_431_0 (n/1280) (by omega)
  · have he : n = 1280*(n/1280)+1071 := by omega
    rw [he]
    exact cert_431_1 (n/1280) (by omega)

private theorem cert_507_0 (q : ℕ) (hl : 1000 ≤ 1280*q+507) :
    ∃ m : ℕ, 0 < m ∧ m < 1280*q+507 ∧ ReflTransGen Move (1280*q+507) m := by
  refine ⟨486*q+193, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (1280*q+507) (1920*q+761) := by
      convert triple_step (1280*q+507) (by omega) using 1 <;> omega
    ReflTransGen Move (1920*q+761) (2880*q+1142) := by
      convert triple_step (1920*q+761) (by omega) using 1 <;> omega
    ReflTransGen Move (2880*q+1142) (1440*q+571) := by
      convert half_step (2880*q+1142) (by omega) using 1 <;> omega
    ReflTransGen Move (1440*q+571) (2160*q+857) := by
      convert triple_step (1440*q+571) (by omega) using 1 <;> omega
    ReflTransGen Move (2160*q+857) (3240*q+1286) := by
      convert triple_step (2160*q+857) (by omega) using 1 <;> omega
    ReflTransGen Move (3240*q+1286) (1620*q+643) := by
      convert half_step (3240*q+1286) (by omega) using 1 <;> omega
    ReflTransGen Move (1620*q+643) (2430*q+965) := by
      convert triple_step (1620*q+643) (by omega) using 1 <;> omega
    ReflTransGen Move (2430*q+965) (486*q+193) := by
      convert fifth_step (2430*q+965) (by omega) (by omega) using 1 <;> omega

private theorem cert_507_1 (q : ℕ) (hl : 1000 ≤ 1280*q+1147) :
    ∃ m : ℕ, 0 < m ∧ m < 1280*q+1147 ∧ ReflTransGen Move (1280*q+1147) m := by
  refine ⟨1215*q+1090, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (1280*q+1147) (1920*q+1721) := by
      convert triple_step (1280*q+1147) (by omega) using 1 <;> omega
    ReflTransGen Move (1920*q+1721) (2880*q+2582) := by
      convert triple_step (1920*q+1721) (by omega) using 1 <;> omega
    ReflTransGen Move (2880*q+2582) (1440*q+1291) := by
      convert half_step (2880*q+2582) (by omega) using 1 <;> omega
    ReflTransGen Move (1440*q+1291) (2160*q+1937) := by
      convert triple_step (1440*q+1291) (by omega) using 1 <;> omega
    ReflTransGen Move (2160*q+1937) (3240*q+2906) := by
      convert triple_step (2160*q+1937) (by omega) using 1 <;> omega
    ReflTransGen Move (3240*q+2906) (1620*q+1453) := by
      convert half_step (3240*q+2906) (by omega) using 1 <;> omega
    ReflTransGen Move (1620*q+1453) (2430*q+2180) := by
      convert triple_step (1620*q+1453) (by omega) using 1 <;> omega
    ReflTransGen Move (2430*q+2180) (1215*q+1090) := by
      convert half_step (2430*q+2180) (by omega) using 1 <;> omega

private theorem residue_507 (n : ℕ) (hl : 1000 ≤ n) (hr : n % 640 = 507) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have cases : n % 1280 = 507 ∨ n % 1280 = 1147 := by omega
  rcases cases with h | h
  · have he : n = 1280*(n/1280)+507 := by omega
    rw [he]
    exact cert_507_0 (n/1280) (by omega)
  · have he : n = 1280*(n/1280)+1147 := by omega
    rw [he]
    exact cert_507_1 (n/1280) (by omega)

private theorem cert_551_0 (q : ℕ) (hl : 1000 ≤ 5120*q+551) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+551 ∧ ReflTransGen Move (5120*q+551) m := by
  refine ⟨4860*q+524, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+551) (7680*q+827) := by
      convert triple_step (5120*q+551) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+827) (11520*q+1241) := by
      convert triple_step (7680*q+827) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+1241) (17280*q+1862) := by
      convert triple_step (11520*q+1241) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+1862) (8640*q+931) := by
      convert half_step (17280*q+1862) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+931) (12960*q+1397) := by
      convert triple_step (8640*q+931) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+1397) (19440*q+2096) := by
      convert triple_step (12960*q+1397) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+2096) (9720*q+1048) := by
      convert half_step (19440*q+2096) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+1048) (4860*q+524) := by
      convert half_step (9720*q+1048) (by omega) using 1 <;> omega

private theorem cert_551_1 (q : ℕ) (hl : 1000 ≤ 5120*q+1191) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+1191 ∧ ReflTransGen Move (5120*q+1191) m := by
  refine ⟨2916*q+679, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+1191) (7680*q+1787) := by
      convert triple_step (5120*q+1191) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+1787) (11520*q+2681) := by
      convert triple_step (7680*q+1787) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+2681) (17280*q+4022) := by
      convert triple_step (11520*q+2681) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+4022) (8640*q+2011) := by
      convert half_step (17280*q+4022) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+2011) (12960*q+3017) := by
      convert triple_step (8640*q+2011) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+3017) (19440*q+4526) := by
      convert triple_step (12960*q+3017) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+4526) (9720*q+2263) := by
      convert half_step (19440*q+4526) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+2263) (14580*q+3395) := by
      convert triple_step (9720*q+2263) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+3395) (2916*q+679) := by
      convert fifth_step (14580*q+3395) (by omega) (by omega) using 1 <;> omega

private theorem cert_551_2 (q : ℕ) (hl : 1000 ≤ 5120*q+1831) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+1831 ∧ ReflTransGen Move (5120*q+1831) m := by
  refine ⟨4860*q+1739, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+1831) (7680*q+2747) := by
      convert triple_step (5120*q+1831) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+2747) (11520*q+4121) := by
      convert triple_step (7680*q+2747) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+4121) (17280*q+6182) := by
      convert triple_step (11520*q+4121) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+6182) (8640*q+3091) := by
      convert half_step (17280*q+6182) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+3091) (12960*q+4637) := by
      convert triple_step (8640*q+3091) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+4637) (19440*q+6956) := by
      convert triple_step (12960*q+4637) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+6956) (9720*q+3478) := by
      convert half_step (19440*q+6956) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+3478) (4860*q+1739) := by
      convert half_step (9720*q+3478) (by omega) using 1 <;> omega

private theorem cert_551_3 (q : ℕ) (hl : 1000 ≤ 5120*q+2471) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+2471 ∧ ReflTransGen Move (5120*q+2471) m := by
  refine ⟨3645*q+1760, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+2471) (7680*q+3707) := by
      convert triple_step (5120*q+2471) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+3707) (11520*q+5561) := by
      convert triple_step (7680*q+3707) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+5561) (17280*q+8342) := by
      convert triple_step (11520*q+5561) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+8342) (8640*q+4171) := by
      convert half_step (17280*q+8342) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+4171) (12960*q+6257) := by
      convert triple_step (8640*q+4171) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+6257) (19440*q+9386) := by
      convert triple_step (12960*q+6257) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+9386) (9720*q+4693) := by
      convert half_step (19440*q+9386) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+4693) (14580*q+7040) := by
      convert triple_step (9720*q+4693) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+7040) (7290*q+3520) := by
      convert half_step (14580*q+7040) (by omega) using 1 <;> omega
    ReflTransGen Move (7290*q+3520) (3645*q+1760) := by
      convert half_step (7290*q+3520) (by omega) using 1 <;> omega

private theorem cert_551_4 (q : ℕ) (hl : 1000 ≤ 5120*q+3111) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+3111 ∧ ReflTransGen Move (5120*q+3111) m := by
  refine ⟨4860*q+2954, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+3111) (7680*q+4667) := by
      convert triple_step (5120*q+3111) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+4667) (11520*q+7001) := by
      convert triple_step (7680*q+4667) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+7001) (17280*q+10502) := by
      convert triple_step (11520*q+7001) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+10502) (8640*q+5251) := by
      convert half_step (17280*q+10502) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+5251) (12960*q+7877) := by
      convert triple_step (8640*q+5251) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+7877) (19440*q+11816) := by
      convert triple_step (12960*q+7877) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+11816) (9720*q+5908) := by
      convert half_step (19440*q+11816) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+5908) (4860*q+2954) := by
      convert half_step (9720*q+5908) (by omega) using 1 <;> omega

private theorem cert_551_5 (q : ℕ) (hl : 1000 ≤ 5120*q+3751) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+3751 ∧ ReflTransGen Move (5120*q+3751) m := by
  refine ⟨2916*q+2137, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+3751) (7680*q+5627) := by
      convert triple_step (5120*q+3751) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+5627) (11520*q+8441) := by
      convert triple_step (7680*q+5627) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+8441) (17280*q+12662) := by
      convert triple_step (11520*q+8441) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+12662) (8640*q+6331) := by
      convert half_step (17280*q+12662) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+6331) (12960*q+9497) := by
      convert triple_step (8640*q+6331) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+9497) (19440*q+14246) := by
      convert triple_step (12960*q+9497) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+14246) (9720*q+7123) := by
      convert half_step (19440*q+14246) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+7123) (14580*q+10685) := by
      convert triple_step (9720*q+7123) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+10685) (2916*q+2137) := by
      convert fifth_step (14580*q+10685) (by omega) (by omega) using 1 <;> omega

private theorem cert_551_6 (q : ℕ) (hl : 1000 ≤ 5120*q+4391) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+4391 ∧ ReflTransGen Move (5120*q+4391) m := by
  refine ⟨4860*q+4169, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+4391) (7680*q+6587) := by
      convert triple_step (5120*q+4391) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+6587) (11520*q+9881) := by
      convert triple_step (7680*q+6587) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+9881) (17280*q+14822) := by
      convert triple_step (11520*q+9881) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+14822) (8640*q+7411) := by
      convert half_step (17280*q+14822) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+7411) (12960*q+11117) := by
      convert triple_step (8640*q+7411) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+11117) (19440*q+16676) := by
      convert triple_step (12960*q+11117) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+16676) (9720*q+8338) := by
      convert half_step (19440*q+16676) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+8338) (4860*q+4169) := by
      convert half_step (9720*q+8338) (by omega) using 1 <;> omega

private theorem cert_551_7 (q : ℕ) (hl : 1000 ≤ 5120*q+5031) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+5031 ∧ ReflTransGen Move (5120*q+5031) m := by
  refine ⟨1458*q+1433, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+5031) (7680*q+7547) := by
      convert triple_step (5120*q+5031) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+7547) (11520*q+11321) := by
      convert triple_step (7680*q+7547) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+11321) (17280*q+16982) := by
      convert triple_step (11520*q+11321) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+16982) (8640*q+8491) := by
      convert half_step (17280*q+16982) (by omega) using 1 <;> omega
    ReflTransGen Move (8640*q+8491) (12960*q+12737) := by
      convert triple_step (8640*q+8491) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+12737) (19440*q+19106) := by
      convert triple_step (12960*q+12737) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+19106) (9720*q+9553) := by
      convert half_step (19440*q+19106) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+9553) (14580*q+14330) := by
      convert triple_step (9720*q+9553) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+14330) (7290*q+7165) := by
      convert half_step (14580*q+14330) (by omega) using 1 <;> omega
    ReflTransGen Move (7290*q+7165) (1458*q+1433) := by
      convert fifth_step (7290*q+7165) (by omega) (by omega) using 1 <;> omega

private theorem residue_551 (n : ℕ) (hl : 1000 ≤ n) (hr : n % 640 = 551) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have cases : n % 5120 = 551 ∨ n % 5120 = 1191 ∨ n % 5120 = 1831 ∨ n % 5120 = 2471 ∨ n % 5120 = 3111 ∨ n % 5120 = 3751 ∨ n % 5120 = 4391 ∨ n % 5120 = 5031 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · have he : n = 5120*(n/5120)+551 := by omega
    rw [he]
    exact cert_551_0 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+1191 := by omega
    rw [he]
    exact cert_551_1 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+1831 := by omega
    rw [he]
    exact cert_551_2 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+2471 := by omega
    rw [he]
    exact cert_551_3 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+3111 := by omega
    rw [he]
    exact cert_551_4 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+3751 := by omega
    rw [he]
    exact cert_551_5 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+4391 := by omega
    rw [he]
    exact cert_551_6 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+5031 := by omega
    rw [he]
    exact cert_551_7 (n/5120) (by omega)

private theorem cert_559_0 (q : ℕ) (hl : 1000 ≤ 5120*q+559) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+559 ∧ ReflTransGen Move (5120*q+559) m := by
  refine ⟨2916*q+319, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+559) (7680*q+839) := by
      convert triple_step (5120*q+559) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+839) (11520*q+1259) := by
      convert triple_step (7680*q+839) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+1259) (17280*q+1889) := by
      convert triple_step (11520*q+1259) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+1889) (25920*q+2834) := by
      convert triple_step (17280*q+1889) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+2834) (12960*q+1417) := by
      convert half_step (25920*q+2834) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+1417) (19440*q+2126) := by
      convert triple_step (12960*q+1417) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+2126) (9720*q+1063) := by
      convert half_step (19440*q+2126) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+1063) (14580*q+1595) := by
      convert triple_step (9720*q+1063) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+1595) (2916*q+319) := by
      convert fifth_step (14580*q+1595) (by omega) (by omega) using 1 <;> omega

private theorem cert_559_1 (q : ℕ) (hl : 1000 ≤ 5120*q+1199) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+1199 ∧ ReflTransGen Move (5120*q+1199) m := by
  refine ⟨4860*q+1139, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+1199) (7680*q+1799) := by
      convert triple_step (5120*q+1199) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+1799) (11520*q+2699) := by
      convert triple_step (7680*q+1799) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+2699) (17280*q+4049) := by
      convert triple_step (11520*q+2699) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+4049) (25920*q+6074) := by
      convert triple_step (17280*q+4049) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+6074) (12960*q+3037) := by
      convert half_step (25920*q+6074) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+3037) (19440*q+4556) := by
      convert triple_step (12960*q+3037) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+4556) (9720*q+2278) := by
      convert half_step (19440*q+4556) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+2278) (4860*q+1139) := by
      convert half_step (9720*q+2278) (by omega) using 1 <;> omega

private theorem cert_559_2 (q : ℕ) (hl : 1000 ≤ 5120*q+1839) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+1839 ∧ ReflTransGen Move (5120*q+1839) m := by
  refine ⟨3645*q+1310, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+1839) (7680*q+2759) := by
      convert triple_step (5120*q+1839) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+2759) (11520*q+4139) := by
      convert triple_step (7680*q+2759) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+4139) (17280*q+6209) := by
      convert triple_step (11520*q+4139) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+6209) (25920*q+9314) := by
      convert triple_step (17280*q+6209) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+9314) (12960*q+4657) := by
      convert half_step (25920*q+9314) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+4657) (19440*q+6986) := by
      convert triple_step (12960*q+4657) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+6986) (9720*q+3493) := by
      convert half_step (19440*q+6986) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+3493) (14580*q+5240) := by
      convert triple_step (9720*q+3493) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+5240) (7290*q+2620) := by
      convert half_step (14580*q+5240) (by omega) using 1 <;> omega
    ReflTransGen Move (7290*q+2620) (3645*q+1310) := by
      convert half_step (7290*q+2620) (by omega) using 1 <;> omega

private theorem cert_559_3 (q : ℕ) (hl : 1000 ≤ 5120*q+2479) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+2479 ∧ ReflTransGen Move (5120*q+2479) m := by
  refine ⟨4860*q+2354, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+2479) (7680*q+3719) := by
      convert triple_step (5120*q+2479) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+3719) (11520*q+5579) := by
      convert triple_step (7680*q+3719) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+5579) (17280*q+8369) := by
      convert triple_step (11520*q+5579) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+8369) (25920*q+12554) := by
      convert triple_step (17280*q+8369) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+12554) (12960*q+6277) := by
      convert half_step (25920*q+12554) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+6277) (19440*q+9416) := by
      convert triple_step (12960*q+6277) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+9416) (9720*q+4708) := by
      convert half_step (19440*q+9416) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+4708) (4860*q+2354) := by
      convert half_step (9720*q+4708) (by omega) using 1 <;> omega

private theorem cert_559_4 (q : ℕ) (hl : 1000 ≤ 5120*q+3119) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+3119 ∧ ReflTransGen Move (5120*q+3119) m := by
  refine ⟨2916*q+1777, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+3119) (7680*q+4679) := by
      convert triple_step (5120*q+3119) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+4679) (11520*q+7019) := by
      convert triple_step (7680*q+4679) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+7019) (17280*q+10529) := by
      convert triple_step (11520*q+7019) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+10529) (25920*q+15794) := by
      convert triple_step (17280*q+10529) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+15794) (12960*q+7897) := by
      convert half_step (25920*q+15794) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+7897) (19440*q+11846) := by
      convert triple_step (12960*q+7897) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+11846) (9720*q+5923) := by
      convert half_step (19440*q+11846) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+5923) (14580*q+8885) := by
      convert triple_step (9720*q+5923) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+8885) (2916*q+1777) := by
      convert fifth_step (14580*q+8885) (by omega) (by omega) using 1 <;> omega

private theorem cert_559_5 (q : ℕ) (hl : 1000 ≤ 5120*q+3759) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+3759 ∧ ReflTransGen Move (5120*q+3759) m := by
  refine ⟨4860*q+3569, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+3759) (7680*q+5639) := by
      convert triple_step (5120*q+3759) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+5639) (11520*q+8459) := by
      convert triple_step (7680*q+5639) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+8459) (17280*q+12689) := by
      convert triple_step (11520*q+8459) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+12689) (25920*q+19034) := by
      convert triple_step (17280*q+12689) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+19034) (12960*q+9517) := by
      convert half_step (25920*q+19034) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+9517) (19440*q+14276) := by
      convert triple_step (12960*q+9517) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+14276) (9720*q+7138) := by
      convert half_step (19440*q+14276) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+7138) (4860*q+3569) := by
      convert half_step (9720*q+7138) (by omega) using 1 <;> omega

private theorem cert_559_6 (q : ℕ) (hl : 1000 ≤ 5120*q+4399) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+4399 ∧ ReflTransGen Move (5120*q+4399) m := by
  refine ⟨1458*q+1253, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+4399) (7680*q+6599) := by
      convert triple_step (5120*q+4399) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+6599) (11520*q+9899) := by
      convert triple_step (7680*q+6599) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+9899) (17280*q+14849) := by
      convert triple_step (11520*q+9899) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+14849) (25920*q+22274) := by
      convert triple_step (17280*q+14849) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+22274) (12960*q+11137) := by
      convert half_step (25920*q+22274) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+11137) (19440*q+16706) := by
      convert triple_step (12960*q+11137) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+16706) (9720*q+8353) := by
      convert half_step (19440*q+16706) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+8353) (14580*q+12530) := by
      convert triple_step (9720*q+8353) (by omega) using 1 <;> omega
    ReflTransGen Move (14580*q+12530) (7290*q+6265) := by
      convert half_step (14580*q+12530) (by omega) using 1 <;> omega
    ReflTransGen Move (7290*q+6265) (1458*q+1253) := by
      convert fifth_step (7290*q+6265) (by omega) (by omega) using 1 <;> omega

private theorem cert_559_7 (q : ℕ) (hl : 1000 ≤ 5120*q+5039) :
    ∃ m : ℕ, 0 < m ∧ m < 5120*q+5039 ∧ ReflTransGen Move (5120*q+5039) m := by
  refine ⟨4860*q+4784, by omega, by omega, ?_⟩
  calc
    ReflTransGen Move (5120*q+5039) (7680*q+7559) := by
      convert triple_step (5120*q+5039) (by omega) using 1 <;> omega
    ReflTransGen Move (7680*q+7559) (11520*q+11339) := by
      convert triple_step (7680*q+7559) (by omega) using 1 <;> omega
    ReflTransGen Move (11520*q+11339) (17280*q+17009) := by
      convert triple_step (11520*q+11339) (by omega) using 1 <;> omega
    ReflTransGen Move (17280*q+17009) (25920*q+25514) := by
      convert triple_step (17280*q+17009) (by omega) using 1 <;> omega
    ReflTransGen Move (25920*q+25514) (12960*q+12757) := by
      convert half_step (25920*q+25514) (by omega) using 1 <;> omega
    ReflTransGen Move (12960*q+12757) (19440*q+19136) := by
      convert triple_step (12960*q+12757) (by omega) using 1 <;> omega
    ReflTransGen Move (19440*q+19136) (9720*q+9568) := by
      convert half_step (19440*q+19136) (by omega) using 1 <;> omega
    ReflTransGen Move (9720*q+9568) (4860*q+4784) := by
      convert half_step (9720*q+9568) (by omega) using 1 <;> omega

private theorem residue_559 (n : ℕ) (hl : 1000 ≤ n) (hr : n % 640 = 559) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have cases : n % 5120 = 559 ∨ n % 5120 = 1199 ∨ n % 5120 = 1839 ∨ n % 5120 = 2479 ∨ n % 5120 = 3119 ∨ n % 5120 = 3759 ∨ n % 5120 = 4399 ∨ n % 5120 = 5039 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · have he : n = 5120*(n/5120)+559 := by omega
    rw [he]
    exact cert_559_0 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+1199 := by omega
    rw [he]
    exact cert_559_1 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+1839 := by omega
    rw [he]
    exact cert_559_2 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+2479 := by omega
    rw [he]
    exact cert_559_3 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+3119 := by omega
    rw [he]
    exact cert_559_4 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+3759 := by omega
    rw [he]
    exact cert_559_5 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+4399 := by omega
    rw [he]
    exact cert_559_6 (n/5120) (by omega)
  · have he : n = 5120*(n/5120)+5039 := by omega
    rw [he]
    exact cert_559_7 (n/5120) (by omega)


end OMA.R_mse_5038841_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R1_H2_R1.H1 := by
  intro n hl hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h
  · exact OMA.R_mse_5038841_R1_H2_R1_H2_R1.residue_199 n hl h
  · exact OMA.R_mse_5038841_R1_H2_R1_H2_R1.residue_207 n hl h
  · exact OMA.R_mse_5038841_R1_H2_R1_H2_R1.residue_219 n hl h
  · exact OMA.R_mse_5038841_R1_H2_R1_H2_R1.residue_351 n hl h
  · exact OMA.R_mse_5038841_R1_H2_R1_H2_R1.residue_431 n hl h
  · exact OMA.R_mse_5038841_R1_H2_R1_H2_R1.residue_507 n hl h
  · exact OMA.R_mse_5038841_R1_H2_R1_H2_R1.residue_551 n hl h
  · exact OMA.R_mse_5038841_R1_H2_R1_H2_R1.residue_559 n hl h
