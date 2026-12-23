import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H4_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H4.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H4.R2
-- Credit: @NathanNT
namespace Reachable53

private def Reach (d p : ℕ) : Prop :=
  ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ 5 * (1 + 53 ^ d) ∧
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p

private def Clash (d : ℕ) : Prop := ∃ p, Reach d p ∧ p ≠ 5 ∧ 3 ∣ p + 1

private lemma root {d r : ℕ} (hr : r.Prime) (r2 : r ≠ 2) (r53 : r ≠ 53)
    (hd : r ∣ 1 + 53 ^ d) : Reach d r :=
  ⟨r, hr, r2, r53, dvd_mul_of_dvd_right hd _, .refl⟩

private lemma step {d x y : ℕ} (hx : Reach d x) (hy : y.Prime) (y2 : y ≠ 2)
    (y53 : y ≠ 53) (hd : y ∣ x + 1) : Reach d y := by
  obtain ⟨r, hr, r2, r53, hrd, h⟩ := hx
  exact ⟨r, hr, r2, r53, hrd, h.tail ⟨hy, y2, y53, hd⟩⟩

-- A composite divisor with residue two is sufficient.
private lemma direct {d t : ℕ} (h : t ∣ 1 + 53 ^ d) (ht : t % 3 = 2)
    (h2 : ¬2 ∣ t) (h5 : ¬5 ∣ t) (h53 : ¬53 ∣ t) : Clash d := by
  obtain ⟨p,hp,hpt,hmod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 t ht
  exact ⟨p, root hp (by rintro rfl; exact h2 hpt) (by rintro rfl; exact h53 hpt) (hpt.trans h),
    by rintro rfl; exact h5 hpt, by omega⟩

private def Clean (a e : ℕ) : Prop :=
  ∀ d w : ℕ, 0 < d → Odd w → e = d * w →
    ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
    (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r ∣ (b * (1 + 53 ^ d)) ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 53 ∧ y ∣ x + 1) r p) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 53 →
      ¬ q * q ∣ b * (1 + 53 ^ d) * ∏ p ∈ F, (p + 1)

-- The two members of F each supply one factor of 3.
private lemma liftDvd {a e d : ℕ} (ha : a % 4 = 2) (clean : Clean a e)
    (hd : 0 < d) (he : d ∣ e) (clash : Clash d) : 2*d ∣ e := by
  obtain ⟨w, hw⟩ := he
  rcases Nat.even_or_odd w with ⟨k, hk⟩ | odd
  · exact ⟨k, by rw [hw, hk]; ring⟩
  obtain ⟨p,hp,ne,h3⟩ := clash
  have h5 : Reach d 5 :=
    ⟨5, by norm_num, by decide, by decide, dvd_mul_right _ _, .refl⟩
  have good : ∀ q ∈ ({p,5} : Finset ℕ), Reach d q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hp
    · exact h5
  exfalso
  apply clean d w hd odd hw 5 (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha)
    {p,5} good 3 (by norm_num) (by decide) (by decide)
  apply dvd_mul_of_dvd_right
  rw [Finset.prod_pair ne]
  exact Nat.mul_dvd_mul h3 (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b5e10b8e3e753fb0ad61e1b4c44c083889812bf/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean
-- Lucas test, two primality certificates, and seeds from 32 onwards by @rudyschnare-tech.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b5e10b8e3e753fb0ad61e1b4c44c083889812bf/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.lean
-- The two smaller seeds and the Lucas witness for 31129845205681 follow @adammcarter.
theorem pm_spec_gen (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (h0 : ∀ b e, f 0 b e = 1 % m)
    (hs : ∀ k b e, f (k + 1) b e = if e = 0 then 1 % m else
      if e % 2 = 1 then f k (b * b % m) (e / 2) * b % m else f k (b * b % m) (e / 2)) :
    ∀ fuel b e, e < 2 ^ fuel → f fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e h
    have he : e = 0 := by simpa using h
    subst he
    rw [h0, pow_zero]
  | succ k ih =>
    intro b e h
    have h2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at h
      omega
    rw [hs]
    by_cases he : e = 0
    · subst he
      rw [if_pos rfl, pow_zero]
    · rw [if_neg he, ih (b * b % m) (e / 2) h2, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
        congr 2
        omega
      · rw [if_neg ho]
        congr 2
        omega

theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (l : List ℕ) (hl : ∀ r ∈ l, r.Prime)
    (h : q ∣ l.prod) : q ∈ l := by
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  have := (Nat.prime_dvd_prime_iff_eq hq (hl a ha)).mp hqa
  exact this ▸ ha

-- Lucas primality test, with the modular powers evaluated by square-and-multiply.
theorem prime_of_cert (p a : ℕ) (l : List ℕ) (hp : 2 ≤ p) (hfuel : p - 1 < 2 ^ 128)
    (hl : ∀ r ∈ l, r.Prime) (hprod : l.prod = p - 1)
    (hc : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2))
        128 a (p - 1) == 1 &&
      l.all (fun q => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2))
        128 a ((p - 1) / q) != 1)) = true) : p.Prime := by
  have hspec := pm_spec_gen p (fun fuel => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2)) fuel)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [hspec 128 a (p - 1) hfuel] at h1
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd
    have hmem : q ∈ l := mem_of_dvd_prod hq l hl (hprod ▸ hqd)
    have hne := h2 q hmem
    rw [bne_iff_ne] at hne
    have hlt : (p - 1) / q < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [hspec 128 a _ hlt] at hne
    intro hcontra
    apply hne
    rw [← Nat.cast_pow] at hcontra
    have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / q)) 1 p).mp
      (by rw [hcontra, Nat.cast_one])
    rw [hmod]
    exact Nat.mod_eq_of_lt (by omega)

-- end lucas

set_option maxRecDepth 100000 in
theorem prime_212756577833231216641 : Nat.Prime 212756577833231216641 := by
  refine prime_of_cert 212756577833231216641 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 31723387, 36385721]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
theorem prime_6279254532097 : Nat.Prime 6279254532097 := by
  refine prime_of_cert 6279254532097 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 109, 25759]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num


set_option maxRecDepth 100000 in
private theorem prime_31129845205681 : Nat.Prime 31129845205681 := by
  refine prime_of_cert 31129845205681 19 [2,2,2,2,3,3,3,5,13,17,281,232073]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 1300000 in
private theorem clash8 : Clash 8 := by
  have h : 31129845205681 ∣ 1 + 53^8 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p0 := root prime_31129845205681 (by decide) (by decide) h
  have p1 := step p0 (by norm_num : Nat.Prime 5743) (by decide) (by decide) (by decide)
  have p2 := step p1 (by norm_num : Nat.Prime 359) (by decide) (by decide) (by decide)
  exact ⟨359, p2, by decide, by decide⟩

set_option maxHeartbeats 1300000 in
private theorem clash16 : Clash 16 := by
  have h : 136593761 ∣ 1 + 53^16 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash32 : Clash 32 := by
  have h : 3283525959862263846587393 ∣ 1 + 53^32 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash64 : Clash 64 := by
  have h : 10775964591637121 ∣ 1 + 53^64 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash128 : Clash 128 := by
  have h : 257 ∣ 1 + 53^128 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash256 : Clash 256 := by
  have h : 36353 ∣ 1 + 53^256 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash512 : Clash 512 := by
  have h : 25601 ∣ 1 + 53^512 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash1024 : Clash 1024 := by
  have h : 212756577833231216641 ∣ 1 + 53^1024 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p0 := root prime_212756577833231216641 (by decide) (by decide) h
  have p1 := step p0 (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide)
  exact ⟨11, p1, by decide, by decide⟩

set_option maxHeartbeats 1300000 in
private theorem clash2048 : Clash 2048 := by
  have h : 25995071489 ∣ 1 + 53^2048 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash4096 : Clash 4096 := by
  have h : 6279254532097 ∣ 1 + 53^4096 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p0 := root prime_6279254532097 (by decide) (by decide) h
  have p1 := step p0 (by norm_num : Nat.Prime 6761) (by decide) (by decide) (by decide)
  exact ⟨6761, p1, by decide, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1300000 in
private theorem clash8192 : Clash 8192 := by
  have h : 497221633 ∣ 1 + 53^8192 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p0 := root (by norm_num : Nat.Prime 497221633) (by decide) (by decide) h
  have p1 := step p0 (by norm_num : Nat.Prime 2731987) (by decide) (by decide) (by decide)
  have p2 := step p1 (by norm_num : Nat.Prime 97571) (by decide) (by decide) (by decide)
  exact ⟨97571, p2, by decide, by decide⟩

set_option maxHeartbeats 1300000 in
private theorem clash16384 : Clash 16384 := by
  have h : 65537 ∣ 1 + 53^16384 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  exact direct h (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1300000 in
private theorem clash32768 : Clash 32768 := by
  have h : 2752513 ∣ 1 + 53^32768 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p0 := root (by norm_num : Nat.Prime 2752513) (by decide) (by decide) h
  have p1 := step p0 (by norm_num : Nat.Prime 1376257) (by decide) (by decide) (by decide)
  have p2 := step p1 (by norm_num : Nat.Prime 43) (by decide) (by decide) (by decide)
  have p3 := step p2 (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide)
  exact ⟨11, p3, by decide, by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1300000 in
private theorem clash65536 : Clash 65536 := by
  have h : 983826433 ∣ 1 + 53^65536 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p0 := root (by norm_num : Nat.Prime 983826433) (by decide) (by decide) h
  have p1 := step p0 (by norm_num : Nat.Prime 173) (by decide) (by decide) (by decide)
  exact ⟨173, p1, by decide, by decide⟩

set_option maxHeartbeats 1300000 in
private theorem clash131072 : Clash 131072 := by
  have h : 786433 ∣ 1 + 53^131072 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have p0 := root (by norm_num : Nat.Prime 786433) (by decide) (by decide) h
  have p1 := step p0 (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide)
  exact ⟨11, p1, by decide, by decide⟩

end Reachable53

open Reachable53

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H4_R2.H1 := by
  intro a e _ h8 ha clean
  have h16 : 16 ∣ e := liftDvd ha clean (by decide : 0 < 8) h8 clash8
  have h32 : 32 ∣ e := liftDvd ha clean (by decide : 0 < 16) h16 clash16
  have h64 : 64 ∣ e := liftDvd ha clean (by decide : 0 < 32) h32 clash32
  have h128 : 128 ∣ e := liftDvd ha clean (by decide : 0 < 64) h64 clash64
  have h256 : 256 ∣ e := liftDvd ha clean (by decide : 0 < 128) h128 clash128
  have h512 : 512 ∣ e := liftDvd ha clean (by decide : 0 < 256) h256 clash256
  have h1024 : 1024 ∣ e := liftDvd ha clean (by decide : 0 < 512) h512 clash512
  have h2048 : 2048 ∣ e := liftDvd ha clean (by decide : 0 < 1024) h1024 clash1024
  have h4096 : 4096 ∣ e := liftDvd ha clean (by decide : 0 < 2048) h2048 clash2048
  have h8192 : 8192 ∣ e := liftDvd ha clean (by decide : 0 < 4096) h4096 clash4096
  have h16384 : 16384 ∣ e := liftDvd ha clean (by decide : 0 < 8192) h8192 clash8192
  have h32768 : 32768 ∣ e := liftDvd ha clean (by decide : 0 < 16384) h16384 clash16384
  have h65536 : 65536 ∣ e := liftDvd ha clean (by decide : 0 < 32768) h32768 clash32768
  have h131072 : 131072 ∣ e := liftDvd ha clean (by decide : 0 < 65536) h65536 clash65536
  have h262144 : 262144 ∣ e := liftDvd ha clean (by decide : 0 < 131072) h131072 clash131072
  exact h262144
