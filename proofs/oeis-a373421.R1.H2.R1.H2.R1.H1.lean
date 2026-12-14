import OMAReductions.R_oeis_a373421_R1_H2_R1_H2_R1
import Mathlib

/-! Overlapping windows for the classes 0 and 2 modulo 5 using even pentagonal indices
and practical cores scaled by powers of two. -/

namespace PracticalPentagonal
open OMA.S_oeis_a373421

/- The seeds are paired with their divisor sums. We use Margenstern's product lemma as
formalized by @timzbinden08-afk in `proofs/oeis-a373421.R1.H2.R1.H1.lean`. -/
private def seeds : List (ℕ × ℕ) :=
  [(270, 720), (180, 546), (360, 1170), (540, 1680), (216, 600), (240, 744)]

private theorem practical_five_smooth (a b : ℕ) (ha : 1 ≤ a) (ht : 5 ≤ 2 ^ a * 3 ^ b) :
    IsPractical (5 * (2 ^ a * 3 ^ b)) := by
  have hp := practical_smooth a b ha
  have hσ : 2 ^ a * 3 ^ b ≤ ∑ d ∈ (2 ^ a * 3 ^ b).divisors, d :=
    Finset.single_le_sum (f := id) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors_self _ hp.1.ne')
  rw [Nat.mul_comm]
  exact practical_mul hp (by decide) (by omega)

set_option maxRecDepth 4096 in
private theorem seed_spec {s : ℕ × ℕ} (hs : s ∈ seeds) :
    IsPractical s.1 ∧ s.1 ∣ 2160 ∧ s.2 ≤ ∑ d ∈ s.1.divisors, d := by
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨practical_five_smooth 1 3 (by decide) (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_five_smooth 2 2 (by decide) (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_five_smooth 3 2 (by decide) (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_five_smooth 2 3 (by decide) (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_smooth 3 3 (by decide), by decide, by decide +kernel⟩
  · exact ⟨practical_five_smooth 4 1 (by decide) (by decide), by decide, by decide +kernel⟩

private theorem practical_scaled {m : ℕ} (hm : IsPractical m) (h : ℕ) :
    IsPractical (2 ^ h * m) := by
  induction h with
  | zero => simpa using hm
  | succ h ih =>
    rw [pow_succ', mul_assoc, mul_comm 2]
    exact practical_mul ih (by decide) (by have := one_le_sigma ih.1; omega)

private theorem polygonal_even_modEq {m a b : ℕ} (h : a ≡ b [MOD m]) :
    polygonal (2 * a) ≡ polygonal (2 * b) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index, cast_even_index, (ZMod.natCast_eq_natCast_iff ..).mpr h]

/-- The two roots modulo five can be ordered so that their lift positions differ by one or two. -/
private theorem paired_lifts_mod_five : ∀ u t n : ZMod 5, t ≠ 0 → (n = 0 ∨ n = 2) →
    ∃ (i : Fin 5) (d : Fin 2),
      let v := u + (i.val : ZMod 5) * t
      let w := v + ((d.val + 1 : ℕ) : ZMod 5) * t
      v * (6 * v - 1) = n ∧ w * (6 * w - 1) = n := by decide

/-- The lifts share their remainder `r` modulo `2 ^ h`. Their quotients differ by
one or two steps of size `432`. -/
private theorem paired_lifts (h n : ℕ) (hn : n % 5 = 0 ∨ n % 5 = 2) :
    let z := 2 ^ h
    ∃ r < z, ∃ (x : Fin 2160) (d : Fin 2),
      polygonal (2 * (r + z * x.val)) ≡ n [MOD z * 2160] ∧
      polygonal (2 * (r + z * (x.val + (d.val + 1) * 432))) ≡ n [MOD z * 2160] := by
  intro z
  have hz : 0 < z := by dsimp [z]; positivity
  let t := z * 432
  have ht : 2 ^ (h + 4) * 3 ^ 3 = t := by simp [t, z, pow_add, mul_assoc]
  obtain ⟨u, hu, hroot⟩ := even_index_surjective (h + 4) 3 n
  rw [ht] at hu hroot
  have hcop : Nat.Coprime 5 t := ((show Nat.Coprime 5 2 by decide).pow_right h).mul_right
    (show Nat.Coprime 5 432 by decide)
  have ht5 : (t : ZMod 5) ≠ 0 := by
    intro ht0
    exact ((show Nat.Prime 5 by decide).dvd_iff_not_coprime.mp
      ((ZMod.natCast_eq_zero_iff t 5).mp ht0)) hcop
  have hn5 : (n : ZMod 5) = 0 ∨ (n : ZMod 5) = 2 := by
    rcases hn with h0 | h2
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff n 0 5).mpr h0)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff n 2 5).mpr h2)
  obtain ⟨i, d, h0, h1⟩ := paired_lifts_mod_five u t n ht5 hn5
  let x := u / z + i.val * 432
  have hx : x < 2160 := by
    have hq : u / z < 432 := (Nat.div_lt_iff_lt_mul hz).mpr (by simpa [t, mul_comm] using hu)
    have hi := i.isLt
    dsimp [x]
    omega
  refine ⟨u % z, Nat.mod_lt _ hz, ⟨x, hx⟩, d, ?_⟩
  have lift (j : ℕ) (hj : let v : ZMod 5 := (u : ZMod 5) + (j : ZMod 5) * (t : ZMod 5)
      v * (6 * v - 1) = (n : ZMod 5)) : polygonal (2 * (u + j * t)) ≡ n [MOD z * 2160] := by
    rw [show z * 2160 = 5 * t by dsimp [t]; ring]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa only [cast_even_index, Nat.cast_add, Nat.cast_mul] using hj
    · have hju : u + j * t ≡ u [MOD t] := (Nat.add_mul_modulus_modEq_iff).mpr (Nat.ModEq.refl _)
      exact (polygonal_even_modEq hju).trans hroot
  have decompose (j : ℕ) : u + j * t = u % z + z * (u / z + j * 432) := by
    have hd := Nat.div_add_mod u z
    dsimp [t]
    rw [Nat.mul_add, show j * (z * 432) = z * (j * 432) by ring]
    omega
  constructor
  · rw [← decompose i.val]
    exact lift i.val h0
  · have eq : u % z + z * (x + (d.val + 1) * 432) = u + (i.val + (d.val + 1)) * t := by
      rw [decompose]
      dsimp [x]
      ring
    rw [eq]
    apply lift
    dsimp only at h1 ⊢
    push_cast at h1 ⊢
    simpa only [add_mul, add_assoc] using h1

/-- Reducing the quotient of a lifted index modulo the seed bounds the pentagonal
summand above and below by explicit multiples of `(2 ^ h) ^ 2`. -/
private theorem represent_of_window {n h r x : ℕ} {s : ℕ × ℕ} (hs : s ∈ seeds) :
    let z := 2 ^ h
    r < z → polygonal (2 * (r + z * x)) ≡ n [MOD z * 2160] →
    (6 * (x % s.1 + 1) ^ 2) * z ^ 2 ≤ n →
    n ≤ (s.1 * s.2 + polygonal (2 * (x % s.1))) * z ^ 2 → IsRepresentable n := by
  intro z hr hroot hlo hhi
  obtain ⟨hp, hd, hw⟩ := seed_spec hs
  have hz : 0 < z := by dsimp [z]; positivity
  let j := x % s.1
  let v := r + z * j
  have hv : v < z * (j + 1) := by dsimp [v]; rw [Nat.mul_succ]; omega
  have hlt : polygonal (2 * v) < n := calc
    polygonal (2 * v) = v * (6 * v - 1) := even_index v
    _ ≤ v * (6 * v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = 6 * v ^ 2 := by ring
    _ < 6 * (z * (j + 1)) ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hv (by decide)) (by decide)
    _ = (6 * (j + 1) ^ 2) * z ^ 2 := by ring
    _ ≤ n := hlo
  have hge : polygonal (2 * j) * z ^ 2 ≤ polygonal (2 * v) := by
    rw [even_index, even_index]
    have hzj : z * j ≤ v := Nat.le_add_left _ _
    calc
      j * (6 * j - 1) * z ^ 2 = (z * j) * (z * (6 * j - 1)) := by ring
      _ ≤ (z * j) * (6 * (z * j) - 1) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_sub_left_distrib, show z * (6 * j) = 6 * (z * j) by ring, Nat.mul_one]
        exact Nat.sub_le_sub_left (by omega) _
      _ ≤ v * (6 * v - 1) :=
        Nat.mul_le_mul hzj (Nat.sub_le_sub_right (Nat.mul_le_mul_left 6 hzj) _)
  have hred : v ≡ r + z * x [MOD z * s.1] :=
    ((Nat.mod_modEq x s.1).mul_left' z).add_left r
  have hcongr := (polygonal_even_modEq hred).trans (hroot.of_dvd (Nat.mul_dvd_mul_left z hd))
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hcongr
  have he : z * s.1 * q + polygonal (2 * v) = n := by omega
  have hqpos : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at he
    omega
  have hqs : z * s.2 ≤ ∑ d ∈ (z * s.1).divisors, d :=
    (Nat.mul_le_mul_left z hw).trans (sigma_mul_lower z s.1 hz hp.1)
  have hqle : q ≤ z * s.2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hz hp.1)
    have heq : (s.1 * s.2 + polygonal (2 * j)) * z ^ 2 =
        (z * s.1) * (z * s.2) + polygonal (2 * j) * z ^ 2 := by ring
    change n ≤ (s.1 * s.2 + polygonal (2 * j)) * z ^ 2 at hhi
    rw [heq] at hhi
    omega
  exact ⟨z * s.1 * q, 2 * v, practical_mul (practical_scaled hp h) hqpos
    ((hqle.trans hqs).trans (Nat.le_succ _)), he⟩

private def intervals : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | lo, hi :: rest => (lo, hi) :: intervals hi rest

private def cuts : List ℕ :=
  [101000, 132000, 180000, 195000, 222000, 244000, 261000, 275000, 280000]

private def fitsWindow (x : ℕ) (I s : ℕ × ℕ) : Bool :=
  let j := x % s.1
  Nat.ble (6 * (j + 1) ^ 2) I.1 && Nat.ble I.2 (s.1 * s.2 + j * (6 * j - 1))

private def coversWindows (x d : ℕ) : Bool :=
  (intervals 70000 cuts).all fun I =>
    seeds.any fun s => fitsWindow x I s || fitsWindow (x + (d + 1) * 432) I s

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Every consecutive interval is covered by one of the seeds for one of the two lifts. -/
private theorem windows_verified (x : Fin 2160) (d : Fin 2) : coversWindows x.val d.val = true := by
  let e : Fin 12 × Fin 180 ≃ Fin 2160 := finProdFinEquiv
  suffices ∀ (q : Fin 12) (r : Fin 180) (d : Fin 2), coversWindows (e (q, r)).val d.val = true by
    obtain ⟨⟨q, r⟩, rfl⟩ := e.surjective x
    exact this q r d
  dsimp only [e]
  intro q
  fin_cases q <;> decide +kernel

private theorem interval_of_bounds (n k lo : ℕ) (ends : List ℕ) (hlo : lo * k ≤ n)
    (hhi : n < ends.foldl (fun _ u => u) lo * k) :
    ∃ I ∈ intervals lo ends, I.1 * k ≤ n ∧ n ≤ I.2 * k := by
  induction ends generalizing lo with
  | nil => simp at hhi; omega
  | cons hi ends ih =>
    by_cases h : n < hi * k
    · exact ⟨(lo, hi), List.mem_cons_self, hlo, h.le⟩
    · obtain ⟨I, hI, hl, hu⟩ := ih hi (Nat.le_of_not_gt h) hhi
      exact ⟨I, List.mem_cons_of_mem _ hI, hl, hu⟩

private theorem cover_interval (h n : ℕ) (hn : n % 5 = 0 ∨ n % 5 = 2)
    (hlo : 70000 * (2 ^ h) ^ 2 ≤ n) (hhi : n < 280000 * (2 ^ h) ^ 2) :
    IsRepresentable n := by
  obtain ⟨r, hr, x, d, hroot₀, hroot₁⟩ := paired_lifts h n hn
  obtain ⟨I, hI, hl, hu⟩ := interval_of_bounds n ((2 ^ h) ^ 2) 70000 cuts hlo hhi
  have hcheck := List.all_eq_true.mp (windows_verified x d) I hI
  obtain ⟨s, hs, hcheck⟩ := List.any_eq_true.mp hcheck
  have useLift (y : ℕ) (hroot : polygonal (2 * (r + 2 ^ h * y)) ≡ n [MOD 2 ^ h * 2160])
      (hy : fitsWindow y I s = true) : IsRepresentable n := by
    have ⟨hL, hU⟩ :
        6 * (y % s.1 + 1) ^ 2 ≤ I.1 ∧ I.2 ≤ s.1 * s.2 + polygonal (2 * (y % s.1)) := by
      simpa only [fitsWindow, Bool.and_eq_true, Nat.ble_eq, even_index] using hy
    exact represent_of_window hs hr hroot ((Nat.mul_le_mul_right _ hL).trans hl)
      (hu.trans (Nat.mul_le_mul_right _ hU))
  simp only [Bool.or_eq_true] at hcheck
  rcases hcheck with hcheck | hcheck
  · exact useLift x.val hroot₀ hcheck
  · exact useLift _ hroot₁ hcheck

end PracticalPentagonal

theorem OMA.solution : OMA.R_oeis_a373421_R1_H2_R1_H2_R1.H1 := by
  intro n hn hr
  have hr' : n % 5 = 0 ∨ n % 5 = 2 := hr.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  let h := Nat.log 4 (n / 70000)
  have hpos : 0 < n / 70000 := Nat.div_pos (by omega) (by decide)
  have hlo : 4 ^ h ≤ n / 70000 := Nat.pow_log_le_self 4 hpos.ne'
  have hhi : n / 70000 < 4 ^ (h + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hs : (2 ^ h : ℕ) ^ 2 = 4 ^ h := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul]
    rfl
  apply PracticalPentagonal.cover_interval h n hr'
  · rw [hs, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 70000)).mp hlo
  · rw [hs]
    have hu := (Nat.div_lt_iff_lt_mul (by decide : 0 < 70000)).mp hhi
    rw [pow_succ] at hu
    convert hu using 1
    ring
