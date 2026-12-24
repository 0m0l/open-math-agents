import OMAStatements.S_mo_504279
import Mathlib

namespace OMA.W3041
open OMA.S_mo_504279

theorem km_spec (m : ℕ) : 3 ^ m < 2 ^ (km m) ∧ 2 ^ (km m - 1) ≤ 3 ^ m := by
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (0:ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  set x : ℝ := 1 + (m : ℝ) * Real.log 3 / Real.log 2 with hx
  have hx0 : 0 ≤ (m : ℝ) * Real.log 3 / Real.log 2 := by positivity
  have hk : km m = ⌊x⌋₊ := rfl
  have hfl : ((km m : ℕ) : ℝ) ≤ x := by rw [hk]; exact Nat.floor_le (by linarith)
  have hlt : x < ((km m : ℕ) : ℝ) + 1 := by rw [hk]; exact Nat.lt_floor_add_one x
  have hk1 : 1 ≤ km m := by
    rw [hk]; exact Nat.le_floor (by push_cast; linarith)
  constructor
  · have h1 : (m : ℝ) * Real.log 3 < (km m : ℝ) * Real.log 2 := by
      have : (m : ℝ) * Real.log 3 / Real.log 2 < (km m : ℝ) := by linarith
      rwa [div_lt_iff₀ h2] at this
    have : Real.log ((3:ℝ) ^ m) < Real.log ((2:ℝ) ^ (km m)) := by
      rw [Real.log_pow, Real.log_pow]; exact h1
    rw [Real.log_lt_log_iff (by positivity) (by positivity)] at this
    exact_mod_cast this
  · have h1 : ((km m - 1 : ℕ) : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log 3 := by
      have e : ((km m - 1 : ℕ) : ℝ) = (km m : ℝ) - 1 := by
        rw [Nat.cast_sub hk1]; simp
      rw [e]
      have : (km m : ℝ) - 1 ≤ (m : ℝ) * Real.log 3 / Real.log 2 := by linarith
      rwa [le_div_iff₀ h2] at this
    have : Real.log ((2:ℝ) ^ (km m - 1)) ≤ Real.log ((3:ℝ) ^ m) := by
      rw [Real.log_pow, Real.log_pow]; exact h1
    rw [Real.log_le_log_iff (by positivity) (by positivity)] at this
    exact_mod_cast this

theorem km_pos (m : ℕ) : 1 ≤ km m := by
  rcases Nat.eq_zero_or_pos (km m) with h | h
  · have := (km_spec m).1; rw [h] at this; simp at this
  · exact h

theorem lt_iff (m e : ℕ) : 3 ^ m < 2 ^ e ↔ km m ≤ e := by
  obtain ⟨h1, h2⟩ := km_spec m
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : 2 ^ e ≤ 2 ^ (km m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro h
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h)

theorem km_zero : km 0 = 1 := by
  have h1 := km_pos 0
  have h2 := (km_spec 0).2
  simp at h2
  have : km 0 - 1 = 0 := by
    by_contra hc
    have : 2 ^ 1 ≤ 2 ^ (km 0 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

theorem km_one : km 1 = 2 := by
  have a := (lt_iff 1 2).1 (by norm_num)
  have b : ¬ km 1 ≤ 1 := fun h => by have := (lt_iff 1 1).2 h; norm_num at this
  omega

theorem km_succ (t : ℕ) : km (t + 1) = km t + incr t (km t) := by
  obtain ⟨h1, h2⟩ := km_spec t
  have hk := km_pos t
  have hA : km t + 1 ≤ km (t + 1) := by
    by_contra hc
    push Not at hc
    have := (lt_iff (t + 1) (km t)).2 (by omega)
    have e : 2 ^ km t = 2 * 2 ^ (km t - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [pow_succ] at this
    omega
  unfold incr
  split_ifs with h
  · have := (lt_iff (t + 1) (km t + 1)).1 h
    omega
  · have hB : km (t + 1) ≤ km t + 2 := by
      apply (lt_iff (t + 1) (km t + 2)).1
      rw [pow_succ, pow_add]
      omega
    have hC : ¬ km (t + 1) ≤ km t + 1 := fun h' => h ((lt_iff _ _).2 h')
    omega

theorem km_strictMono : StrictMono km :=
  strictMono_nat_of_lt_succ (fun t => by rw [km_succ t]; unfold incr; split_ifs <;> omega)

end OMA.W3041

namespace OMA.W3041
open OMA.S_mo_504279

def cvf (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * cvf p k + 2 ^ (p k)

theorem cvf_succ (p : ℕ → ℕ) (k : ℕ) : cvf p (k + 1) = 3 * cvf p k + 2 ^ (p k) := rfl

theorem cvf_congr {p q : ℕ → ℕ} : ∀ {k : ℕ}, (∀ i < k, p i = q i) → cvf p k = cvf q k
  | 0, _ => rfl
  | k + 1, h => by
    rw [cvf_succ, cvf_succ, cvf_congr (fun i hi => h i (by omega)), h k (by omega)]

theorem cvf_add (p : ℕ → ℕ) (o : ℕ) : ∀ k : ℕ,
    cvf p (o + k) = 3 ^ k * cvf p o + cvf (fun i => p (o + i)) k
  | 0 => by simp [cvf]
  | k + 1 => by
    rw [← Nat.add_assoc, cvf_succ, cvf_add p o k, cvf_succ, pow_succ]
    ring

theorem cvf_front (p : ℕ → ℕ) (k : ℕ) :
    cvf p (k + 1) = 3 ^ k * 2 ^ (p 0) + cvf (fun i => p (i + 1)) k := by
  rw [Nat.add_comm k 1, cvf_add p 1 k]
  have h1 : cvf p 1 = 2 ^ (p 0) := by simp [cvf]
  rw [h1]
  congr 1
  apply cvf_congr
  intro i _
  rw [Nat.add_comm]

theorem cvf_shift (p : ℕ → ℕ) (c : ℕ) : ∀ k : ℕ,
    cvf (fun i => p i + c) k = 2 ^ c * cvf p k
  | 0 => by simp [cvf]
  | k + 1 => by
    rw [cvf_succ, cvf_succ, cvf_shift p c k, pow_add]
    ring

theorem cvf_even (p : ℕ → ℕ) : ∀ k : ℕ, (∀ i < k, 1 ≤ p i) → 2 ∣ cvf p k
  | 0, _ => by simp [cvf]
  | k + 1, h => by
    rw [cvf_succ]
    apply Nat.dvd_add (Dvd.dvd.mul_left (cvf_even p k (fun i hi => h i (by omega))) 3)
    have := h k (by omega)
    exact dvd_pow_self 2 (by omega)

theorem chain_mono (p : ℕ → ℕ) (n : ℕ) (h : ∀ i, i + 1 < n → p i < p (i + 1)) :
    ∀ i d, i + d < n → p i + d ≤ p (i + d) := by
  intro i d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := h (i + d) (by omega)
    have e : i + (d + 1) = i + d + 1 := by omega
    rw [e]
    omega

theorem padic_two_mul (a b : ℕ) (hb : b % 2 = 1) : padicValNat 2 (2 ^ a * b) = a := by
  have hb0 : b ≠ 0 := by omega
  rw [padicValNat.mul (by positivity) hb0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

theorem peel_cvf : ∀ (t : ℕ) (p : ℕ → ℕ) (dm : ℕ), p 0 = 0 →
    (∀ i, i + 1 < t + 1 → p i < p (i + 1)) → peel t (cvf p (t + 1)) dm = dm - p t
  | 0, p, dm, h0, _ => by simp [peel, h0]
  | t + 1, p, dm, h0, hc => by
    have hmono := chain_mono p (t + 2) hc
    set q : ℕ → ℕ := fun i => p (i + 1) - p 1 with hq
    have hr : cvf p (t + 1 + 1) = 3 ^ (t + 1) + 2 ^ (p 1) * cvf q (t + 1) := by
      rw [cvf_front, h0, pow_zero, mul_one, ← cvf_shift]
      congr 1
      apply cvf_congr
      intro i hi
      have := hmono 1 i (by omega)
      have e : 1 + i = i + 1 := by omega
      rw [e] at this
      simp only [hq]
      omega
    have hq0 : q 0 = 0 := by simp [hq]
    have hodd : cvf q (t + 1) % 2 = 1 := by
      rw [cvf_front, hq0, pow_zero, mul_one]
      have hev := cvf_even (fun i => q (i + 1)) t (fun i hi => by
        have := hc (i + 1) (by omega)
        have := hmono 1 i (by omega)
        simp only [hq]
        rw [Nat.add_comm 1 i] at *
        omega)
      have h3 : 3 ^ t % 2 = 1 := by
        rw [Nat.pow_mod]; simp
      omega
    have hsub : cvf p (t + 1 + 1) - 3 ^ (t + 1) = 2 ^ (p 1) * cvf q (t + 1) := by
      rw [hr]; omega
    have hv : padicValNat 2 (cvf p (t + 1 + 1) - 3 ^ (t + 1)) = p 1 := by
      rw [hsub]; exact padic_two_mul _ _ hodd
    rw [peel, hv, hsub, Nat.mul_div_cancel_left _ (by positivity)]
    rw [peel_cvf t q (dm - p 1) hq0 (fun i hi => by
      have := hc (i + 1) (by omega)
      have := hmono 1 i (by omega)
      simp only [hq]
      rw [Nat.add_comm 1 i] at *
      omega)]
    have := hmono 1 t (by omega)
    simp only [hq]
    rw [Nat.add_comm 1 t] at this
    omega

end OMA.W3041

namespace OMA.W3041
open OMA.S_mo_504279

def Valid (p : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ i < m, p i < km i) ∧ (∀ i, i + 1 < m → p i < p (i + 1))

theorem stage_snd : ∀ t : ℕ, (stage t).2 = km (t + 1)
  | 0 => by rw [km_one]; rfl
  | t + 1 => by
    show (stage t).2 + incr (t + 1) (stage t).2 = km (t + 1 + 1)
    rw [stage_snd t, km_succ (t + 1)]

theorem stage_fst (t : ℕ) :
    (stage (t + 1)).1 = (stage t).1.flatMap (children (t + 1) (stage t).2) := rfl

theorem mem_stage : ∀ (t x : ℕ), x ∈ (stage t).1 ↔ ∃ p, Valid p (t + 1) ∧ x = cvf p (t + 1)
  | 0, x => by
    have h1 : (stage 0).1 = [1] := rfl
    rw [h1, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨fun _ => 0, ⟨fun i hi => ?_, fun i hi => by omega⟩, by simp [cvf]⟩
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (km_pos i)
    · rintro ⟨p, ⟨hp1, _⟩, rfl⟩
      have := hp1 0 (by omega)
      rw [km_zero] at this
      have h0 : p 0 = 0 := by omega
      simp [cvf, h0]
  | t + 1, x => by
    rw [stage_fst, List.mem_flatMap, stage_snd t]
    have hkm : km t < km (t + 1) := km_strictMono (by omega)
    constructor
    · rintro ⟨y, hy, hx⟩
      obtain ⟨p, hp, rfl⟩ := (mem_stage t y).1 hy
      have hp0 : p 0 = 0 := by
        have := hp.1 0 (by omega); rw [km_zero] at this; omega
      have hpt : p t < km t := hp.1 t (by omega)
      unfold children at hx
      rw [show t + 1 - 1 = t by omega, peel_cvf t p (km (t + 1)) hp0 hp.2] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range'_1] at hj
      refine ⟨fun i => if i = t + 1 then p t + j else p i, ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
      · by_cases h : i = t + 1
        · subst h; simp; omega
        · simp [h]; exact hp.1 i (by omega)
      · by_cases h : i + 1 = t + 1
        · have : i = t := by omega
          subst this; simp; omega
        · have h' : i ≠ t + 1 := by omega
          dsimp only
          rw [if_neg h', if_neg h]
          exact hp.2 i (by omega)
      · rw [cvf_succ _ (t + 1)]
        have e1 : cvf (fun i => if i = t + 1 then p t + j else p i) (t + 1) = cvf p (t + 1) :=
          cvf_congr (fun i hi => by rw [if_neg (by omega)])
        rw [e1]
        rw [if_pos rfl]
        congr 2
        omega
    · rintro ⟨p, hp, rfl⟩
      have hp0 : p 0 = 0 := by
        have := hp.1 0 (by omega); rw [km_zero] at this; omega
      refine ⟨cvf p (t + 1), (mem_stage t _).2 ⟨p, ⟨fun i hi => hp.1 i (by omega),
        fun i hi => hp.2 i (by omega)⟩, rfl⟩, ?_⟩
      unfold children
      rw [show t + 1 - 1 = t by omega, peel_cvf t p (km (t + 1)) hp0
        (fun i hi => hp.2 i (by omega))]
      have h1 : p t < p (t + 1) := hp.2 t (by omega)
      have h2 : p (t + 1) < km (t + 1) := hp.1 (t + 1) (by omega)
      apply List.mem_map.2
      refine ⟨p (t + 1) - p t, ?_, ?_⟩
      · rw [List.mem_range'_1]; omega
      · rw [cvf_succ p (t + 1)]
        congr 2
        omega

end OMA.W3041

namespace OMA.W3041
open OMA.S_mo_504279

theorem zmod_key (K m x a : ℕ) (ha : a < 2 ^ K) :
    a = ((-(x : ZMod (2 ^ K))) * ((3 : ZMod (2 ^ K)) ^ m)⁻¹).val ↔ 2 ^ K ∣ 3 ^ m * a + x := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  have hu : ((3 : ZMod (2 ^ K)) ^ m) * ((3 : ZMod (2 ^ K)) ^ m)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one (n := 2 ^ K) (3 ^ m)
      (Nat.Coprime.pow m K (by norm_num : Nat.Coprime 3 2))
    push_cast at this
    exact this
  constructor
  · intro h
    rw [← ZMod.natCast_eq_zero_iff]
    have ha' : (a : ZMod (2 ^ K)) = (-(x : ZMod (2 ^ K))) * ((3 : ZMod (2 ^ K)) ^ m)⁻¹ := by
      rw [h, ZMod.natCast_zmod_val]
    push_cast
    rw [ha']
    calc (3 : ZMod (2 ^ K)) ^ m * (-(x : ZMod (2 ^ K)) * ((3 : ZMod (2 ^ K)) ^ m)⁻¹) + x
        = -(x : ZMod (2 ^ K)) * ((3 : ZMod (2 ^ K)) ^ m * ((3 : ZMod (2 ^ K)) ^ m)⁻¹) + x := by
          ring
      _ = 0 := by rw [hu]; ring
  · intro h
    have h0 : ((3 ^ m * a + x : ℕ) : ZMod (2 ^ K)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at h0
    have h1 : (3 : ZMod (2 ^ K)) ^ m * a = -x := by linear_combination h0
    have : (a : ZMod (2 ^ K)) = (-(x : ZMod (2 ^ K))) * ((3 : ZMod (2 ^ K)) ^ m)⁻¹ := by
      have e : (a : ZMod (2 ^ K)) = ((3 : ZMod (2 ^ K)) ^ m)⁻¹ * ((3 : ZMod (2 ^ K)) ^ m * a) := by
        rw [← mul_assoc, mul_comm ((3 : ZMod (2 ^ K)) ^ m)⁻¹, hu, one_mul]
      rw [e, h1]; ring
    rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt ha]

theorem mem_row (m a : ℕ) (hm : 1 ≤ m) :
    a ∈ row m ↔ a < 2 ^ km m ∧ ∃ p, Valid p m ∧ 2 ^ km m ∣ 3 ^ m * a + cvf p m := by
  have hs := stage_snd (m - 1)
  rw [show m - 1 + 1 = m by omega] at hs
  unfold row
  rw [if_neg (by omega), List.mem_mergeSort, List.mem_map, hs]
  have : NeZero (2 ^ km m) := ⟨by positivity⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (mem_stage (m - 1) x).1 hx
    rw [show m - 1 + 1 = m by omega] at hp ⊢
    refine ⟨ZMod.val_lt _, p, hp, ?_⟩
    exact (zmod_key _ _ _ _ (ZMod.val_lt _)).1 rfl
  · rintro ⟨ha, p, hp, hd⟩
    refine ⟨cvf p m, (mem_stage (m - 1) _).2 ⟨p, ?_⟩, ?_⟩
    · rw [show m - 1 + 1 = m by omega]; exact ⟨hp, rfl⟩
    · exact ((zmod_key _ _ _ _ ha).2 hd).symm

end OMA.W3041

namespace OMA.W3041
open OMA.S_mo_504279

def tr (n : ℕ) : ℕ → ℕ × ℕ × (ℕ → ℕ)
  | 0 => (0, 0, fun _ => 0)
  | j + 1 =>
    if s^[j] n % 2 = 0 then ((tr n j).1, (tr n j).2.1 + 1, (tr n j).2.2)
    else ((tr n j).1 + 1, (tr n j).2.1,
      fun i => if i = (tr n j).1 then (tr n j).2.1 else (tr n j).2.2 i)

theorem tr_even (n j : ℕ) (h : s^[j] n % 2 = 0) :
    tr n (j + 1) = ((tr n j).1, (tr n j).2.1 + 1, (tr n j).2.2) := by
  rw [tr, if_pos h]

theorem tr_odd (n j : ℕ) (h : s^[j] n % 2 = 1) :
    tr n (j + 1) = ((tr n j).1 + 1, (tr n j).2.1,
      fun i => if i = (tr n j).1 then (tr n j).2.1 else (tr n j).2.2 i) := by
  rw [tr, if_neg (by omega)]

theorem iter_even (n j : ℕ) (h : s^[j] n % 2 = 0) : s^[j + 1] n = s^[j] n / 2 := by
  rw [Function.iterate_succ_apply', s, if_pos h]

theorem iter_odd (n j : ℕ) (h : s^[j] n % 2 = 1) : s^[j + 1] n = 3 * s^[j] n + 1 := by
  rw [Function.iterate_succ_apply', s, if_neg (by omega)]

theorem tr_basic (n : ℕ) : ∀ j : ℕ,
    (tr n j).1 + (tr n j).2.1 = j ∧
    2 ^ (tr n j).2.1 * s^[j] n = 3 ^ (tr n j).1 * n + cvf (tr n j).2.2 (tr n j).1 ∧
    cvf (tr n j).2.2 (tr n j).1 < 4 ^ j
  | 0 => by simp [tr, cvf]
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := tr_basic n j
    rcases Nat.mod_two_eq_zero_or_one (s^[j] n) with h | h
    · rw [tr_even n j h, iter_even n j h]
      refine ⟨by simp; omega, ?_, ?_⟩
      · simp only
        rw [pow_succ, ← h2]
        have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
        calc 2 ^ (tr n j).2.1 * 2 * (s^[j] n / 2) = 2 ^ (tr n j).2.1 * (s^[j] n / 2 * 2) := by
              ring
          _ = _ := by rw [this]
      · simp only
        calc _ < 4 ^ j := h3
          _ ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [tr_odd n j h, iter_odd n j h]
      have hc : cvf (fun i => if i = (tr n j).1 then (tr n j).2.1 else (tr n j).2.2 i)
          ((tr n j).1 + 1) = 3 * cvf (tr n j).2.2 (tr n j).1 + 2 ^ (tr n j).2.1 := by
        rw [cvf_succ, if_pos rfl, cvf_congr (fun i hi => if_neg (by omega))]
      refine ⟨by simp; omega, ?_, ?_⟩
      · simp only
        rw [hc, pow_succ]
        calc 2 ^ (tr n j).2.1 * (3 * s^[j] n + 1)
            = 3 * (2 ^ (tr n j).2.1 * s^[j] n) + 2 ^ (tr n j).2.1 := by ring
          _ = _ := by rw [h2]; ring
      · simp only
        rw [hc]
        have : 2 ^ (tr n j).2.1 ≤ 4 ^ j := by
          calc 2 ^ (tr n j).2.1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
        rw [pow_succ]
        omega

theorem tr_mono (n j : ℕ) : (tr n j).1 ≤ (tr n (j + 1)).1 := by
  rcases Nat.mod_two_eq_zero_or_one (s^[j] n) with h | h
  · rw [tr_even n j h]
  · rw [tr_odd n j h]; simp

end OMA.W3041

namespace OMA.W3041
open OMA.S_mo_504279

theorem parity_key (m K o e f n : ℕ) (p : ℕ → ℕ) (hp : Valid p m) (ho : o ≤ m) (he : e < K)
    (hpo : o < m → e ≤ p o) (hd : 2 ^ K ∣ 3 ^ m * n + cvf p m)
    (hf : 2 ^ e * f = 3 ^ o * n + cvf p o) : f % 2 = 1 ↔ (o < m ∧ p o = e) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = o + k := ⟨m - o, by omega⟩
  rw [cvf_add] at hd
  have hmono := chain_mono p (o + k) hp.2
  have hT : cvf (fun i => p (o + i)) k = 2 ^ e * cvf (fun i => p (o + i) - e) k := by
    rw [← cvf_shift]
    apply cvf_congr
    intro i hi
    have h1 := hpo (by omega)
    have h2 := hmono o i (by omega)
    omega
  rw [hT] at hd
  have hX : 3 ^ (o + k) * n + (3 ^ k * cvf p o + 2 ^ e * cvf (fun i => p (o + i) - e) k)
      = 2 ^ e * (3 ^ k * f + cvf (fun i => p (o + i) - e) k) := by
    calc _ = 3 ^ k * (3 ^ o * n + cvf p o) + 2 ^ e * cvf (fun i => p (o + i) - e) k := by
            rw [pow_add]; ring
      _ = 3 ^ k * (2 ^ e * f) + 2 ^ e * cvf (fun i => p (o + i) - e) k := by rw [hf]
      _ = _ := by ring
  rw [hX] at hd
  have hK : 2 ^ K = 2 ^ e * 2 ^ (K - e) := by rw [← pow_add]; congr 1; omega
  rw [hK] at hd
  have hd2 := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
  have h2 : 2 ∣ 3 ^ k * f + cvf (fun i => p (o + i) - e) k :=
    dvd_trans (dvd_pow_self 2 (by omega)) hd2
  have h3k : (3 ^ k * f) % 2 = f % 2 := by
    rw [Nat.mul_mod, Nat.pow_mod]; simp
  cases k with
  | zero =>
    simp [cvf] at h2
    constructor
    · intro h; omega
    · intro h; omega
  | succ k =>
    rw [cvf_front] at h2
    have hev := cvf_even (fun i => p (o + (i + 1)) - e) k (fun i hi => by
      have h1 := hpo (by omega)
      have h2 := hmono o (i + 1) (by omega)
      omega)
    have h3 : (3 ^ k) % 2 = 1 := by rw [Nat.pow_mod]; simp
    simp only [Nat.add_zero] at h2
    have h1 := hpo (by omega)
    by_cases hpe : p o = e
    · have : p o - e = 0 := by omega
      rw [this, pow_zero, mul_one] at h2
      constructor
      · intro _; exact ⟨by omega, hpe⟩
      · intro _
        omega
    · have : 2 ∣ 2 ^ (p o - e) := dvd_pow_self 2 (by omega)
      have h4 : 2 ∣ 3 ^ k * 2 ^ (p o - e) := Dvd.dvd.mul_left this _
      constructor
      · intro hf1; omega
      · intro h; exact absurd h.2 hpe

theorem fwd (m n : ℕ) (p : ℕ → ℕ) (hp : Valid p m)
    (hd : 2 ^ km m ∣ 3 ^ m * n + cvf p m) : ∀ j, j ≤ km m + m →
    (tr n j).1 ≤ m ∧ (tr n j).2.1 ≤ km m ∧ (∀ i < (tr n j).1, (tr n j).2.2 i = p i) ∧
    ((tr n j).1 < m → (tr n j).2.1 ≤ p (tr n j).1)
  | 0, _ => by simp [tr]
  | j + 1, hj => by
    obtain ⟨h1, h2, h3, h4⟩ := fwd m n p hp hd j (by omega)
    obtain ⟨b1, b2, _⟩ := tr_basic n j
    have he : (tr n j).2.1 < km m := by
      by_cases ho : (tr n j).1 < m
      · have a1 := h4 ho
        have a2 := hp.1 _ ho
        have a3 := km_strictMono.monotone (le_of_lt ho)
        omega
      · omega
    have hf : 2 ^ (tr n j).2.1 * s^[j] n = 3 ^ (tr n j).1 * n + cvf p (tr n j).1 := by
      rw [b2, cvf_congr h3]
    have key := parity_key m (km m) _ _ _ n p hp h1 he h4 hd hf
    rcases Nat.mod_two_eq_zero_or_one (s^[j] n) with h | h
    · rw [tr_even n j h]
      dsimp only
      have hneq : ¬ ((tr n j).1 < m ∧ p (tr n j).1 = (tr n j).2.1) := fun hh => by
        have := key.2 hh; omega
      refine ⟨h1, by omega, h3, fun ho => ?_⟩
      have hle := h4 ho
      by_contra hc
      exact hneq ⟨ho, by omega⟩
    · rw [tr_odd n j h]
      dsimp only
      obtain ⟨ho, hpo⟩ := key.1 h
      refine ⟨by omega, by omega, fun i hi => ?_, fun ho' => ?_⟩
      · by_cases hio : i = (tr n j).1
        · rw [if_pos hio, hio, hpo]
        · rw [if_neg hio]; exact h3 i (by omega)
      · have := hp.2 (tr n j).1 ho'
        omega

end OMA.W3041

namespace OMA.W3041
open OMA.S_mo_504279

theorem fwd_end (m n : ℕ) (p : ℕ → ℕ) (hp : Valid p m)
    (hd : 2 ^ km m ∣ 3 ^ m * n + cvf p m) :
    2 ^ km m * s^[km m + m] n = 3 ^ m * n + cvf p m := by
  obtain ⟨h1, h2, h3, _⟩ := fwd m n p hp hd (km m + m) le_rfl
  obtain ⟨b1, b2, _⟩ := tr_basic n (km m + m)
  have ho : (tr n (km m + m)).1 = m := by omega
  have he : (tr n (km m + m)).2.1 = km m := by omega
  have hc : cvf (tr n (km m + m)).2.2 m = cvf p m := cvf_congr (fun i hi => h3 i (by omega))
  rw [ho, he, hc] at b2
  exact b2

theorem fwd_nodrop (m n : ℕ) (p : ℕ → ℕ) (_hm : 1 ≤ m) (hp : Valid p m)
    (hd : 2 ^ km m ∣ 3 ^ m * n + cvf p m) (hn : 0 < n) :
    ∀ j, 0 < j → j < km m + m → n < s^[j] n := by
  intro j hj0 hj
  obtain ⟨h1, h2, h3, h4⟩ := fwd m n p hp hd j (le_of_lt hj)
  obtain ⟨b1, b2, _⟩ := tr_basic n j
  have hle : 2 ^ (tr n j).2.1 ≤ 3 ^ (tr n j).1 := by
    by_contra hc
    have hk := (lt_iff _ _).1 (Nat.lt_of_not_le hc)
    by_cases ho : (tr n j).1 < m
    · have := h4 ho
      have := hp.1 _ ho
      omega
    · have hom : (tr n j).1 = m := by omega
      rw [hom] at hk
      omega
  have hne : 2 ^ (tr n j).2.1 ≠ 3 ^ (tr n j).1 := by
    intro heq
    by_cases he0 : (tr n j).2.1 = 0
    · rw [he0, pow_zero] at heq
      have : (tr n j).1 = 0 := by
        by_contra hc
        have : 3 ^ 1 ≤ 3 ^ (tr n j).1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    · have a1 : 2 ∣ 2 ^ (tr n j).2.1 := dvd_pow_self 2 he0
      have a2 : 3 ^ (tr n j).1 % 2 = 1 := by rw [Nat.pow_mod]; simp
      omega
  have hlt : 2 ^ (tr n j).2.1 < 3 ^ (tr n j).1 := lt_of_le_of_ne hle hne
  have : 2 ^ (tr n j).2.1 * n < 2 ^ (tr n j).2.1 * s^[j] n := by
    rw [b2]
    calc 2 ^ (tr n j).2.1 * n < 3 ^ (tr n j).1 * n := Nat.mul_lt_mul_of_pos_right hlt hn
      _ ≤ _ := Nat.le_add_right _ _
  exact Nat.lt_of_mul_lt_mul_left this

theorem back (m n : ℕ) (hm : 1 ≤ m) (hn : 4 ^ (km m + m) ≤ n)
    (h1 : ∀ j, 0 < j → j < km m + m → ¬ s^[j] n < n) (h2 : s^[km m + m] n < n) :
    ∃ p, Valid p m ∧ 2 ^ km m ∣ 3 ^ m * n + cvf p m := by
  have hkm := km_pos m
  have nodrop : ∀ j, j < km m + m → (tr n j).2.1 < km (tr n j).1 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [tr]; exact km_pos 0
    obtain ⟨b1, b2, b3⟩ := tr_basic n j
    by_contra hc
    have h3 := (lt_iff _ _).2 (Nat.le_of_not_lt hc)
    have h4 : 4 ^ j ≤ 4 ^ (km m + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    apply h1 j hj0 hj
    have : 2 ^ (tr n j).2.1 * s^[j] n < 2 ^ (tr n j).2.1 * n := by
      rw [b2]
      calc 3 ^ (tr n j).1 * n + cvf (tr n j).2.2 (tr n j).1 < 3 ^ (tr n j).1 * n + n := by omega
        _ = (3 ^ (tr n j).1 + 1) * n := by ring
        _ ≤ 2 ^ (tr n j).2.1 * n := Nat.mul_le_mul_right n h3
    exact Nat.lt_of_mul_lt_mul_left this
  have inv : ∀ j, j ≤ km m + m →
      (∀ i < (tr n j).1, (tr n j).2.2 i < km i) ∧
      (∀ i, i + 1 < (tr n j).1 → (tr n j).2.2 i < (tr n j).2.2 (i + 1)) ∧
      (∀ i < (tr n j).1, (tr n j).2.2 i < (tr n j).2.1 ∨
        ((tr n j).2.2 i = (tr n j).2.1 ∧ s^[j] n % 2 = 0)) := by
    intro j
    induction j with
    | zero => intro _; simp [tr]
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one (s^[j] n) with h | h
      · rw [tr_even n j h]
        dsimp only
        refine ⟨i1, i2, fun i hi => Or.inl ?_⟩
        rcases i3 i hi with a | a <;> omega
      · rw [tr_odd n j h]
        dsimp only
        have hlt : ∀ i < (tr n j).1, (tr n j).2.2 i < (tr n j).2.1 := by
          intro i hi
          rcases i3 i hi with a | a
          · exact a
          · omega
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · by_cases hio : i = (tr n j).1
          · rw [if_pos hio, hio]; exact nodrop j (by omega)
          · rw [if_neg hio]; exact i1 i (by omega)
        · have hio : i ≠ (tr n j).1 := by omega
          rw [if_neg hio]
          by_cases hio' : i + 1 = (tr n j).1
          · rw [if_pos hio']; exact hlt i (by omega)
          · rw [if_neg hio']; exact i2 i (by omega)
        · by_cases hio : i = (tr n j).1
          · rw [if_pos hio]
            right
            refine ⟨rfl, ?_⟩
            rw [iter_odd n j h]
            omega
          · rw [if_neg hio]
            left
            exact hlt i (by omega)
  obtain ⟨b1, b2, b3⟩ := tr_basic n (km m + m)
  have hdrop : km (tr n (km m + m)).1 ≤ (tr n (km m + m)).2.1 := by
    apply (lt_iff _ _).1
    by_contra hc
    have hc' := Nat.le_of_not_lt hc
    have : 2 ^ (tr n (km m + m)).2.1 * n ≤ 2 ^ (tr n (km m + m)).2.1 * s^[km m + m] n := by
      rw [b2]
      calc 2 ^ (tr n (km m + m)).2.1 * n ≤ 3 ^ (tr n (km m + m)).1 * n :=
            Nat.mul_le_mul_right n hc'
        _ ≤ _ := Nat.le_add_right _ _
    have := Nat.le_of_mul_le_mul_left this (by positivity)
    omega
  have ho : (tr n (km m + m)).1 = m := by
    rcases lt_trichotomy (tr n (km m + m)).1 m with hlt | heq | hgt
    · exfalso
      obtain ⟨J', hJ'⟩ : ∃ J', km m + m = J' + 1 := ⟨km m + m - 1, by omega⟩
      have hmo := tr_mono n J'
      rw [← hJ'] at hmo
      obtain ⟨c1, _, _⟩ := tr_basic n J'
      have hnd := nodrop J' (by omega)
      have k1 := km_strictMono.monotone (show (tr n J').1 ≤ m - 1 by omega)
      have k2 := km_strictMono (show m - 1 < m by omega)
      omega
    · exact heq
    · exfalso
      have k1 := km_strictMono.monotone (show m + 1 ≤ (tr n (km m + m)).1 by omega)
      have k2 := km_strictMono (show m < m + 1 by omega)
      omega
  have he : (tr n (km m + m)).2.1 = km m := by omega
  obtain ⟨i1, i2, _⟩ := inv (km m + m) le_rfl
  rw [ho] at i1 i2
  refine ⟨(tr n (km m + m)).2.2, ⟨i1, i2⟩, ?_⟩
  rw [ho, he] at b2
  exact Dvd.intro _ b2

end OMA.W3041

namespace OMA.W3041
open OMA.S_mo_504279

theorem dvd_mod_iff (K m n x : ℕ) : 2 ^ K ∣ 3 ^ m * (n % 2 ^ K) + x ↔ 2 ^ K ∣ 3 ^ m * n + x := by
  have h : 3 ^ m * (n % 2 ^ K) + x ≡ 3 ^ m * n + x [MOD 2 ^ K] :=
    Nat.ModEq.add_right x (Nat.ModEq.mul_left _ (Nat.mod_modEq n _))
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem row_zero : row 0 = [0] := by unfold row; rfl

theorem aux :
    (∀ m a : ℕ, a ∈ row m ↔
      (a < 2 ^ km m ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 ^ km m = a → IsStoppingTime n (km m + m))) ∧
    (∀ m n : ℕ, 0 < n → n % 2 ^ km m ∈ row m → ∀ j : ℕ, 0 < j → j < km m + m →
      n < s^[j] n) := by
  constructor
  · intro m a
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [row_zero, km_zero, List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨by norm_num, 1, fun n hn hna => ?_⟩
        unfold IsStoppingTime
        refine ⟨?_, fun j hj => ?_⟩
        · rw [pow_one] at hna
          rw [Function.iterate_one, s, if_pos hna]
          omega
        · have : j = 0 := by omega
          subst this; simp
      · rintro ⟨ha, N, hN⟩
        by_contra hne
        have ha1 : a = 1 := by omega
        have hst := hN (2 * N + 1) (by omega) (by rw [ha1]; omega)
        unfold IsStoppingTime at hst
        have := hst.1
        rw [Function.iterate_one, s, if_neg (by omega)] at this
        omega
    · rw [mem_row m a hm]
      constructor
      · rintro ⟨ha, p, hp, hd⟩
        refine ⟨ha, cvf p m + 1, fun n hn hna => ?_⟩
        have hd' : 2 ^ km m ∣ 3 ^ m * n + cvf p m :=
          (dvd_mod_iff _ _ _ _).1 (by rw [hna]; exact hd)
        unfold IsStoppingTime
        refine ⟨?_, fun j hj => ?_⟩
        · have e := fwd_end m n p hp hd'
          have h1 := (km_spec m).1
          have : 2 ^ km m * s^[km m + m] n < 2 ^ km m * n := by
            rw [e]
            calc 3 ^ m * n + cvf p m < 3 ^ m * n + n := by omega
              _ = (3 ^ m + 1) * n := by ring
              _ ≤ 2 ^ km m * n := Nat.mul_le_mul_right n h1
          exact Nat.lt_of_mul_lt_mul_left this
        · rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp
          · have := fwd_nodrop m n p hm hp hd' (by omega) j hj0 hj
            omega
      · rintro ⟨ha, N, hN⟩
        have hpos : 0 < 2 ^ km m := by positivity
        have hn1 : N + 4 ^ (km m + m) ≤ a + 2 ^ km m * (N + 4 ^ (km m + m)) := by
          have := Nat.le_mul_of_pos_left (N + 4 ^ (km m + m)) hpos
          omega
        have hna : (a + 2 ^ km m * (N + 4 ^ (km m + m))) % 2 ^ km m = a := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have hst := hN _ (le_trans (Nat.le_add_right _ _) hn1) hna
        unfold IsStoppingTime at hst
        obtain ⟨p, hp, hd⟩ := back m _ hm (le_trans (Nat.le_add_left _ _) hn1)
          (fun j _ hj => hst.2 j hj) hst.1
        refine ⟨ha, p, hp, ?_⟩
        rw [← hna]
        exact (dvd_mod_iff _ _ _ _).2 hd
  · intro m n hn hmem j hj0 hj
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [km_zero] at hj; omega
    · obtain ⟨_, p, hp, hd⟩ := (mem_row m _ hm).1 hmem
      exact fwd_nodrop m n p hm hp ((dvd_mod_iff _ _ _ _).1 hd) hn j hj0 hj

end OMA.W3041

theorem OMA.solution : type_of% @OMA.S_mo_504279.main := OMA.W3041.aux
