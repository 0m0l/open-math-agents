import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3
import Mathlib

/-!
A cofactor whose doubling has no carry has only digits less than half its base.
Two such digits cost at least a factor of two in the count of possible strings.
A prime below the logarithmic cutoff has enough digit positions for this saving
to absorb both the number of primes and the fixed progression and window factors.
-/

section

open Finset

private def smallDigits (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 => (smallDigits p m ×ˢ range ((p + 1) / 2)).image
      (fun z => z.1 + p ^ m * z.2)

private lemma card_smallDigits (p m : ℕ) :
    (smallDigits p m).card ≤ ((p + 1) / 2) ^ m := by
  induction m with
  | zero => simp [smallDigits]
  | succ m ih =>
    rw [smallDigits, pow_succ]
    exact card_image_le.trans (by
      rw [card_product, card_range]
      exact Nat.mul_le_mul_right _ ih)

private lemma mem_smallDigits {p q m : ℕ} (hp : 0 < p) (hq : q < p ^ m)
    (h : ∀ j ≤ m, 1 ≤ j → 2 * (q % p ^ j) < p ^ j) :
    q ∈ smallDigits p m := by
  induction m generalizing q with
  | zero =>
    simp only [pow_zero] at hq
    simpa [smallDigits] using (show q = 0 by omega)
  | succ m ih =>
    have hsplit := Nat.mod_add_div q (p ^ m)
    have hlow : q % p ^ m < p ^ m := Nat.mod_lt _ (pow_pos hp _)
    have htop := h (m + 1) le_rfl (Nat.succ_pos m)
    rw [Nat.mod_eq_of_lt hq, pow_succ] at htop
    have hdigit : 2 * (q / p ^ m) < p := by
      apply Nat.lt_of_mul_lt_mul_left
      calc
        p ^ m * (2 * (q / p ^ m)) = 2 * (p ^ m * (q / p ^ m)) := by ring
        _ ≤ 2 * q := Nat.mul_le_mul_left 2
          (by simpa only [mul_comm (p ^ m)] using Nat.div_mul_le_self q (p ^ m))
        _ < p ^ m * p := htop
    rw [smallDigits]
    refine mem_image.mpr ⟨(q % p ^ m, q / p ^ m), mem_product.mpr ⟨?_, ?_⟩, hsplit⟩
    · apply ih hlow
      intro j hj hjpos
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]
      exact h j (by omega) hjpos
    · exact mem_range.mpr (by omega)

private lemma digit_saving {p m u : ℕ} (hp : 2 ≤ p) (hm : 2 * u ≤ m) :
    2 ^ u * ((p + 1) / 2) ^ m ≤ p ^ m := by
  let d := (p + 1) / 2
  change 2 ^ u * d ^ m ≤ p ^ m
  have hd : 3 * d ≤ 2 * p := by dsimp [d]; omega
  have hd₂ : 2 * d ^ 2 ≤ p ^ 2 := by
    have hs := Nat.pow_le_pow_left hd 2
    nlinarith only [hs, Nat.zero_le (d ^ 2)]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  calc
    2 ^ u * d ^ (2 * u + r) = (2 * d ^ 2) ^ u * d ^ r := by
      rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ (p ^ 2) ^ u * p ^ r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hd₂ _) (Nat.pow_le_pow_left (by omega : d ≤ p) _)
    _ = p ^ (2 * u + r) := by rw [pow_add, pow_mul]

private lemma quadratic_le_two_pow {C s : ℕ} (h : 27 * C ≤ s) :
    C * (s + 1) ^ 2 ≤ 2 ^ s := by
  let r := s / 3
  have hr : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
  have hC : 9 * C ≤ r + 1 := by dsimp [r]; omega
  have hs : s + 1 ≤ 3 * (r + 1) := by dsimp [r]; omega
  calc
    C * (s + 1) ^ 2 ≤ C * (3 * (r + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = (9 * C) * (r + 1) ^ 2 := by ring
    _ ≤ (r + 1) * (r + 1) ^ 2 := Nat.mul_le_mul_right _ hC
    _ = (r + 1) ^ 3 := by ring
    _ ≤ (2 ^ r) ^ 3 := Nat.pow_le_pow_left hr _
    _ = 2 ^ (r * 3) := by rw [pow_mul]
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)

/-- There are enough base-`p` positions to save a factor absorbing the cutoff
and any fixed constant `A`. -/
private lemma cutoff_bounds (a A : ℕ) :
    ∃ J ≥ 2, ∀ T ≥ J, ∃ u : ℕ,
      A * (Nat.log 2 (T + 2)) ^ a ≤ 2 ^ u ∧
      ∀ p ≤ (Nat.log 2 (T + 2)) ^ a, p ^ (2 * u) ≤ T + 2 := by
  let C := 2 * a * (a + 1)
  let S := 27 * C + A
  refine ⟨2 ^ (2 ^ S) + 2, Nat.le_add_left _ _, ?_⟩
  intro T hT
  let g := Nat.log 2 (T + 2)
  let s := Nat.log 2 g
  let u := (a + 1) * (s + 1)
  have hg : 2 ^ S ≤ g := Nat.le_log_of_pow_le (by decide) (by omega)
  have hS : S ≤ s := Nat.le_log_of_pow_le (by decide) hg
  have hgpos : g ≠ 0 := ((Nat.two_pow_pos S).trans_le hg).ne'
  have hK : g ^ a ≤ 2 ^ ((s + 1) * a) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) g).le _
  refine ⟨u, ?_, ?_⟩
  · have hA : A ≤ 2 ^ (s + 1) :=
      (show A ≤ s + 1 by dsimp [S] at hS; omega).trans Nat.lt_two_pow_self.le
    calc
      A * g ^ a ≤ 2 ^ (s + 1) * 2 ^ ((s + 1) * a) := Nat.mul_le_mul hA hK
      _ = 2 ^ u := by rw [← pow_add]; congr 1; dsimp [u]; ring
  · intro p hp
    change p ≤ g ^ a at hp
    have hquadratic : C * (s + 1) ^ 2 ≤ 2 ^ s :=
      quadratic_le_two_pow (by dsimp [S] at hS; omega)
    have hexponent : (s + 1) * a * (2 * u) ≤ g := by
      calc
        _ = C * (s + 1) ^ 2 := by dsimp [C, u]; ring
        _ ≤ 2 ^ s := hquadratic
        _ ≤ g := Nat.pow_log_le_self _ hgpos
    calc
      p ^ (2 * u) ≤ (2 ^ ((s + 1) * a)) ^ (2 * u) := Nat.pow_le_pow_left (hp.trans hK) _
      _ = 2 ^ ((s + 1) * a * (2 * u)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hexponent
      _ ≤ T + 2 := Nat.pow_log_le_self _ (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3.H1 := by
  intro k M D a hM hD
  obtain ⟨J, hJ, hcut⟩ := cutoff_bounds a (D * (k + 1) * M)
  refine ⟨J, ?_⟩
  intro T hT
  let K := (Nat.log 2 (T + 2)) ^ a
  obtain ⟨u, hscale, hpower⟩ := hcut T hT
  have hMT : T + 2 ≤ M * T := by
    have := Nat.mul_le_mul_right T (show 2 ≤ M by omega)
    omega
  let P := (range K).filter (fun p => 2 ≤ p)
  let piece (p : ℕ) : Finset ℕ :=
    (smallDigits p (Nat.log p (M * T)) ×ˢ range (k + 1)).image
      (fun z => (p * z.1 + z.2 + 1) / M - 1)
  let U := P.biUnion piece
  have hpiece (p : ℕ) (hp : p ∈ P) : 2 ^ u * (piece p).card ≤ (k + 1) * (M * T) := by
    obtain ⟨hpK, hp₂⟩ := mem_filter.mp hp
    let m := Nat.log p (M * T)
    have hm : 2 * u ≤ m :=
      Nat.le_log_of_pow_le (by omega) ((hpower p (mem_range.mp hpK).le).trans hMT)
    have hcard : (piece p).card ≤ ((p + 1) / 2) ^ m * (k + 1) :=
      card_image_le.trans (by
        rw [card_product, card_range]
        exact Nat.mul_le_mul_right _ (card_smallDigits p m))
    calc
      2 ^ u * (piece p).card ≤ 2 ^ u * (((p + 1) / 2) ^ m * (k + 1)) :=
        Nat.mul_le_mul_left _ hcard
      _ = (k + 1) * (2 ^ u * ((p + 1) / 2) ^ m) := by ring
      _ ≤ (k + 1) * p ^ m := Nat.mul_le_mul_left _ (digit_saving hp₂ hm)
      _ ≤ (k + 1) * (M * T) := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hU : 2 ^ u * U.card ≤ K * ((k + 1) * (M * T)) := by
    have hP : P.card ≤ K := (card_filter_le _ _).trans_eq (card_range K)
    calc
      2 ^ u * U.card ≤ 2 ^ u * ∑ p ∈ P, (piece p).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, 2 ^ u * (piece p).card := mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, (k + 1) * (M * T) := sum_le_sum hpiece
      _ = P.card * ((k + 1) * (M * T)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hP
  have hcard : U.card ≤ T / D := by
    have hmul : 2 ^ u * (U.card * D) ≤ 2 ^ u * T := by
      calc
        _ = D * (2 ^ u * U.card) := by ring
        _ ≤ D * (K * ((k + 1) * (M * T))) := Nat.mul_le_mul_left _ hU
        _ = (D * (k + 1) * M * K) * T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hscale
    exact (Nat.le_div_iff_mul_le hD).mpr (Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos u))
  refine ⟨U, hcard, ?_⟩
  intro t ht htU p hp hpK i hi hmod
  by_contra hnone
  let n := M * (t + 1) - 1
  let q := n / p
  let m := Nat.log p (M * T)
  change n % p = i at hmod
  have hn := Nat.mod_add_div n p
  rw [hmod] at hn
  change i + p * q = n at hn
  have hsub : n - i = p * q := by omega
  have hq : (n - i) / p = q := by rw [hsub, Nat.mul_div_cancel_left _ hp.pos]
  change ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j) at hnone
  rw [hq] at hnone
  have hMt : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left _ (by omega)
  -- The factor p in p*q leaves at most log_p(M*T) digits for q.
  have hqbound : q < p ^ m := by
    apply Nat.lt_of_mul_lt_mul_left
    calc
      p * q < M * T := by dsimp [n] at hn; omega
      _ < p * p ^ m := by
        simpa only [m, pow_succ'] using Nat.lt_pow_succ_log_self hp.one_lt (M * T)
  have hqmem : q ∈ smallDigits p m :=
    mem_smallDigits hp.pos hqbound (fun j _ hj => Nat.lt_of_not_ge (fun h => hnone ⟨j, hj, h⟩))
  apply htU
  refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hpK, hp.two_le⟩, ?_⟩
  refine mem_image.mpr ⟨(q, i), mem_product.mpr ⟨hqmem, mem_range.mpr (by omega)⟩, ?_⟩
  change (p * q + i + 1) / M - 1 = t
  have hMn : 0 < M * (t + 1) := Nat.mul_pos (by omega) (by omega)
  rw [add_comm (p * q) i, hn, show n + 1 = M * (t + 1) by dsimp [n]; omega,
    Nat.mul_div_cancel_left _ (by omega)]
  omega

end
