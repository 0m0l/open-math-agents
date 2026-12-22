import OMAStatements.S_mo_161249
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular

namespace OMA.MO161249

def h : ℕ → ℕ
  | 0 => 2
  | m+1 => (m+2) * h m + (m+2) * (h m + 1)

def b : ℕ → ℕ → Bool
  | 0, i => decide (i = 1)
  | m+1, i => if i < (m+2) * h m then b m (i % h m)
      else if (i - (m+2) * h m) % (h m + 1) = 0 then true
      else b m ((i - (m+2) * h m) % (h m + 1) - 1)

lemma h_succ (m : ℕ) : h (m+1) = (m+2) * h m + (m+2) * (h m + 1) := rfl

lemma h_ge (m : ℕ) : m + 2 ≤ h m := by
  induction m with
  | zero => simp [h]
  | succ m ih => rw [h_succ]; nlinarith

lemma h_le_succ (m : ℕ) : 2 * h m + 1 ≤ h (m+1) := by
  rw [h_succ]; nlinarith

lemma h_mono : Monotone h := monotone_nat_of_le_succ (fun m => by have := h_le_succ m; omega)

lemma b_copy (m c t : ℕ) (hc : c < m+2) (ht : t < h m) : b (m+1) (c * h m + t) = b m t := by
  have h1 : c * h m + t < (m+2) * h m := by nlinarith
  simp only [b, if_pos h1]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

lemma b_unit (m j t : ℕ) (ht : t < h m) :
    b (m+1) ((m+2) * h m + j * (h m + 1) + 1 + t) = b m t := by
  have h1 : ¬ ((m+2) * h m + j * (h m + 1) + 1 + t < (m+2) * h m) := by omega
  have h2 : ((m+2) * h m + j * (h m + 1) + 1 + t - (m+2) * h m) % (h m + 1) = 1 + t := by
    rw [show (m+2) * h m + j * (h m + 1) + 1 + t - (m+2) * h m = (h m + 1) * j + (1 + t) by
      rw [Nat.mul_comm (h m + 1) j]; omega]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [b, if_neg h1, h2]
  simp

lemma b_prefix (K m t : ℕ) (hKm : K ≤ m) (ht : t < h K) : b m t = b K t := by
  induction m, hKm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have := h_mono hm
    have h2 := b_copy m 0 t (by omega) (by omega)
    simp only [zero_mul, zero_add] at h2
    rw [h2, ih]

lemma b_suffix1 (m s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ h m) : b (m+1) (h (m+1) - s) = b m (h m - s) := by
  have := b_unit m (m+1) (h m - s) (by omega)
  rw [← this]; congr 1; rw [h_succ]
  have : (m+2) * (h m + 1) = (m+1) * (h m + 1) + (h m + 1) := by ring
  omega

lemma b_suffix (K m s : ℕ) (hKm : K ≤ m) (hs1 : 1 ≤ s) (hs : s ≤ h K) :
    b m (h m - s) = b K (h K - s) := by
  induction m, hKm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have := h_mono hm
    rw [b_suffix1 m s hs1 (by omega), ih]

lemma syn (K m : ℕ) (hKm : K ≤ m) : ∀ i, i + h K ≤ h m → ∃ q, i ≤ q ∧ q ≤ i + h K + 1 ∧
    q + h K ≤ h m ∧ ∀ t < h K, b m (q + t) = b K t := by
  induction m, hKm using Nat.le_induction with
  | base =>
    intro i hi
    exact ⟨0, by omega, by omega, by omega, fun t _ => by simp⟩
  | succ m hm ih =>
    intro i hi
    have hKH : h K ≤ h m := h_mono hm
    have hK1 : 1 ≤ h K := by have := h_ge K; omega
    have hS := h_succ m
    set H := h m with hH
    have e1 : (m+2) * (H+1) = (m+1) * (H+1) + H + 1 := by ring
    by_cases hi1 : i < (m+2) * H
    · have hdm := Nat.div_add_mod i H
      set c := i / H
      set r := i % H
      have hr : r < H := Nat.mod_lt _ (by omega)
      have hc : c < m + 2 := by
        by_contra hc
        have := Nat.mul_le_mul_right H (show m + 2 ≤ c by omega)
        rw [Nat.mul_comm H c] at hdm; omega
      rw [Nat.mul_comm H c] at hdm
      have hcH : (c+1) * H ≤ (m+2) * H := Nat.mul_le_mul_right H hc
      have e2 : (c+1) * H = c * H + H := by ring
      by_cases hr2 : r + h K ≤ H
      · obtain ⟨q', h1, h2, h3, h4⟩ := ih r hr2
        refine ⟨c * H + q', by omega, by omega, by omega, fun t ht => ?_⟩
        rw [add_assoc, b_copy m c (q'+t) hc (by omega)]; exact h4 t ht
      · by_cases hc1 : c + 1 < m + 2
        · have hcH2 : (c+2) * H ≤ (m+2) * H := Nat.mul_le_mul_right H hc1
          have e3 : (c+2) * H = c * H + H + H := by ring
          refine ⟨(c+1) * H, by omega, by omega, by omega, fun t ht => ?_⟩
          rw [b_copy m (c+1) t hc1 (by omega)]; exact b_prefix K m t hm ht
        · have hc2 : c + 1 = m + 2 := by omega
          rw [hc2] at hcH e2
          refine ⟨(m+2) * H + 1, by omega, by omega, by omega, fun t ht => ?_⟩
          have := b_unit m 0 t (by omega)
          simp only [zero_mul, add_zero] at this
          rw [this]; exact b_prefix K m t hm ht
    · replace hi1 : (m+2) * H ≤ i := by omega
      have hdm := Nat.div_add_mod (i - (m+2) * H) (H+1)
      set j := (i - (m+2) * H) / (H+1)
      set r := (i - (m+2) * H) % (H+1)
      have hr : r < H + 1 := Nat.mod_lt _ (by omega)
      rw [Nat.mul_comm (H+1) j] at hdm
      have e4 : (j+1) * (H+1) = j * (H+1) + H + 1 := by ring
      have hj : j ≤ m + 1 := by
        by_contra hj
        have := Nat.mul_le_mul_right (H+1) (show m + 2 ≤ j by omega)
        omega
      have hjH : j * (H+1) ≤ (m+1) * (H+1) := Nat.mul_le_mul_right (H+1) hj
      by_cases hr0 : r = 0
      · refine ⟨(m+2) * H + j * (H+1) + 1 + 0, by omega, by omega, by omega, fun t ht => ?_⟩
        rw [add_zero, b_unit m j t (by omega)]; exact b_prefix K m t hm ht
      · by_cases hr2 : r - 1 + h K ≤ H
        · obtain ⟨q', h1, h2, h3, h4⟩ := ih (r - 1) hr2
          refine ⟨(m+2) * H + j * (H+1) + 1 + q', by omega, by omega, by omega, fun t ht => ?_⟩
          rw [add_assoc _ q' t, b_unit m j (q'+t) (by omega)]; exact h4 t ht
        · have hj2 : j + 1 ≤ m + 1 := by
            by_contra hj2
            have := Nat.mul_le_mul_right (H+1) (show m + 2 ≤ j + 1 by omega)
            omega
          have hjH2 : (j+1) * (H+1) ≤ (m+1) * (H+1) := Nat.mul_le_mul_right (H+1) hj2
          refine ⟨(m+2) * H + (j+1) * (H+1) + 1, by omega, by omega, by omega, fun t ht => ?_⟩
          rw [b_unit m (j+1) t (by omega)]; exact b_prefix K m t hm ht


def ω (i : ℤ) : Bool := if 0 ≤ i then b i.toNat i.toNat else b (-i).toNat (h (-i).toNat - (-i).toNat)

lemma ω_pos (M t : ℕ) (ht : t < h M) : ω t = b M t := by
  have h0 : (0:ℤ) ≤ (t:ℤ) := by omega
  simp only [ω, if_pos h0, Int.toNat_natCast]
  rcases le_total t M with htM | htM
  · exact (b_prefix t M t htM (by have := h_ge t; omega)).symm
  · exact b_prefix M t t htM ht

lemma ω_neg (M s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ h M) : ω (-(s:ℤ)) = b M (h M - s) := by
  have h0 : ¬ ((0:ℤ) ≤ -(s:ℤ)) := by omega
  simp only [ω, if_neg h0, neg_neg, Int.toNat_natCast]
  rcases le_total s M with h1 | h1
  · exact (b_suffix s M s h1 hs1 (by have := h_ge s; omega)).symm
  · exact b_suffix M s s h1 hs1 hs

def S : Set (ℤ → Bool) :=
  {x | ∀ (a : ℤ) (ℓ : ℕ), ∃ m q, q + ℓ ≤ h m ∧ ∀ i < ℓ, x (a + i) = b m (q + i)}

lemma S_shift {x : ℤ → Bool} (hx : x ∈ S) (k : ℤ) : (fun i => x (i + k)) ∈ S := by
  intro a ℓ
  obtain ⟨m, q, h1, h2⟩ := hx (a + k) ℓ
  exact ⟨m, q, h1, fun i hi => by simp only; rw [show a + (i:ℤ) + k = a + k + i by ring]; exact h2 i hi⟩

lemma ω_mem : ω ∈ S := by
  intro a ℓ
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |a| = A := ⟨|a|.toNat, by have := abs_nonneg a; omega⟩
  have ha1 : -(A:ℤ) ≤ a := by have := neg_abs_le a; omega
  have ha2 : a ≤ (A:ℤ) := by have := le_abs_self a; omega
  set M := A + ℓ with hM
  have hgM := h_ge M
  have hS := h_le_succ M
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (h M : ℤ) + a = q := ⟨((h M : ℤ) + a).toNat, by omega⟩
  refine ⟨M+1, q, by omega, fun i hi => ?_⟩
  by_cases hp : 0 ≤ a + (i:ℤ)
  · obtain ⟨p, hp'⟩ : ∃ p : ℕ, a + (i:ℤ) = p := ⟨(a + i).toNat, by omega⟩
    rw [hp', ω_pos M p (by omega), show q + i = 1 * h M + p by omega, b_copy M 1 p (by omega) (by omega)]
  · obtain ⟨s, hs'⟩ : ∃ s : ℕ, a + (i:ℤ) = -(s:ℤ) := ⟨(-(a + i)).toNat, by omega⟩
    rw [hs', ω_neg M s (by omega) (by omega), show q + i = 0 * h M + (h M - s) by omega,
      b_copy M 0 (h M - s) (by omega) (by omega)]

lemma UR {x : ℤ → Bool} (hx : x ∈ S) (K : ℕ) (a : ℤ) :
    ∃ n : ℤ, a ≤ n ∧ n ≤ a + h K + 1 ∧ ∀ t < h K, x (n + t) = b K t := by
  obtain ⟨m, q, hq, hx'⟩ := hx a (2 * h K + 1)
  have hmm : h m ≤ h (max m K) := h_mono (le_max_left _ _)
  have hK : h K ≤ h (max m K) := h_mono (le_max_right _ _)
  obtain ⟨q', h1, h2, h3, h4⟩ := syn K (max m K) (le_max_right _ _) q (by omega)
  refine ⟨a + ((q' - q : ℕ) : ℤ), by omega, by omega, fun t ht => ?_⟩
  have := hx' (q' - q + t) (by omega)
  have e : a + ((q' - q : ℕ) : ℤ) + (t:ℤ) = a + ((q' - q + t : ℕ) : ℤ) := by push_cast; ring
  rw [e, this, show q + (q' - q + t) = q' + t by omega,
    ← b_prefix m (max m K) (q' + t) (le_max_left _ _) (by omega), h4 t ht]

lemma word_occ {x y : ℤ → Bool} (hx : x ∈ S) (hy : y ∈ S) (a : ℤ) (ℓ : ℕ) :
    ∃ n : ℤ, ∀ i < ℓ, x (n + i) = y (a + i) := by
  obtain ⟨m, q, hq, hy'⟩ := hy a ℓ
  obtain ⟨n, -, -, hn⟩ := UR hx m 0
  refine ⟨n + q, fun i hi => ?_⟩
  rw [hy' i hi, ← hn (q + i) (by omega)]; congr 1; push_cast; ring

lemma thick {x y : ℤ → Bool} (hx : x ∈ S) (hy : y ∈ S) (a : ℤ) (ℓ1 ℓ2 : ℕ) :
    ∃ v ∈ S, (∀ i < ℓ1, v (a + i) = y (a + i)) ∧ ∃ n : ℤ, ∀ i < ℓ2, v (n + i) = x (n + i) := by
  obtain ⟨m1, α, hα, hy'⟩ := hy a ℓ1
  obtain ⟨m2, β, hβ, -⟩ := hx 0 ℓ2
  set m := m1 + h m2 + 1 with hm
  have hg2 := h_ge m2
  have hm1 : h m1 ≤ h m := h_mono (by omega)
  have hm2 : h m2 ≤ h m := h_mono (by omega)
  have hS := h_succ m
  set H := h m with hH
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = (m+1) * H + 1 := ⟨_, rfl⟩
  obtain ⟨n, hn1, hn2, hn⟩ := UR hx m2 (a - α + P)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = a - α + P + j := ⟨(n - (a - α + P)).toNat, by omega⟩
  have hjm : j ≤ m := by clear_value H; omega
  refine ⟨fun t => ω (t + (((j+1) * H + α : ℕ) - a)), S_shift ω_mem _, fun i hi => ?_, n, fun t ht => ?_⟩
  · have e : a + (i:ℤ) + ((((j+1) * H + α : ℕ) : ℤ) - a) = (((j+1) * H + (α + i) : ℕ) : ℤ) := by
      push_cast; ring
    have hb : (j+1) * H + (α + i) < h (m+1) := by
      have : (j+1) * H ≤ (m+1) * H := Nat.mul_le_mul_right H (by omega)
      have : (m+2) * H ≤ (m+2) * H + (m+2) * (H+1) := Nat.le_add_right _ _
      have e2 : (m+2) * H = (m+1) * H + H := by ring
      omega
    simp only
    rw [e, ω_pos (m+1) _ hb, b_copy m (j+1) (α + i) (by omega) (by omega),
      b_prefix m1 m (α + i) (by omega) (by omega), hy' i hi]
  · have e : n + (t:ℤ) + ((((j+1) * H + α : ℕ) : ℤ) - a) = (((m+2) * H + j * (H+1) + 1 + t : ℕ) : ℤ) := by
      rw [hj, hP]; push_cast; ring
    have hb : (m+2) * H + j * (H+1) + 1 + t < h (m+1) := by
      have : j * (H+1) ≤ m * (H+1) := Nat.mul_le_mul_right (H+1) hjm
      have e2 : (m+2) * (H+1) = m * (H+1) + 2 * H + 2 := by ring
      omega
    simp only
    rw [e, ω_pos (m+1) _ hb, b_unit m j t (by omega), b_prefix m2 m t (by omega) (by omega),
      hn t (by omega)]

def enc (i : ℤ) : ℕ := if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1
def dec (k : ℕ) : ℤ := if k % 2 = 0 then ((k/2 : ℕ) : ℤ) else -(((k+1)/2 : ℕ) : ℤ)

lemma dec_enc (i : ℤ) : dec (enc i) = i := by unfold enc dec; split_ifs <;> omega
lemma enc_dec (k : ℕ) : enc (dec k) = k := by unfold enc dec; split_ifs <;> omega
lemma enc_le {i : ℤ} {N : ℕ} (hi : -(N:ℤ) ≤ i) (hi' : i ≤ N) : enc i ≤ 2 * N := by
  unfold enc; split_ifs <;> omega
lemma dec_bound {k N : ℕ} (hk : k < 2 * N + 1) : -(N:ℤ) ≤ dec k ∧ dec k ≤ N := by
  unfold dec; split_ifs <;> omega

noncomputable instance msNat : MetricSpace (ℕ → Bool) := PiNat.metricSpace

def Xs : Set (ℕ → Bool) := {z | (fun i => z (enc i)) ∈ S}

lemma isClosed_Xs : IsClosed Xs := by
  have : Xs = ⋂ (a : ℤ), ⋂ (ℓ : ℕ), (fun z : ℕ → Bool => fun i : Fin ℓ => z (enc (a + i))) ⁻¹'
      {w | ∃ m q, q + ℓ ≤ h m ∧ ∀ i : Fin ℓ, w i = b m (q + i)} := by
    ext z
    simp only [Xs, S, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hz a ℓ
      obtain ⟨m, q, h1, h2⟩ := hz a ℓ
      exact ⟨m, q, h1, fun i => h2 i i.2⟩
    · intro hz a ℓ
      obtain ⟨m, q, h1, h2⟩ := hz a ℓ
      exact ⟨m, q, h1, fun i hi => h2 ⟨i, hi⟩⟩
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun ℓ =>
    (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply _)

instance : CompactSpace Xs := isCompact_iff_compactSpace.mp isClosed_Xs.isCompact

def sh (k : ℤ) (z : ℕ → Bool) : ℕ → Bool := fun j => z (enc (dec j + k))

lemma sh_mem (k : ℤ) (z : Xs) : sh k z.1 ∈ Xs := by
  have := S_shift (show (fun i => z.1 (enc i)) ∈ S from z.2) k
  simpa [Xs, sh, dec_enc] using this

lemma sh_cont (k : ℤ) : Continuous (fun z : Xs => (⟨sh k z.1, sh_mem k z⟩ : Xs)) :=
  by
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (enc (dec j + k))).comp continuous_subtype_val

noncomputable def T : Xs ≃ₜ Xs where
  toFun z := ⟨sh 1 z.1, sh_mem 1 z⟩
  invFun z := ⟨sh (-1) z.1, sh_mem (-1) z⟩
  left_inv z := by
    apply Subtype.ext; funext j; simp [sh, dec_enc, enc_dec]
  right_inv z := by
    apply Subtype.ext; funext j; simp [sh, dec_enc, enc_dec]
  continuous_toFun := sh_cont 1
  continuous_invFun := sh_cont (-1)

lemma T_apply (z : Xs) (i : ℤ) : (T z).1 (enc i) = z.1 (enc (i + 1)) := by
  show sh 1 z.1 (enc i) = _; simp [sh, dec_enc]

lemma Tsymm_apply (z : Xs) (i : ℤ) : (T.symm z).1 (enc i) = z.1 (enc (i - 1)) := by
  show sh (-1) z.1 (enc i) = _; simp [sh, dec_enc, sub_eq_add_neg]

lemma iterT (k : ℕ) (z : Xs) (i : ℤ) : (T^[k] z).1 (enc i) = z.1 (enc (i + k)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', T_apply, ih, show i + 1 + (k:ℤ) = i + ((k+1 : ℕ) : ℤ) by push_cast; ring]

lemma iterTs (k : ℕ) (z : Xs) (i : ℤ) : (T.symm^[k] z).1 (enc i) = z.1 (enc (i - k)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Tsymm_apply, ih, show i - 1 - (k:ℤ) = i - ((k+1 : ℕ) : ℤ) by push_cast; ring]

lemma iterZ (n : ℤ) (z : Xs) (i : ℤ) :
    (OMA.S_mo_161249.iterateZ T n z).1 (enc i) = z.1 (enc (i + n)) := by
  cases n with
  | ofNat k => simp only [OMA.S_mo_161249.iterateZ]; rw [iterT]; rfl
  | negSucc k =>
    simp only [OMA.S_mo_161249.iterateZ]; rw [iterTs, Int.negSucc_eq]; congr 2

lemma dist_small (z w : Xs) (N : ℕ)
    (hzw : ∀ i : ℤ, -(N:ℤ) ≤ i → i ≤ N → z.1 (enc i) = w.1 (enc i)) :
    dist z w ≤ (1/2) ^ (2 * N + 1) := by
  rw [Subtype.dist_eq]
  apply PiNat.mem_cylinder_iff_dist_le.1
  rw [PiNat.mem_cylinder_iff]
  intro k hk
  obtain ⟨h1, h2⟩ := dec_bound hk
  have := hzw (dec k) h1 h2
  rwa [enc_dec] at this

lemma ball_sub (w : Xs) (r : ℝ) (hr : 0 < r) : ∃ N : ℕ, ∀ v : Xs,
    (∀ i : ℤ, -(N:ℤ) ≤ i → i ≤ N → v.1 (enc i) = w.1 (enc i)) → dist v w < r := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (show (1/2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun v hv => lt_of_le_of_lt (dist_small v w N hv) (lt_of_le_of_lt ?_ hN)⟩
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma prox_of (z w : Xs) (hzw : ∀ N : ℕ, ∃ n : ℤ, ∀ i : ℤ, -(N:ℤ) ≤ i → i ≤ N →
    z.1 (enc (i + n)) = w.1 (enc (i + n))) : OMA.S_mo_161249.IsProximal T z w := by
  unfold OMA.S_mo_161249.IsProximal
  have hb : BddBelow (Set.range fun n : ℤ => dist (OMA.S_mo_161249.iterateZ T n z)
      (OMA.S_mo_161249.iterateZ T n w)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  apply le_antisymm _ (le_ciInf fun n => dist_nonneg)
  by_contra hpos
  push Not at hpos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (show (1/2 : ℝ) < 1 by norm_num)
  obtain ⟨n, hn⟩ := hzw N
  have h1 := ciInf_le hb n
  have h2 := dist_small (OMA.S_mo_161249.iterateZ T n z) (OMA.S_mo_161249.iterateZ T n w) N
    (fun i hi hi' => by rw [iterZ, iterZ]; exact hn i hi hi')
  have h3 : (1/2 : ℝ) ^ (2 * N + 1) ≤ (1/2) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

lemma minimal : OMA.S_mo_161249.IsMinimal T := by
  intro z
  rw [Metric.dense_iff]
  intro w r hr
  obtain ⟨N, hN⟩ := ball_sub w r hr
  obtain ⟨n, hn⟩ := word_occ (show (fun i => z.1 (enc i)) ∈ S from z.2)
    (show (fun i => w.1 (enc i)) ∈ S from w.2) (-(N:ℤ)) (2 * N + 1)
  refine ⟨OMA.S_mo_161249.iterateZ T (n + N) z, ?_, ⟨n + N, rfl⟩⟩
  rw [Metric.mem_ball]
  apply hN
  intro i hi hi'
  rw [iterZ]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, i + N = t := ⟨(i + N).toNat, by omega⟩
  have := hn t (by omega)

  rw [show i + (n + N) = n + t by omega, this, show -(N:ℤ) + t = i by omega]

def p0 : Xs := ⟨fun k => ω (dec k), by show (fun i => ω (dec (enc i))) ∈ S; simpa [dec_enc] using ω_mem⟩

lemma not_distal (z : Xs) : ¬ OMA.S_mo_161249.IsDistalPoint T z := by
  intro hd
  let O : ℕ → Set Xs := fun N => {v | ∃ n : ℤ, ∀ i : ℤ, -(N:ℤ) ≤ i → i ≤ N →
    v.1 (enc (i + n)) = z.1 (enc (i + n))}
  have hO : ∀ N, IsOpen (O N) := by
    intro N
    rw [Metric.isOpen_iff]
    rintro v ⟨n, hn⟩
    refine ⟨(1/2) ^ (2 * (N + n.natAbs)), by positivity, fun u hu => ⟨n, fun i hi hi' => ?_⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq] at hu
    rw [← hn i hi hi']
    exact PiNat.apply_eq_of_dist_lt hu (enc_le (by omega) (by omega))
  have hD : ∀ N, Dense (O N) := by
    intro N
    rw [Metric.dense_iff]
    intro w r hr
    obtain ⟨N', hN'⟩ := ball_sub w r hr
    obtain ⟨v0, hv0, hv1, n, hv2⟩ := thick (show (fun i => z.1 (enc i)) ∈ S from z.2)
      (show (fun i => w.1 (enc i)) ∈ S from w.2) (-(N':ℤ)) (2 * N' + 1) (2 * N + 1)
    have hmem : (fun k => v0 (dec k)) ∈ Xs := by
      show (fun i => v0 (dec (enc i))) ∈ S
      simpa [dec_enc] using hv0
    refine ⟨⟨_, hmem⟩, ?_, ⟨n + N, fun i hi hi' => ?_⟩⟩
    · rw [Metric.mem_ball]
      apply hN'
      intro i hi hi'
      obtain ⟨t, ht⟩ : ∃ t : ℕ, i + N' = t := ⟨(i + N').toNat, by omega⟩
      have := hv1 t (by omega)
      simp only [dec_enc]
      rw [show i = -(N':ℤ) + t by omega, this]
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, i + N = t := ⟨(i + N).toNat, by omega⟩
      have := hv2 t (by omega)
      simp only [dec_enc]
      rw [show i + (n + N) = n + t by omega, this]
  have hI := dense_iInter_of_isOpen_nat hO hD
  have hp : p0 ≠ T p0 := by
    intro hp
    have := congrArg (fun q : Xs => q.1 (enc 0)) hp
    simp only [T_apply] at this
    simp only [p0, dec_enc] at this
    rw [show (0:ℤ) + 1 = ((1:ℕ):ℤ) by norm_num, ω_pos 0 1 (by simp [h])] at this
    simp [ω, b] at this
  have hne : ({v : Xs | v ≠ z}).Nonempty := by
    by_cases hz : z = p0
    · exact ⟨T p0, fun h' => hp (hz ▸ h').symm⟩
    · exact ⟨p0, fun h' => hz h'.symm⟩
  obtain ⟨v, hv1, hv2⟩ := hI.inter_open_nonempty _ (isOpen_ne) hne
  apply hv1
  apply hd v
  apply prox_of
  intro N
  obtain ⟨n, hn⟩ := Set.mem_iInter.1 hv2 N
  exact ⟨n, fun i hi hi' => (hn i hi hi').symm⟩

end OMA.MO161249

theorem OMA.solution : type_of% @OMA.S_mo_161249.main := by
  refine ⟨OMA.MO161249.Xs, inferInstance, inferInstance, ⟨OMA.MO161249.p0⟩,
    inferInstance, OMA.MO161249.T, OMA.MO161249.minimal, ?_⟩
  rintro ⟨x, hx, -⟩
  exact OMA.MO161249.not_distal x hx
