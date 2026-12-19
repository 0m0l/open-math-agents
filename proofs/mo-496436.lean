import OMAStatements.S_mo_496436
import Mathlib

namespace OMA.W260

def pd : ℕ → Bool
  | n => if h : n % 2 = 0 then false else !pd (n / 2)
decreasing_by omega

lemma pd_even (m : ℕ) : pd (2 * m) = false := by
  rw [pd]; simp

lemma pd_odd (m : ℕ) : pd (2 * m + 1) = !pd m := by
  rw [pd]
  have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [h2]

lemma pd_per (K : ℕ) : ∀ j r : ℕ, r + 1 < 2 ^ K → pd (j * 2 ^ K + r) = pd r := by
  induction K with
  | zero => intro j r h; simp at h
  | succ K ih =>
    intro j r h
    rcases Nat.even_or_odd' r with ⟨s, rfl | rfl⟩
    · have : j * 2 ^ (K + 1) + 2 * s = 2 * (j * 2 ^ K + s) := by ring
      rw [this, pd_even, pd_even]
    · have : j * 2 ^ (K + 1) + (2 * s + 1) = 2 * (j * 2 ^ K + s) + 1 := by ring
      rw [this, pd_odd, pd_odd, ih j s (by rw [pow_succ] at h; omega)]

lemma pd_recog (K : ℕ) : ∀ n : ℕ, (∀ i < 4 * 2 ^ K, pd (n + i) = pd i) → 2 ^ K ∣ n := by
  induction K with
  | zero => intro n _; simp
  | succ K ih =>
    intro n h
    rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩
    · have h' : ∀ i < 4 * 2 ^ K, pd (a + i) = pd i := by
        intro i hi
        have := h (2 * i + 1) (by rw [pow_succ]; omega)
        have e : 2 * a + (2 * i + 1) = 2 * (a + i) + 1 := by ring
        rw [e, pd_odd, pd_odd] at this
        simpa using this
      obtain ⟨c, hc⟩ := ih a h'
      exact ⟨c, by rw [hc, pow_succ]; ring⟩
    · exfalso
      have h0 := h 0 (by positivity)
      have hpos : 0 < 2 ^ (K + 1) := by positivity
      have h2 := h 2 (by omega)
      have e0 : 2 * a + 1 + 0 = 2 * a + 1 := by ring
      have e2 : 2 * a + 1 + 2 = 2 * (a + 1) + 1 := by ring
      have z0 : pd 0 = false := by simpa using pd_even 0
      have z2 : pd 2 = false := by simpa using pd_even 1
      rw [e0, pd_odd, z0] at h0
      rw [e2, pd_odd, z2] at h2
      rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
      · rw [pd_even] at h0; simp at h0
      · have : 2 * b + 1 + 1 = 2 * (b + 1) := by ring
        rw [this, pd_even] at h2; simp at h2

def S : Set (ℕ → Bool) := {y | ∀ L, ∃ m, ∀ i < L, y i = pd (m + i)}

lemma pd_mem : pd ∈ S := fun _ => ⟨0, fun i _ => by simp⟩

lemma shift_mem {y : ℕ → Bool} (hy : y ∈ S) : (fun i => y (i + 1)) ∈ S := by
  intro L
  obtain ⟨m, hm⟩ := hy (L + 1)
  exact ⟨m + 1, fun i hi => by show y (i + 1) = _; rw [hm (i + 1) (by omega)]; congr 1; ring⟩

lemma minimal {y z : ℕ → Bool} (hy : y ∈ S) (hz : z ∈ S) (L : ℕ) :
    ∃ n, ∀ i < L, y (n + i) = z i := by
  obtain ⟨m, hm⟩ := hz L
  obtain ⟨K, hK⟩ : ∃ K, m + L + 1 < 2 ^ K := ⟨m + L + 1, Nat.lt_two_pow_self⟩
  set P := 2 ^ K with hP
  obtain ⟨q, hq⟩ := hy (2 * P)
  have hdm := Nat.div_add_mod q P
  have hmod := Nat.mod_lt q (show 0 < P by positivity)
  set c := q / P
  refine ⟨(c + 1) * P - q + m, fun i hi => ?_⟩
  have e1 : (c + 1) * P = P * c + P := by ring
  rw [hq _ (by omega), hm i hi]
  have e2 : q + ((c + 1) * P - q + m + i) = (c + 1) * P + (m + i) := by omega
  rw [e2, pd_per K (c + 1) (m + i) (by omega)]

lemma aperiodic {y : ℕ → Bool} (hy : y ∈ S) (n : ℕ) (hn : 0 < n)
    (hp : ∀ i, y (i + n) = y i) : False := by
  obtain ⟨m, hm⟩ := minimal hy pd_mem (4 * 2 ^ n + n)
  have : 2 ^ n ∣ n := by
    apply pd_recog n n
    intro i hi
    rw [← hm (n + i) (by omega), ← hm i (by omega)]
    rw [show m + (n + i) = (m + i) + n by ring, hp]
  have := Nat.le_of_dvd hn this
  have := Nat.lt_two_pow_self (n := n)
  omega

lemma S_closed : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hy
  obtain ⟨L, hL⟩ := hy
  apply Filter.mem_of_superset ((PiNat.isOpen_cylinder _ y L).mem_nhds (PiNat.self_mem_cylinder y L))
  intro z hz hzS
  obtain ⟨m, hm⟩ := hzS L
  obtain ⟨i, hi, hne⟩ := hL m
  apply hne
  rw [← hm i hi]
  exact ((PiNat.mem_cylinder_iff.mp hz) i hi).symm

end OMA.W260

open OMA.W260 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496436.main) := by
  intro hmain
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp S_closed.isCompact
  let T : S → S := fun y => ⟨fun i => y.1 (i + 1), shift_mem y.2⟩
  have hTit : ∀ n (y : S) i, (T^[n] y).1 i = y.1 (i + n) := by
    intro n
    induction n with
    | zero => intro y i; simp
    | succ n ih =>
      intro y i
      rw [Function.iterate_succ_apply', ]
      show (T^[n] y).1 (i + 1) = _
      rw [ih, show i + 1 + n = i + (n + 1) by ring]
  have hTc : Continuous T :=
    Continuous.subtype_mk (f := fun y : S => fun i => y.1 (i + 1))
      (continuous_pi fun i => (continuous_apply (i + 1)).comp continuous_subtype_val)
      (fun y => shift_mem y.2)
  have hdense : ∀ x : S, Dense (Set.range (fun n : ℕ => T^[n] x)) := by
    intro x
    rw [Metric.dense_iff]
    intro z ε hε
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨n, hn⟩ := minimal x.2 z.2 L
    refine ⟨T^[n] x, ?_, n, rfl⟩
    rw [Metric.mem_ball]
    have : (T^[n] x).1 ∈ PiNat.cylinder z.1 L := by
      rw [PiNat.mem_cylinder_iff]
      intro i hi
      rw [hTit, ← hn i hi, add_comm]
    have := PiNat.mem_cylinder_iff_dist_le.mp this
    exact lt_of_le_of_lt this hL
  have haper : ∀ x : S, ∀ n : ℕ, 0 < n → T^[n] x ≠ x := by
    intro x n hn he
    apply aperiodic x.2 n hn
    intro i
    rw [← hTit, he]
  have hexp : OMA.S_mo_496436.expansive T := by
    refine Or.inl ⟨1 / 2, by norm_num, fun x y hne => ?_⟩
    have : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp this
    refine ⟨i, ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hlt : dist (T^[i] x).1 (T^[i] y).1 < (1 / 2) ^ 0 := by
      have : dist (T^[i] x) (T^[i] y) = dist (T^[i] x).1 (T^[i] y).1 := rfl
      rw [← this]; norm_num; linarith
    have := PiNat.apply_eq_of_dist_lt hlt (le_refl 0)
    rw [hTit, hTit] at this
    simp at this
    exact hi this
  obtain ⟨y, hyx, n, hnm, h1, h2⟩ := hmain S T hTc hdense haper hexp ⟨pd, pd_mem⟩
  apply hyx
  refine tendsto_nhds_unique h2 ?_
  rw [Metric.tendsto_atTop] at h1 ⊢
  intro ε hε
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨N, hN⟩ := h1 ((1 / 2) ^ (4 * 2 ^ L)) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have hk1 := hN k hk
  have hagree : ∀ i < 4 * 2 ^ L, pd (n k + i) = pd i := by
    intro i hi
    have := PiNat.apply_eq_of_dist_lt (x := (T^[n k] ⟨pd, pd_mem⟩ : S).1) (y := pd) hk1 hi.le
    rw [hTit] at this
    rw [add_comm]; exact this
  obtain ⟨c, hc⟩ := pd_recog L (n k) hagree
  have hcyl : (T^[2 * n k] ⟨pd, pd_mem⟩ : S).1 ∈ PiNat.cylinder pd L := by
    rw [PiNat.mem_cylinder_iff]
    intro i hi
    rw [hTit]
    have e : i + 2 * n k = c * 2 ^ (L + 1) + i := by rw [hc, pow_succ]; ring
    rw [e]
    apply pd_per
    have := Nat.lt_two_pow_self (n := L)
    rw [pow_succ]; omega
  exact lt_of_le_of_lt (PiNat.mem_cylinder_iff_dist_le.mp hcyl) hL

