import OMAStatements.S_mo_306756
import Mathlib

namespace OMA.P_mo_306756
open OMA.S_mo_306756

theorem foldl_sum (f : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun acc d => acc + f d) 0 = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp

theorem delta_eq (m : Nat) (h : Nat → Nat) :
    deltaFromHilbert m h = ∑ d ∈ Finset.range m, (m - h d) := foldl_sum _ m

theorem two_s (d : Nat) : 2 * spaceDim d = (d + 1) * (d + 2) := by
  unfold spaceDim
  have : 2 ∣ (d + 1) * (d + 2) := by
    rcases Nat.even_or_odd d with ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨(e + e + 1) * (e + 1), by subst he; ring⟩
    · exact ⟨(e + 1) * (2 * e + 3), by subst he; ring⟩
  omega

theorem s_ge (d : Nat) : d + 1 ≤ spaceDim d := by
  have := two_s d; nlinarith

theorem s_mono {d e : Nat} (h : d ≤ e) : spaceDim d ≤ spaceDim e := by
  have h1 := two_s d; have h2 := two_s e
  have : (d + 1) * (d + 2) ≤ (e + 1) * (e + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem part4_aux (m : Nat) : ∀ k : Nat, k * (k + 1) ≤ 2 * m →
    6 * (∑ d ∈ Finset.range k, (m - spaceDim d)) + k * (k + 1) * (k + 2) = 6 * k * m := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by nlinarith)
    rw [Finset.sum_range_succ]
    have ht := two_s k
    have hle : spaceDim k ≤ m := by nlinarith
    obtain ⟨m', rfl⟩ : ∃ m', m = spaceDim k + m' := ⟨m - spaceDim k, by omega⟩
    rw [show spaceDim k + m' - spaceDim k = m' by omega]
    nlinarith [ih', ht]

theorem ax_eq : ∀ i j : Fin 3, axes3 i j = if i = j then 1 else 0 := by decide

theorem cp_eq : ∀ i j : Fin 3, coplanar3 i j =
    if (i = j ∧ j ≠ 2) ∨ (i = 2 ∧ j ≠ 2) then 1 else 0 := by decide

end OMA.P_mo_306756

open OMA.S_mo_306756 OMA.P_mo_306756 in
/-- Rewrite each delta-invariant as a finite sum, then termwise/induction arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_306756.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro m h hm h0
    rw [delta_eq]
    have : m - h 0 ≤ ∑ d ∈ Finset.range m, (m - h d) :=
      Finset.single_le_sum (f := fun d => m - h d) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hm)
    omega
  · intro m
    rw [delta_eq]
    have : ∑ d ∈ Finset.range m, (m - planeHilbert m d)
        = ∑ d ∈ Finset.range m, (m - 1 - d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have := Finset.mem_range.mp hd
      unfold planeHilbert planeDim; simp only [Nat.min_def]; split_ifs <;> omega
    rw [this, Finset.sum_range_reflect (fun d => d) m]
    rw [mul_comm, Finset.sum_range_id_mul_two]
  · intro m h hh
    rw [delta_eq, delta_eq]
    apply Finset.sum_le_sum
    intro d _
    have := hh d
    unfold spaceGenHilbert; simp only [Nat.min_def]; split_ifs <;> omega
  · intro k r hr
    dsimp only
    rw [delta_eq]
    set m := k * (k + 1) / 2 + r with hm
    have hdiv : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨e, he⟩ | ⟨e, he⟩
      · exact ⟨e * (k + 1), by subst he; ring⟩
      · exact ⟨k * (e + 1), by subst he; ring⟩
    have h2m : k * (k + 1) ≤ 2 * m := by omega
    have hkm : k ≤ m := by
      rcases k with _ | k
      · omega
      · nlinarith
    have hsk : m ≤ spaceDim k := by
      have := two_s k
      have := Nat.div_mul_cancel hdiv
      have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    rw [← Finset.sum_range_add_sum_Ico _ hkm]
    have hz : ∑ d ∈ Finset.Ico k m, (m - spaceGenHilbert m d) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have := (Finset.mem_Ico.mp hd).1
      have := s_mono this
      unfold spaceGenHilbert; simp only [Nat.min_def]; split_ifs <;> omega
    have hc : ∑ d ∈ Finset.range k, (m - spaceGenHilbert m d)
        = ∑ d ∈ Finset.range k, (m - spaceDim d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_range.mp hd
      have : spaceDim d ≤ m := by
        rcases k with _ | k
        · omega
        · have := s_mono (show d ≤ k by omega)
          have := two_s k
          nlinarith
      unfold spaceGenHilbert; simp only [Nat.min_def]; split_ifs <;> omega
    rw [hz, add_zero, hc]
    have := part4_aux m k h2m
    omega
  · intro m hm
    rw [delta_eq, delta_eq]
    apply Finset.sum_lt_sum
    · intro d _
      have := s_ge d
      unfold spaceGenHilbert planeHilbert planeDim; simp only [Nat.min_def]; split_ifs <;> omega
    · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      have : spaceDim 1 = 3 := by decide
      unfold spaceGenHilbert planeHilbert planeDim; simp only [Nat.min_def]; split_ifs <;> omega
  · intro u
    refine ⟨u, ?_⟩
    funext i
    fin_cases i <;> simp [evalLinear3, ax_eq]
  · rintro ⟨L, hL⟩
    have h0 := congrFun hL 0
    have h1 := congrFun hL 1
    have h2 := congrFun hL 2
    simp [evalLinear3, cp_eq] at h0 h1 h2
    omega
  · intro u
    refine ⟨u 0, u 2 - u 0 - u 1, u 1, ?_⟩
    funext i
    fin_cases i <;> simp [evalQuadXY3, cp_eq] <;> ring
  · intro k n
    unfold inSemigroup3
    constructor
    · rintro ⟨a, b, c, rfl⟩
      rcases Nat.eq_zero_or_pos b with hb | hb
      · rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hb hc; left; simp
        · right; nlinarith
      · right; nlinarith
    · rintro (h | h)
      · exact ⟨n / 3, 0, 0, by simp; omega⟩
      · have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases this with h' | h' | h'
        · exact ⟨n / 3, 0, 0, by simp; omega⟩
        · have : 3 * k + 1 ≤ n := by omega
          exact ⟨(n - (3 * k + 1)) / 3, 1, 0, by simp; omega⟩
        · have : 3 * k + 2 ≤ n := by omega
          exact ⟨(n - (3 * k + 2)) / 3, 0, 1, by simp; omega⟩
  · intro k
    unfold gapCount3
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring]
      simp only [List.range_succ, List.filter_append, List.length_append] at ih ⊢
      rw [ih]
      have e0 : (3 * k) % 3 = 0 := by omega
      have e1 : (3 * k + 1) % 3 = 1 := by omega
      have e2 : (3 * k + 1 + 1) % 3 = 2 := by omega
      simp [e0, e1, e2]
      omega
  · intro d hd
    rcases Nat.even_or_odd' d with ⟨e, rfl | rfl⟩
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      unfold castelnuovoP3
      rw [show 2 * (f + 1) / 2 - 1 = f by omega, show (2 * (f + 1) + 1) / 2 - 1 = f by omega,
        show 2 * (f + 1) - 2 = 2 * f by omega]
      simp only [show (2 * (f + 1)) % 2 = 0 by omega, if_true]
      ring
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      unfold castelnuovoP3
      rw [show (2 * (f + 1) + 1) / 2 - 1 = f by omega,
        show (2 * (f + 1) + 1 + 1) / 2 - 1 = f + 1 by omega,
        show 2 * (f + 1) + 1 - 1 = 2 * (f + 1) by omega,
        show 2 * (f + 1) + 1 - 3 = 2 * f by omega]
      simp only [show (2 * (f + 1) + 1) % 2 = 1 by omega, if_neg (by omega : ¬ (1 = 0))]
      ring
  · intro d a b hab ha hb
    subst hab
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    unfold castelnuovoP3
    simp only [Nat.add_sub_cancel]
    obtain ⟨e, he | he⟩ := Nat.even_or_odd' (a' + b')
    · rw [show (a' + 1 + (b' + 1)) / 2 - 1 = e by omega,
        show (a' + 1 + (b' + 1) + 1) / 2 - 1 = e by omega]
      zify at he ⊢
      nlinarith [sq_nonneg ((a' : ℤ) - b')]
    · rw [show (a' + 1 + (b' + 1)) / 2 - 1 = e by omega,
        show (a' + 1 + (b' + 1) + 1) / 2 - 1 = e + 1 by omega]
      zify at he ⊢
      nlinarith [sq_nonneg ((a' : ℤ) - b' - 1), sq_nonneg ((a' : ℤ) - b' + 1)]
  · intro d hd
    unfold castelnuovoP3 planeMaxGenus
    rcases Nat.even_or_odd' d with ⟨e, rfl | rfl⟩
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
      rw [show 2 * (f + 2) / 2 - 1 = f + 1 by omega, show (2 * (f + 2) + 1) / 2 - 1 = f + 1 by omega,
        show 2 * (f + 2) - 1 = 2 * f + 3 by omega, show 2 * (f + 2) - 2 = 2 * (f + 1) by omega,
        show (2 * f + 3) * (2 * (f + 1)) = 2 * ((2 * f + 3) * (f + 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      nlinarith
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
      rw [show (2 * (f + 2) + 1) / 2 - 1 = f + 1 by omega,
        show (2 * (f + 2) + 1 + 1) / 2 - 1 = f + 2 by omega,
        show 2 * (f + 2) + 1 - 1 = 2 * (f + 2) by omega,
        show 2 * (f + 2) + 1 - 2 = 2 * f + 3 by omega,
        show 2 * (f + 2) * (2 * f + 3) = 2 * ((f + 2) * (2 * f + 3)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      nlinarith
