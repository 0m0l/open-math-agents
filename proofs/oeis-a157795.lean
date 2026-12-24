import OMAStatements.S_oeis_a157795
import Mathlib
-- Credit: @pankajarm

open Finset

namespace OMA.S_oeis_a157795

theorem adm_sub {n : ℕ} {S : Finset (ℕ × ℕ)} (h : Admissible n S) :
    S ⊆ range (n + 1) ×ˢ range (n + 1) := by
  intro p hp
  have := h.1 p hp
  simp only [mem_product, mem_range]
  omega

theorem bdd (n : ℕ) : BddAbove {k : ℕ | ∃ S : Finset (ℕ × ℕ), Admissible n S ∧ S.card = k} := by
  refine ⟨(n + 1) * (n + 1), ?_⟩
  rintro k ⟨S, hS, rfl⟩
  have := card_le_card (adm_sub hS)
  simpa using this

theorem le_max {n : ℕ} {S : Finset (ℕ × ℕ)} (h : Admissible n S) : S.card ≤ maximum n :=
  le_csSup (bdd n) ⟨S, h, rfl⟩

theorem max_spec (n : ℕ) : ∃ S : Finset (ℕ × ℕ), Admissible n S ∧ S.card = maximum n := by
  have hne : ({k : ℕ | ∃ S : Finset (ℕ × ℕ), Admissible n S ∧ S.card = k}).Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  exact Nat.sSup_mem hne (bdd n)

def AdmB (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ range 3, ∀ y ∈ range 3, ∀ r ∈ range 3, 0 < r → (x, y) ∈ S → (x + r, y) ∈ S →
    (x, y + r) ∉ S

instance (S : Finset (ℕ × ℕ)) : Decidable (AdmB S) := by unfold AdmB; infer_instance

theorem check2 : ∀ S ∈ (((range 3) ×ˢ (range 3)).filter (fun p => p.1 + p.2 ≤ 2)).powerset,
    AdmB S → S.card ≤ 4 := by decide +kernel

theorem part1 : maximum 2 = 4 := by
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := max_spec 2
    rw [← hc]
    apply check2
    · rw [mem_powerset]
      intro p hp
      have := hS.1 p hp
      simp only [mem_filter, mem_product, mem_range]
      omega
    · intro x _ y _ r _ hr h1 h2
      exact hS.2 x y r hr h1 h2
  · have : Admissible 2 {(1, 0), (2, 0), (0, 1), (0, 2)} := by
      constructor
      · intro u hu; simp at hu; rcases hu with rfl|rfl|rfl|rfl <;> simp
      · intro x y r hr h1 h2 h3
        simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2 h3
        omega
    exact le_max this

theorem corner_free_part {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : Admissible n S) (v : ℕ × ℕ) :
    IsCornerFree ((((S ×ˢ S).filter (fun pq => pq.1 + pq.2 = v)).image Prod.fst :
      Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro x1 y1 x2 y2 ⟨h1, h2, h3, he⟩
  simp only [coe_image, coe_filter, Set.mem_image, Set.mem_setOf_eq, mem_product,
    Prod.exists] at h1 h2 h3
  obtain ⟨a1, b1, c1, d1, ⟨⟨m1, n1⟩, e1⟩, f1⟩ := h1
  obtain ⟨a2, b2, c2, d2, ⟨⟨m2, n2⟩, e2⟩, f2⟩ := h2
  obtain ⟨a3, b3, c3, d3, ⟨⟨m3, n3⟩, e3⟩, f3⟩ := h3
  simp only [Prod.mk.injEq, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e1 e2 e3 f1 f2 f3
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply hS.2 a1 b1 (a3 - a1) (by omega) m1
    · convert m3 using 2 <;> omega
    · convert m2 using 2 <;> omega
  · apply hS.2 c1 d1 (a1 - a3) (by omega) n1
    · convert n3 using 2 <;> omega
    · convert n2 using 2 <;> omega

theorem density_bound (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    (hn : cornersTheoremBound (ε ^ 2 / 4 / 9) ≤ n + 1) :
    (maximum n : ℝ) < ε * ((n : ℝ) + 1) ^ 2 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨S, hS, hc⟩ := max_spec n
  rw [← hc] at hcon
  set t := (range (2 * n + 1)) ×ˢ (range (2 * n + 1)) with ht
  have hmaps : ∀ pq ∈ S ×ˢ S, pq.1 + pq.2 ∈ t := by
    intro pq hpq
    rw [mem_product] at hpq
    have a := adm_sub hS hpq.1
    have b := adm_sub hS hpq.2
    simp only [mem_product, mem_range] at a b
    simp only [ht, mem_product, mem_range, Prod.fst_add, Prod.snd_add]
    omega
  have htne : t.Nonempty := ⟨(0, 0), by simp [ht]⟩
  have hb : #t • ((S.card : ℝ) ^ 2 / ((2 * n + 1 : ℝ) ^ 2)) ≤ #(S ×ˢ S) := by
    rw [card_product, card_product, card_range, nsmul_eq_mul]
    push_cast
    apply le_of_eq
    field_simp
  obtain ⟨v, -, hv⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps htne hb
  set F := (S ×ˢ S).filter (fun pq => pq.1 + pq.2 = v) with hF
  have hinj : Set.InjOn Prod.fst (F : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' (e : p = p')
    simp only [hF, coe_filter, Set.mem_setOf_eq] at hpq hpq'
    subst e
    have := hpq.2.trans hpq'.2.symm
    simp only [Prod.mk.injEq, true_and]
    exact add_left_cancel this
  have hCcard : #(F.image Prod.fst) = #F := card_image_of_injOn hinj
  have hsub : F.image Prod.fst ⊆ range (n + 1) ×ˢ range (n + 1) := by
    intro p hp
    simp only [mem_image, hF, mem_filter, mem_product] at hp
    obtain ⟨⟨a, b⟩, ⟨⟨h1, -⟩, -⟩, rfl⟩ := hp
    exact adm_sub hS h1
  apply corners_theorem_nat (ε := ε ^ 2 / 4) (by positivity) hn _
    (by simpa using hsub) ?_ (corner_free_part hS v)
  rw [hCcard]
  refine le_trans ?_ hv
  have h1 : (0 : ℝ) ≤ ε * ((n : ℝ) + 1) ^ 2 := by positivity
  have h2 : (ε * ((n : ℝ) + 1) ^ 2) ^ 2 ≤ (S.card : ℝ) ^ 2 := pow_le_pow_left₀ h1 hcon 2
  rw [le_div_iff₀ (by positivity)]
  push_cast
  have h3 : ((2 : ℝ) * n + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  calc ε ^ 2 / 4 * ((n : ℝ) + 1) ^ 2 * (2 * n + 1) ^ 2
      ≤ ε ^ 2 / 4 * ((n : ℝ) + 1) ^ 2 * (4 * ((n : ℝ) + 1) ^ 2) := by gcongr
    _ = (ε * ((n : ℝ) + 1) ^ 2) ^ 2 := by ring
    _ ≤ _ := h2

theorem part2 : Filter.Tendsto
      (fun n : ℕ => (maximum n : ℝ) / ((n : ℝ) + 1) ^ 2)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨cornersTheoremBound (ε ^ 2 / 4 / 9), fun n hn => ?_⟩
  have := density_bound ε hε n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  exact this

theorem construct (n : ℕ) (A : Finset ℕ) (hA : A ⊆ range (n / 2))
    (hAP : ThreeAPFree (A : Set ℕ)) :
    A.card * ((n - n / 2) / 2 + 1) ≤ maximum n := by
  classical
  set c := n - n / 2 with hc
  let S := ((range (n + 1)) ×ˢ (range (n + 1))).filter
    (fun p => c ≤ p.1 + 2 * p.2 ∧ p.1 + 2 * p.2 - c ∈ A)
  have hadm : Admissible n S := by
    constructor
    · intro u hu
      simp only [S, mem_filter, mem_product, mem_range] at hu
      have := mem_range.1 (hA hu.2.2)
      omega
    · intro x y r hr h1 h2 h3
      simp only [S, mem_filter, mem_product, mem_range] at h1 h2 h3
      have := hAP (a := x + 2 * y - c) (b := x + r + 2 * y - c) (c := x + 2 * (y + r) - c)
        (by exact_mod_cast h1.2.2) (by exact_mod_cast h2.2.2) (by exact_mod_cast h3.2.2)
        (by omega)
      omega
  refine le_trans ?_ (le_max hadm)
  rw [← card_range (c / 2 + 1), ← card_product]
  let f : ℕ × ℕ → ℕ × ℕ := fun ay => (c + ay.1 - 2 * ay.2, ay.2)
  have hinj : Set.InjOn f ((A ×ˢ range (c / 2 + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a, y⟩ h ⟨a', y'⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, f, Prod.mk.injEq] at h h' e ⊢
    omega
  rw [← card_image_of_injOn hinj]
  apply card_le_card
  intro p hp
  simp only [mem_image, mem_product, mem_range, f] at hp
  obtain ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩ := hp
  have := mem_range.1 (hA ha)
  simp only [S, mem_filter, mem_product, mem_range]
  refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
  convert ha using 1
  omega

theorem part3 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (2 - ε) ≤ (maximum n : ℝ) := by
  intro ε hε
  set K := max ((8 / ε) ^ 2) (2 * Real.log 16 / ε) with hK
  refine ⟨⌈Real.exp K⌉₊ + 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by positivity
  have hexp : Real.exp K ≤ n := by
    have := Nat.le_ceil (Real.exp K)
    have : (⌈Real.exp K⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈Real.exp K⌉₊ ≤ n)
    linarith
  set L := Real.log n with hL
  have hKL : K ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hnpos]; exact hexp
  obtain ⟨A, hA, hAc, hAP⟩ := rothNumberNat_spec (n / 2)
  have hcon := construct n A hA hAP
  rw [hAc] at hcon
  have hroth := Behrend.roth_lower_bound (N := n / 2)
  set m := n / 2 with hm
  have hm1 : 1 ≤ m := by omega
  have h4m : (n : ℝ) / 4 ≤ m := by
    have : n ≤ 4 * m := by omega
    rw [div_le_iff₀ (by norm_num)]
    have : (n : ℝ) ≤ 4 * m := by exact_mod_cast this
    linarith
  have h4c : (n : ℝ) / 4 ≤ ((n - m) / 2 + 1 : ℕ) := by
    have : n ≤ 4 * ((n - m) / 2 + 1) := by omega
    rw [div_le_iff₀ (by norm_num)]
    have : (n : ℝ) ≤ 4 * (((n - m) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlogm : Real.log m ≤ L := by
    rw [hL]; apply Real.log_le_log (by exact_mod_cast hm1); exact_mod_cast (by omega : m ≤ n)
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hexpm : Real.exp (-4 * √L) ≤ Real.exp (-4 * √(Real.log m)) := by
    apply Real.exp_le_exp.2
    have := Real.sqrt_le_sqrt hlogm
    linarith
  have hmain : (n : ℝ) ^ 2 / 16 * Real.exp (-4 * √L) ≤ maximum n := by
    have hc' : ((rothNumberNat m * ((n - m) / 2 + 1) : ℕ) : ℝ) ≤ maximum n := by
      exact_mod_cast hcon
    push_cast at hc'
    refine le_trans ?_ hc'
    have e1 : (n : ℝ) / 4 * Real.exp (-4 * √L) ≤ rothNumberNat m := by
      refine le_trans ?_ hroth
      exact mul_le_mul h4m hexpm (by positivity) (by positivity)
    calc (n : ℝ) ^ 2 / 16 * Real.exp (-4 * √L)
        = ((n : ℝ) / 4 * Real.exp (-4 * √L)) * ((n : ℝ) / 4) := by ring
      _ ≤ (rothNumberNat m : ℝ) * (((n - m) / 2 + 1 : ℕ) : ℝ) := by
          apply mul_le_mul e1 h4c (by positivity) (by positivity)
      _ = _ := by push_cast; ring
  refine le_trans ?_ hmain
  -- exponent comparison
  have hs := Real.sqrt_nonneg L
  have hss : √L * √L = L := Real.mul_self_sqrt hL0
  have hK1 : (8 / ε) ^ 2 ≤ L := le_trans (le_max_left _ _) hKL
  have hK2 : 2 * Real.log 16 / ε ≤ L := le_trans (le_max_right _ _) hKL
  have hs8 : 8 / ε ≤ √L := by
    rw [show 8 / ε = √((8 / ε) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hK1
  have hes : 8 ≤ ε * √L := by
    rw [div_le_iff₀ hε] at hs8; linarith
  have hlog16 : 2 * Real.log 16 ≤ ε * L := by
    rw [div_le_iff₀ hε] at hK2; linarith
  have key : Real.log 16 + 4 * √L ≤ ε * L := by nlinarith
  rw [Real.rpow_def_of_pos hnpos, ← hL]
  have e16 : (n : ℝ) ^ 2 / 16 = Real.exp (2 * L - Real.log 16) := by
    rw [Real.exp_sub, show 2 * L = L * 2 by ring, Real.exp_mul, hL, Real.exp_log hnpos,
      Real.exp_log (by norm_num)]
    norm_cast
  rw [e16, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

theorem solution' : type_of% @OMA.S_oeis_a157795.main := ⟨part1, part2, part3⟩

end OMA.S_oeis_a157795

theorem OMA.solution : type_of% @OMA.S_oeis_a157795.main := OMA.S_oeis_a157795.solution'
