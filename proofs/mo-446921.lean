import OMAStatements.S_mo_446921
import Mathlib
-- Credit: @pankajarm

namespace X211w2D
open OMA.S_mo_446921

def sig (m : Nat) (p : Fin (m + 2) × Fin (m + 1)) : Fin (m + 2) × Fin (m + 1) :=
  if h : p.2.1 < p.1.1 then (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)
  else (⟨p.2.1 + 1, by omega⟩, ⟨p.1.1, by omega⟩)

theorem sig_sig (m : Nat) (p : Fin (m + 2) × Fin (m + 1)) : sig m (sig m p) = p := by
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := p
  unfold sig
  by_cases h : i < j
  · rw [dif_pos (show (⟨i, hi⟩ : Fin (m + 1)).1 < (⟨j, hj⟩ : Fin (m + 2)).1 from h)]
    rw [dif_neg (show ¬ (⟨j - 1, by omega⟩ : Fin (m + 1)).1 < (⟨i, by omega⟩ : Fin (m + 2)).1 by
      simp only; omega)]
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true, true_and]; omega
  · rw [dif_neg (show ¬ (⟨i, hi⟩ : Fin (m + 1)).1 < (⟨j, hj⟩ : Fin (m + 2)).1 from h)]
    rw [dif_pos (show (⟨j, by omega⟩ : Fin (m + 1)).1 < (⟨i + 1, by omega⟩ : Fin (m + 2)).1 by
      simp only; omega)]
    simp only [Prod.mk.injEq, Fin.mk.injEq, and_true, true_and]; omega

theorem signCancel0 {A : Type*} [AddCommGroup A] (x : A) (a b c d : Nat) (h : a + b + 1 = c + d) :
    (-1 : Int) ^ a • (-1 : Int) ^ b • x + (-1 : Int) ^ c • (-1 : Int) ^ d • x = 0 := by
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add, ← h, pow_succ, mul_neg_one, neg_smul,
    add_neg_cancel]

theorem signCancel {A : Type*} [AddCommGroup A] (x : A) (a b c d : Nat)
    (h : a + b + 1 = c + d ∨ a + b = c + d + 1) :
    (-1 : Int) ^ a • (-1 : Int) ^ b • x + (-1 : Int) ^ c • (-1 : Int) ^ d • x = 0 := by
  rcases h with h | h
  · exact signCancel0 x a b c d h
  · rw [add_comm]; exact signCancel0 x c d a b h.symm

theorem sav {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).1 = if i.1 < p.1 then i.1 else i.1 + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def] <;> omega

theorem saSa (p : Nat) (r q : Nat) (hrq : r < q) (hq : q < p + 3) (hr : r < p + 2) (t : Fin (p + 1)) :
    (⟨q, hq⟩ : Fin (p + 3)).succAbove ((⟨r, hr⟩ : Fin (p + 2)).succAbove t) =
      (⟨r, by omega⟩ : Fin (p + 3)).succAbove ((⟨q - 1, by omega⟩ : Fin (p + 2)).succAbove t) := by
  apply Fin.ext
  simp only [sav]
  split_ifs <;> omega

theorem cechSq {V : Type*} [AddCommGroup V] {m : Nat} (p : Nat) (c : (Fin (p + 1) → Fin m) → V) :
    cechDiff (p + 1) (cechDiff p c) = 0 := by
  funext f
  simp only [cechDiff, Finset.smul_sum, Pi.zero_apply]
  rw [← Finset.sum_product' (f := fun (j : Fin (p + 3)) (i : Fin (p + 2)) =>
    (-1 : Int) ^ j.1 • (-1 : Int) ^ i.1 • c (fun t => f (j.succAbove (i.succAbove t))))]
  refine Finset.sum_involution (fun x _ => sig (p + 1) x) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun p' _ => sig_sig (p + 1) p')
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _
    unfold sig
    by_cases h : i < j
    · simp only [h, dif_pos]
      have : (fun t => f ((⟨j, hj⟩ : Fin (p + 3)).succAbove ((⟨i, hi⟩ : Fin (p + 2)).succAbove t))) =
          (fun t => f ((⟨i, by omega⟩ : Fin (p + 3)).succAbove
            ((⟨j - 1, by omega⟩ : Fin (p + 2)).succAbove t))) := by
        funext t; rw [saSa p i j h hj hi t]
      rw [this]
      apply signCancel; omega
    · simp only [h, dif_neg, not_false_eq_true]
      have : (fun t => f ((⟨i + 1, by omega⟩ : Fin (p + 3)).succAbove
            ((⟨j, by omega⟩ : Fin (p + 2)).succAbove t))) =
          (fun t => f ((⟨j, hj⟩ : Fin (p + 3)).succAbove ((⟨i, hi⟩ : Fin (p + 2)).succAbove t))) := by
        funext t; rw [saSa p j (i + 1) (by omega) (by omega) (by omega) t]; rfl
      rw [this]
      apply signCancel; omega
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _ _
    unfold sig
    by_cases h : i < j
    · simp only [h, dif_pos, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega
    · simp only [h, dif_neg, not_false_eq_true, ne_eq, Prod.mk.injEq, Fin.mk.injEq]; omega

theorem iso_anti {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {d r : Nat} (u : Fin r → Fin d → Int) (F : Fin r → Int → Submodule R V)
    (S T : Finset (Fin r)) (χ : Fin d → Int) (h : S ⊆ T) :
    isotypicSections u F T χ ≤ isotypicSections u F S χ := Finset.inf_mono h

theorem coneInter_sub {r m p : Nat} (cones : Fin m → Finset (Fin r)) (f : Fin (p + 2) → Fin m)
    (q : Fin (p + 2)) : coneInter cones f ⊆ coneInter cones (fun t => f (q.succAbove t)) := by
  intro ρ hρ
  simp only [coneInter, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
  exact fun t => hρ _

theorem part1 (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (d r m : Nat) (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
    (F : Fin r → Int → Submodule R V) (χ : Fin d → Int)
    (p : Nat) (c : (Fin (p + 1) → Fin m) → V) :
    IsCechCochain u cones F χ c →
    IsCechCochain u cones F χ (cechDiff p c) ∧ cechDiff (p + 1) (cechDiff p c) = 0 := by
  intro hc
  refine ⟨fun f => ?_, cechSq p c⟩
  unfold cechDiff
  apply Submodule.sum_mem
  intro q _
  apply zsmul_mem
  exact iso_anti u F _ _ χ (coneInter_sub cones f q) (hc _)

theorem constOfCocycle {V : Type*} [AddCommGroup V] {m : Nat} (c : (Fin 1 → Fin m) → V)
    (h : cechDiff 0 c = 0) (g g' : Fin 1 → Fin m) : c g = c g' := by
  have e : ∀ g : Fin 1 → Fin m, g = fun _ => g 0 := fun g => by funext t; fin_cases t; rfl
  have := congrFun h ![g 0, g' 0]
  simp only [cechDiff, Pi.zero_apply] at this
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at this
  rw [e g, e g']
  have e1 : (fun t : Fin 1 => (![g 0, g' 0] : Fin 2 → Fin m) ((0 : Fin 2).succAbove t)) = fun _ => g' 0 := by
    funext t; fin_cases t; rfl
  have e2 : (fun t : Fin 1 => (![g 0, g' 0] : Fin 2 → Fin m) ((Fin.succ 0 : Fin 2).succAbove t)) = fun _ => g 0 := by
    funext t; fin_cases t; rfl
  rw [e1, e2] at this
  simp at this
  rw [add_neg_eq_zero] at this
  exact this.symm

theorem part2 (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (d r m : Nat) (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
    (F : Fin r → Int → Submodule R V) (b : Fin r → Int)
    (hcov : ∀ ρ : Fin r, ∃ j : Fin m, ρ ∈ cones j)
    (hb : ∀ (ρ : Fin r) (j : Int), b ρ < j → F ρ j = ⊥)
    (χ : Fin d → Int) :
    (∃ ρ : Fin r, b ρ < latticePair χ (u ρ)) →
    ∀ c : (Fin 1 → Fin m) → V,
      IsCechCochain u cones F χ c → cechDiff 0 c = 0 → c = 0 := by
  rintro ⟨ρ, hρ⟩ c hc hδ
  obtain ⟨j, hj⟩ := hcov ρ
  have h0 : c (fun _ => j) = 0 := by
    have h1 := hc (fun _ => j)
    have hmem : ρ ∈ coneInter cones (fun _ : Fin 1 => j) := by
      simp [coneInter, hj]
    have h2 : isotypicSections u F (coneInter cones (fun _ : Fin 1 => j)) χ ≤ F ρ (latticePair χ (u ρ)) :=
      Finset.inf_le hmem
    have h3 := h2 h1
    rw [hb ρ _ hρ] at h3
    exact (Submodule.mem_bot R).mp h3
  funext g
  rw [constOfCocycle c hδ g (fun _ => j), h0, Pi.zero_apply]

theorem consSucc {m p : Nat} (j₀ : Fin m) (f : Fin (p + 2) → Fin m) (q : Fin (p + 2)) :
    (fun t => (Fin.cons j₀ f : Fin (p + 3) → Fin m) (q.succ.succAbove t)) =
      Fin.cons j₀ (fun t => f (q.succAbove t)) := by
  funext t
  refine Fin.cases ?_ (fun s => ?_) t
  · simp [Fin.succ_succAbove_zero]
  · simp [Fin.succ_succAbove_succ]

theorem part3 (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (d r m : Nat) (u : Fin r → Fin d → Int) (cones : Fin m → Finset (Fin r))
    (F : Fin r → Int → Submodule R V) (a : Fin r → Int)
    (ha : ∀ (ρ : Fin r) (j : Int), j ≤ a ρ → F ρ j = ⊤)
    (χ : Fin d → Int) (j₀ : Fin m) :
    (∀ ρ : Fin r, ρ ∉ cones j₀ → latticePair χ (u ρ) ≤ a ρ) →
    ∀ (p : Nat) (c : (Fin (p + 2) → Fin m) → V),
      IsCechCochain u cones F χ c → cechDiff (p + 1) c = 0 →
      ∃ b : (Fin (p + 1) → Fin m) → V,
        IsCechCochain u cones F χ b ∧ cechDiff p b = c := by
  intro hout p c hc hδ
  refine ⟨fun f => c (Fin.cons j₀ f), fun f => ?_, ?_⟩
  · have h1 := hc (Fin.cons j₀ f)
    refine (show isotypicSections u F (coneInter cones (Fin.cons j₀ f)) χ ≤
        isotypicSections u F (coneInter cones f) χ from ?_) h1
    unfold isotypicSections
    apply Finset.le_inf
    intro ρ hρ
    by_cases hj : ρ ∈ cones j₀
    · apply Finset.inf_le
      simp only [coneInter, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      intro q
      refine Fin.cases ?_ (fun s => ?_) q
      · simpa using hj
      · simpa using hρ s
    · rw [ha ρ _ (hout ρ hj)]; exact le_top
  · funext f
    have h0 := congrFun hδ (Fin.cons j₀ f)
    simp only [cechDiff, Pi.zero_apply] at h0 ⊢
    rw [Fin.sum_univ_succ] at h0
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, consSucc] at h0
    have e0 : (fun t => (Fin.cons j₀ f : Fin (p + 3) → Fin m) ((0 : Fin (p + 3)).succAbove t)) = f := by
      funext t; simp
    rw [e0] at h0
    rw [eq_comm, ← sub_eq_zero, ← h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    rw [pow_succ, mul_neg_one, neg_smul]

theorem part4 (d r : Nat) (hr : 2 ≤ r) (u : Fin r → Fin d → Int) (w a b : Fin r → Int)
    (hw : ∀ ρ : Fin r, 0 < w ρ) (hrel : ∀ t : Fin d, ∑ ρ : Fin r, w ρ * u ρ t = 0) :
    (∀ χ : Fin d → Int,
      (∀ ρ : Fin r, latticePair χ (u ρ) ≤ b ρ) →
      ∀ ρ₀ : Fin r,
        -(∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * b ρ) ≤ w ρ₀ * latticePair χ (u ρ₀)) ∧
    (∀ χ : Fin d → Int,
      (∀ ρ : Fin r, a ρ < latticePair χ (u ρ)) →
      ∀ ρ₀ : Fin r,
        w ρ₀ * latticePair χ (u ρ₀) < -(∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * a ρ)) := by
  have key : ∀ χ : Fin d → Int, ∑ ρ : Fin r, w ρ * latticePair χ (u ρ) = 0 := by
    intro χ
    simp only [latticePair, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    have := hrel t
    calc ∑ ρ : Fin r, w ρ * (χ t * u ρ t) = χ t * ∑ ρ : Fin r, w ρ * u ρ t := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
      _ = 0 := by rw [this, mul_zero]
  have split : ∀ χ : Fin d → Int, ∀ ρ₀ : Fin r, w ρ₀ * latticePair χ (u ρ₀) =
      -(∑ ρ ∈ Finset.univ.erase ρ₀, w ρ * latticePair χ (u ρ)) := by
    intro χ ρ₀
    have := key χ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ₀)] at this
    linarith
  refine ⟨fun χ hb ρ₀ => ?_, fun χ ha ρ₀ => ?_⟩
  · rw [split χ ρ₀, neg_le_neg_iff]
    apply Finset.sum_le_sum
    intro ρ _
    exact mul_le_mul_of_nonneg_left (hb ρ) (le_of_lt (hw ρ))
  · rw [split χ ρ₀, neg_lt_neg_iff]
    apply Finset.sum_lt_sum_of_nonempty
    · rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    · intro ρ _
      exact mul_lt_mul_of_pos_left (ha ρ) (hw ρ)

theorem pr0 : p3Rays 0 = ![1, 0, 0] := by funext t; fin_cases t <;> rfl
theorem pr1 : p3Rays 1 = ![0, 1, 0] := by funext t; fin_cases t <;> rfl
theorem pr2 : p3Rays 2 = ![0, 0, 1] := by funext t; fin_cases t <;> rfl
theorem pr3 : p3Rays 3 = ![-1, -1, -1] := by funext t; fin_cases t <;> rfl

theorem lp0 (χ : Fin 3 → Int) : latticePair χ (p3Rays 0) = χ 0 := by
  simp [latticePair, Fin.sum_univ_three, pr0, pr1, pr2, pr3]
theorem lp1 (χ : Fin 3 → Int) : latticePair χ (p3Rays 1) = χ 1 := by
  simp [latticePair, Fin.sum_univ_three, pr0, pr1, pr2, pr3]
theorem lp2 (χ : Fin 3 → Int) : latticePair χ (p3Rays 2) = χ 2 := by
  simp [latticePair, Fin.sum_univ_three, pr0, pr1, pr2, pr3]
theorem lp3 (χ : Fin 3 → Int) : latticePair χ (p3Rays 3) = -(χ 0 + χ 1 + χ 2) := by
  simp [latticePair, Fin.sum_univ_three, pr0, pr1, pr2, pr3]; ring

theorem wf_top (R : Type) [CommRing R] (ρ : Fin 4) (j : Int) (hj : j ≤ -1) :
    witnessFiltration R ρ j = ⊤ := by
  fin_cases ρ <;> simp [witnessFiltration, hj]

theorem wf_bot (R : Type) [CommRing R] (ρ : Fin 4) (j : Int) (hj : 1 ≤ j) :
    witnessFiltration R ρ j = ⊥ := by
  have h1 : ¬ j ≤ -1 := by omega
  have h2 : j ≠ 0 := by omega
  fin_cases ρ <;> simp [witnessFiltration, h1, h2]

theorem wf_bot3 (R : Type) [CommRing R] (j : Int) (hj : 0 ≤ j) :
    witnessFiltration R 3 j = ⊥ := by
  have h1 : ¬ j ≤ -1 := by omega
  simp [witnessFiltration, h1]

theorem part5a (R : Type) [CommRing R] [Nontrivial R] :
    ¬ ∃ e₁ e₂ : Fin 2 → R, ∀ ρ ∈ p3Cones 3,
      witnessFiltration R ρ 0 = ⊥ ∨ witnessFiltration R ρ 0 = ⊤ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₁ ∨
      witnessFiltration R ρ 0 = lineSubmodule e₂ := by
  rintro ⟨e₁, e₂, h⟩
  set v0 : Fin 2 → R := fun i => if i.1 = 0 then (1 : R) else 0 with hv0
  set v1 : Fin 2 → R := fun i => if i.1 = 1 then (1 : R) else 0 with hv1
  set v2 : Fin 2 → R := fun _ => (1 : R) with hv2
  have f0 : witnessFiltration R 0 0 = lineSubmodule v0 := by simp [witnessFiltration, v0]
  have f1 : witnessFiltration R 1 0 = lineSubmodule v1 := by simp [witnessFiltration, v1]
  have f2 : witnessFiltration R 2 0 = lineSubmodule v2 := by simp [witnessFiltration, v2]
  have self : ∀ v : Fin 2 → R, v ∈ lineSubmodule v := fun v => ⟨1, (one_smul R v).symm⟩
  have n01 : v0 ∉ lineSubmodule v1 := by
    rintro ⟨t, ht⟩; have := congrFun ht 0; simp [v0, v1] at this
  have n02 : v0 ∉ lineSubmodule v2 := by
    rintro ⟨t, ht⟩
    have a := congrFun ht 0; have b := congrFun ht 1; simp [v0, v2] at a b
    rw [← a] at b; exact one_ne_zero b.symm
  have n10 : v1 ∉ lineSubmodule v0 := by
    rintro ⟨t, ht⟩; have := congrFun ht 1; simp [v0, v1] at this
  have n12 : v1 ∉ lineSubmodule v2 := by
    rintro ⟨t, ht⟩
    have a := congrFun ht 0; have b := congrFun ht 1; simp [v1, v2] at a b
    rw [← a] at b; exact one_ne_zero b
  have n20 : v2 ∉ lineSubmodule v0 := by
    rintro ⟨t, ht⟩; have := congrFun ht 1; simp [v0, v2] at this
  have nz : ∀ v w : Fin 2 → R, w ∉ lineSubmodule v → v ≠ 0 → lineSubmodule v ≠ ⊥ ∧ lineSubmodule v ≠ ⊤ := by
    intro v w hw hv
    refine ⟨fun hb => hv ?_, fun ht => hw (ht ▸ Submodule.mem_top)⟩
    have := self v; rw [hb] at this; exact (Submodule.mem_bot R).mp this
  have v0nz : v0 ≠ 0 := fun e => by have := congrFun e 0; simp [v0] at this
  have v1nz : v1 ≠ 0 := fun e => by have := congrFun e 1; simp [v1] at this
  have v2nz : v2 ≠ 0 := fun e => by have := congrFun e 0; simp [v2] at this
  obtain ⟨b0, t0⟩ := nz v0 v1 n10 v0nz
  obtain ⟨b1, t1⟩ := nz v1 v0 n01 v1nz
  obtain ⟨b2, t2⟩ := nz v2 v0 n02 v2nz
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  rw [f0] at h0; rw [f1] at h1; rw [f2] at h2
  have d01 : lineSubmodule v0 ≠ lineSubmodule v1 := fun e => n01 (e ▸ self v0)
  have d02 : lineSubmodule v0 ≠ lineSubmodule v2 := fun e => n02 (e ▸ self v0)
  have d12 : lineSubmodule v1 ≠ lineSubmodule v2 := fun e => n12 (e ▸ self v1)
  rcases h0 with h0 | h0 | h0 | h0 <;> first | exact b0 h0 | exact t0 h0 | skip <;>
  rcases h1 with h1 | h1 | h1 | h1 <;> first | exact b1 h1 | exact t1 h1 | skip <;>
  rcases h2 with h2 | h2 | h2 | h2 <;> first | exact b2 h2 | exact t2 h2 | skip <;>
  first
    | exact d01 (h0.trans h1.symm)
    | exact d02 (h0.trans h2.symm)
    | exact d12 (h1.trans h2.symm)

theorem memAll (R : Type) [CommRing R] (χ : Fin 3 → Int) (c : (Fin 1 → Fin 4) → Fin 2 → R)
    (hc : IsCechCochain p3Rays p3Cones (witnessFiltration R) χ c) (hδ : cechDiff 0 c = 0)
    (ρ : Fin 4) : c (fun _ => 0) ∈ witnessFiltration R ρ (latticePair χ (p3Rays ρ)) := by
  rw [constOfCocycle c hδ (fun _ => 0) (fun _ => ρ + 1)]
  apply (Finset.inf_le _ : isotypicSections p3Rays (witnessFiltration R)
    (coneInter p3Cones (fun _ : Fin 1 => ρ + 1)) χ ≤ _) (hc _)
  simp only [coneInter, p3Cones, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  intro _
  refine ⟨?_, trivial⟩
  fin_cases ρ <;> decide

theorem part5b (R : Type) [CommRing R] (χ : Fin 3 → Int) (c : (Fin 1 → Fin 4) → Fin 2 → R) :
    IsCechCochain p3Rays p3Cones (witnessFiltration R) χ c →
    cechDiff 0 c = 0 → c = 0 := by
  intro hc hδ
  have hv : c (fun _ => 0) = 0 := by
    have m0 := memAll R χ c hc hδ 0
    have m1 := memAll R χ c hc hδ 1
    have m2 := memAll R χ c hc hδ 2
    have m3 := memAll R χ c hc hδ 3
    rw [lp0] at m0; rw [lp1] at m1; rw [lp2] at m2; rw [lp3] at m3
    by_cases h3 : 0 ≤ -(χ 0 + χ 1 + χ 2)
    · rw [wf_bot3 R _ h3] at m3; exact (Submodule.mem_bot R).mp m3
    · by_cases g0 : 1 ≤ χ 0
      · rw [wf_bot R 0 _ g0] at m0; exact (Submodule.mem_bot R).mp m0
      · by_cases g1 : 1 ≤ χ 1
        · rw [wf_bot R 1 _ g1] at m1; exact (Submodule.mem_bot R).mp m1
        · have g2 : 1 ≤ χ 2 := by omega
          rw [wf_bot R 2 _ g2] at m2; exact (Submodule.mem_bot R).mp m2
  funext g
  rw [constOfCocycle c hδ g (fun _ => 0), hv, Pi.zero_apply]

theorem part5c (R : Type) [CommRing R] (χ : Fin 3 → Int) (hχ : χ ≠ 0)
    (p : Nat) (c : (Fin (p + 2) → Fin 4) → Fin 2 → R) :
    IsCechCochain p3Rays p3Cones (witnessFiltration R) χ c →
    cechDiff (p + 1) c = 0 →
    ∃ b : (Fin (p + 1) → Fin 4) → Fin 2 → R,
      IsCechCochain p3Rays p3Cones (witnessFiltration R) χ b ∧ cechDiff p b = c := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 4, latticePair χ (p3Rays j₀) ≤ -1 := by
    by_contra h
    push Not at h
    have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3
    rw [lp0] at a0; rw [lp1] at a1; rw [lp2] at a2; rw [lp3] at a3
    apply hχ
    funext t
    fin_cases t <;> simp <;> omega
  refine part3 R (Fin 2 → R) 3 4 4 p3Rays p3Cones (witnessFiltration R) (fun _ => -1)
    (fun ρ j hj => wf_top R ρ j hj) χ j₀ ?_ p c
  intro ρ hρ
  have : ρ = j₀ := by
    by_contra hne
    exact hρ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  rw [this]; exact hj₀

end X211w2D

theorem OMA.solution : type_of% @OMA.S_mo_446921.main :=
  ⟨X211w2D.part1, X211w2D.part2, X211w2D.part3, X211w2D.part4,
    fun R _ _ => ⟨X211w2D.part5a R, X211w2D.part5b R, X211w2D.part5c R⟩⟩
