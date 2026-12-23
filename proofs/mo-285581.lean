import OMAStatements.S_mo_285581
import Mathlib
-- Credit: @pankajarm

namespace OMA.X195w1_285581

open Finset

def sQ (n : ℕ) (f : ℕ → ℚ) : ℚ := Nat.rec 0 (fun k acc => acc + f k) n

lemma sQ_eq (n : ℕ) (f : ℕ → ℚ) : sQ n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

def it {α : Type} (n : ℕ) (f : α → α) (x : α) : α := Nat.rec x (fun _ acc => f acc) n

lemma it_succ {α : Type} (n : ℕ) (f : α → α) (x : α) : it (n + 1) f x = f (it n f x) := rfl
lemma it_zero {α : Type} (f : α → α) (x : α) : it 0 f x = x := rfl

def Xo (F : ℕ → ℚ) : ℕ → ℚ := fun n =>
  match n with
  | 0 => 0
  | n + 1 => F n

def Do (F : ℕ → ℚ) : ℕ → ℚ := fun n => ((n + 1 : ℕ) : ℚ) * F (n + 1)

lemma itX (i : ℕ) (G : ℕ → ℚ) (n : ℕ) : it i Xo G n = if i ≤ n then G (n - i) else 0 := by
  induction i generalizing n with
  | zero => simp [it_zero]
  | succ i ih =>
    rw [it_succ]
    cases n with
    | zero => simp [Xo]
    | succ n =>
      simp only [Xo, ih]
      by_cases h : i ≤ n
      · rw [if_pos h, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h, if_neg (by omega)]

lemma itD (j : ℕ) (G : ℕ → ℚ) (n : ℕ) :
    it j Do G n = ((Nat.descFactorial (n + j) j : ℕ) : ℚ) * G (n + j) := by
  induction j generalizing n with
  | zero => simp [it_zero]
  | succ j ih =>
    rw [it_succ]
    simp only [Do, ih]
    rw [show n + 1 + j = n + (j + 1) by omega, Nat.descFactorial_succ]
    rw [show n + (j + 1) - j = n + 1 by omega]
    push_cast; ring

def M (i j : ℕ) (F : ℕ → ℚ) : ℕ → ℚ := it i Xo (it j Do F)

lemma M_apply (i j : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    M i j F n = if i ≤ n then ((Nat.descFactorial (n - i + j) j : ℕ) : ℚ) * F (n - i + j) else 0 := by
  simp only [M, itX, itD]

def cf (j u s : ℕ) : ℚ := ((Nat.factorial s * Nat.choose j s * Nat.choose u s : ℕ) : ℚ)

lemma vandermonde_desc (A u j : ℕ) (hu : u ≤ A) :
    Nat.descFactorial A j = ∑ s ∈ range (j + 1),
      Nat.factorial s * Nat.choose j s * Nat.choose u s * Nat.descFactorial (A - u) (j - s) := by
  have h1 := Nat.add_choose_eq u (A - u) j
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, show u + (A - u) = A by omega] at h1
  rw [Nat.descFactorial_eq_factorial_mul_choose, h1, Finset.mul_sum]
  apply sum_congr rfl
  intro s hs
  have hs' : s ≤ j := by simp at hs; omega
  simp only
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  have := Nat.choose_mul_factorial_mul_factorial hs'
  calc j.factorial * (u.choose s * (A - u).choose (j - s))
      = (j.choose s * s.factorial * (j - s).factorial) * (u.choose s * (A - u).choose (j - s)) := by
        rw [this]
    _ = _ := by ring

lemma normal_order (i j u v : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    M i j (M u v F) n = ∑ s ∈ range (j + 1), cf j u s * M (i + u - s) (j + v - s) F n := by
  rw [M_apply]
  by_cases hi : i ≤ n
  · rw [if_pos hi, M_apply]
    set m := n - i with hm
    by_cases hu : u ≤ m + j
    · rw [if_pos hu]
      have key : ∀ s ∈ range (j + 1), cf j u s * M (i + u - s) (j + v - s) F n =
          ((Nat.factorial s * Nat.choose j s * Nat.choose u s *
            Nat.descFactorial (m + j - u) (j - s) : ℕ) : ℚ) *
          (((Nat.descFactorial (m + j - u + v) v : ℕ) : ℚ) * F (m + j - u + v)) := by
        intro s hs
        have hsj : s ≤ j := by simp at hs; omega
        rw [M_apply, cf]
        by_cases hsu : s ≤ u
        · by_cases hc : i + u - s ≤ n
          · rw [if_pos hc]
            have e1 : n - (i + u - s) + (j + v - s) = m + j - u + v := by omega
            rw [e1]
            have e2 : Nat.descFactorial (m + j - u + v) (j + v - s) =
                Nat.descFactorial (m + j - u) (j - s) * Nat.descFactorial (m + j - u + v) v := by
              have := @Nat.descFactorial_mul_descFactorial v (j + v - s) (m + j - u + v) (by omega)
              rw [← this]
              rw [show m + j - u + v - v = m + j - u by omega, show j + v - s - v = j - s by omega]
            rw [e2]; push_cast; ring
          · rw [if_neg hc]
            have : Nat.descFactorial (m + j - u) (j - s) = 0 :=
              Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
            rw [this]; simp
        · have : Nat.choose u s = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [this]; simp
      rw [sum_congr rfl key, ← sum_mul]
      congr 1
      rw [show n - i + j = m + j by omega]
      rw [vandermonde_desc (m + j) u j hu]
      push_cast; rfl
    · rw [if_neg hu, mul_zero]
      symm
      apply sum_eq_zero
      intro s hs
      have hsj : s ≤ j := by simp at hs; omega
      rw [M_apply, cf]
      by_cases hsu : s ≤ u
      · rw [if_neg (by omega), mul_zero]
      · have : Nat.choose u s = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [this]; simp
  · rw [if_neg hi]
    symm
    apply sum_eq_zero
    intro s hs
    rw [M_apply, cf]
    by_cases hsu : s ≤ u
    · rw [if_neg (by omega), mul_zero]
    · have : Nat.choose u s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [this]; simp

end OMA.X195w1_285581

namespace OMA.X195w1_285581

open Finset

def T (k : ℕ) : Finset (ℕ × ℕ) := (range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)

lemma mem_T {k : ℕ} {p : ℕ × ℕ} : p ∈ T k ↔ p.1 + p.2 ≤ k := by
  simp only [T, mem_filter, mem_product, mem_range]; omega

lemma tri (k : ℕ) (g : ℕ → ℕ → ℚ) :
    sQ (k + 1) (fun i => sQ (k + 1 - i) (fun j => g i j)) = ∑ p ∈ T k, g p.1 p.2 := by
  simp only [sQ_eq]
  rw [T, sum_filter, sum_product]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext j; simp only [mem_range, mem_filter] at hi ⊢; omega

def wA (k : ℕ) (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) : ℕ → ℚ := fun n =>
  sQ (k + 1) (fun i => sQ (k + 1 - i) (fun j => P i j * M i j F n))

def wM (a b : ℕ) (P Q : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ := fun u v =>
  sQ (a + 1) (fun i =>
    sQ (a + 1 - i) (fun j =>
      sQ (j + 1) (fun s =>
        if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
          ((Nat.factorial s * Nat.choose j s *
              Nat.choose (u + s - i) s : ℕ) : ℚ) *
            P i j * Q (u + s - i) (v + s - j)
        else 0)))

lemma wA_eq (k : ℕ) (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    wA k P F n = ∑ p ∈ T k, P p.1 p.2 * M p.1 p.2 F n := tri k (fun i j => P i j * M i j F n)

lemma wM_eq (a b : ℕ) (P Q : ℕ → ℕ → ℚ) (u v : ℕ) :
    wM a b P Q u v = ∑ p ∈ T a, ∑ s ∈ range (p.2 + 1),
      (if p.1 ≤ u ∧ p.2 ≤ v + s ∧ (u + s - p.1) + (v + s - p.2) ≤ b then
          cf p.2 (u + s - p.1) s * P p.1 p.2 * Q (u + s - p.1) (v + s - p.2) else 0) := by
  rw [wM, tri]
  simp only [sQ_eq, cf]

lemma M_wA (i j b : ℕ) (Q : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    M i j (wA b Q F) n = ∑ r ∈ T b, Q r.1 r.2 * M i j (M r.1 r.2 F) n := by
  rw [M_apply]
  simp only [M_apply (i := i)]
  split_ifs with h
  · rw [wA_eq, mul_sum]; apply sum_congr rfl; intro r _; ring
  · simp

lemma part1c (a b : ℕ) (P Q : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    wA (a + b) (wM a b P Q) F n = wA a P (wA b Q F) n := by
  rw [wA_eq, wA_eq]
  simp only [wM_eq, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  simp only [M_wA, normal_order, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  have hsj : s ≤ p.2 := by simp at hs; omega
  have hpa := mem_T.1 hp
  apply sum_bij_ne_zero (fun q _ _ => (q.1 + s - p.1, q.2 + s - p.2))
  · intro q hq hne
    by_cases hc : p.1 ≤ q.1 ∧ p.2 ≤ q.2 + s ∧ (q.1 + s - p.1) + (q.2 + s - p.2) ≤ b
    · exact mem_T.2 (by simpa using hc.2.2)
    · rw [if_neg hc] at hne; exact absurd rfl hne
  · intro q1 hq1 hne1 q2 hq2 hne2 heq
    by_cases hc1 : p.1 ≤ q1.1 ∧ p.2 ≤ q1.2 + s ∧ (q1.1 + s - p.1) + (q1.2 + s - p.2) ≤ b
    · by_cases hc2 : p.1 ≤ q2.1 ∧ p.2 ≤ q2.2 + s ∧ (q2.1 + s - p.1) + (q2.2 + s - p.2) ≤ b
      · simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · rw [if_neg hc2] at hne2; exact absurd rfl hne2
    · rw [if_neg hc1] at hne1; exact absurd rfl hne1
  · intro r hr hne
    have hrb := mem_T.1 hr
    have hsu : s ≤ r.1 := by
      by_contra hcon
      apply hne
      rw [cf, Nat.choose_eq_zero_of_lt (by omega : r.1 < s)]; simp
    refine ⟨(r.1 + p.1 - s, r.2 + p.2 - s), mem_T.2 (by simp; omega), ?_, ?_⟩
    · have hc : p.1 ≤ r.1 + p.1 - s ∧ p.2 ≤ r.2 + p.2 - s + s ∧
          (r.1 + p.1 - s + s - p.1) + (r.2 + p.2 - s + s - p.2) ≤ b := by omega
      simp only
      rw [if_pos hc, show r.1 + p.1 - s + s - p.1 = r.1 by omega,
        show r.2 + p.2 - s + s - p.2 = r.2 by omega]
      rw [show p.1 + r.1 - s = r.1 + p.1 - s by omega,
        show p.2 + r.2 - s = r.2 + p.2 - s by omega] at hne
      intro h0; apply hne; rw [← h0]; ring
    · ext <;> simp <;> omega
  · intro q hq hne
    by_cases hc : p.1 ≤ q.1 ∧ p.2 ≤ q.2 + s ∧ (q.1 + s - p.1) + (q.2 + s - p.2) ≤ b
    · rw [if_pos hc]
      simp only
      rw [show p.1 + (q.1 + s - p.1) - s = q.1 by omega,
        show p.2 + (q.2 + s - p.2) - s = q.2 by omega]
      ring
    · rw [if_neg hc] at hne; exact absurd rfl hne

end OMA.X195w1_285581

namespace OMA.X195w1_285581

open Finset

lemma part1b (a b : ℕ) (P Q : ℕ → ℕ → ℚ) (u v : ℕ) (h : a + b < u + v) : wM a b P Q u v = 0 := by
  rw [wM_eq]
  apply sum_eq_zero; intro p hp
  apply sum_eq_zero; intro s hs
  have := mem_T.1 hp
  rw [if_neg]; omega

lemma top_exists (a : ℕ) (P : ℕ → ℕ → ℚ) (h : ∃ i j, i + j ≤ a ∧ P i j ≠ 0) :
    ∃ p0 ∈ T a, P p0.1 p0.2 ≠ 0 ∧ ∀ p ∈ T a, P p.1 p.2 ≠ 0 →
      p.1 + p.2 ≤ p0.1 + p0.2 ∧ (p.1 + p.2 = p0.1 + p0.2 → p.1 ≤ p0.1) := by
  obtain ⟨i, j, hij, hP⟩ := h
  set S := (T a).filter (fun p => P p.1 p.2 ≠ 0) with hS
  have hne : S.Nonempty := ⟨(i, j), by simp [hS, mem_T, hij, hP]⟩
  obtain ⟨q, hq, hqmax⟩ := exists_max_image S (fun p => p.1 + p.2) hne
  set S2 := S.filter (fun p => p.1 + p.2 = q.1 + q.2) with hS2
  have hne2 : S2.Nonempty := ⟨q, by simp [hS2, hq]⟩
  obtain ⟨p0, hp0, hp0max⟩ := exists_max_image S2 (fun p => p.1) hne2
  have hp0' := mem_filter.1 hp0
  have hp0'' := mem_filter.1 hp0'.1
  refine ⟨p0, hp0''.1, hp0''.2, ?_⟩
  intro p hp hPp
  have hpS : p ∈ S := mem_filter.2 ⟨hp, hPp⟩
  have h1 : p.1 + p.2 ≤ q.1 + q.2 := hqmax p hpS
  have e : p0.1 + p0.2 = q.1 + q.2 := hp0'.2
  refine ⟨by omega, ?_⟩
  intro heq
  exact hp0max p (mem_filter.2 ⟨hpS, by omega⟩)

lemma part1d (a b : ℕ) (P Q : ℕ → ℕ → ℚ)
    (hP : ∃ i j, i + j ≤ a ∧ P i j ≠ 0) (hQ : ∃ i j, i + j ≤ b ∧ Q i j ≠ 0) :
    ∃ u v, u + v ≤ a + b ∧ wM a b P Q u v ≠ 0 := by
  obtain ⟨p0, hp0T, hp0P, hp0max⟩ := top_exists a P hP
  obtain ⟨q0, hq0T, hq0Q, hq0max⟩ := top_exists b Q hQ
  have ha := mem_T.1 hp0T
  have hb := mem_T.1 hq0T
  refine ⟨p0.1 + q0.1, p0.2 + q0.2, by omega, ?_⟩
  have vanish : ∀ p ∈ T a, ∀ s, (p.1 ≤ p0.1 + q0.1 ∧ p.2 ≤ p0.2 + q0.2 + s ∧
      (p0.1 + q0.1 + s - p.1) + (p0.2 + q0.2 + s - p.2) ≤ b) →
      P p.1 p.2 ≠ 0 → Q (p0.1 + q0.1 + s - p.1) (p0.2 + q0.2 + s - p.2) ≠ 0 → p = p0 ∧ s = 0 := by
    intro p hp s hc hPp hQq
    have h1 := hp0max p hp hPp
    have h2 := hq0max (p0.1 + q0.1 + s - p.1, p0.2 + q0.2 + s - p.2) (mem_T.2 hc.2.2) hQq
    simp only at h2
    have hpa := mem_T.1 hp
    have hs : s = 0 := by omega
    subst hs
    have e1 : p.1 + p.2 = p0.1 + p0.2 := by omega
    have e2 := h1.2 e1
    have e3 := h2.2 (by omega)
    refine ⟨?_, rfl⟩
    ext <;> omega
  rw [wM_eq, sum_eq_single_of_mem p0 hp0T]
  · rw [sum_eq_single_of_mem 0 (by simp)]
    · rw [if_pos (by omega)]
      simp only [cf, Nat.factorial_zero, Nat.choose_zero_right, add_zero, Nat.add_sub_cancel_left]
      simpa using And.intro hp0P hq0Q
    · intro s _ hs0
      by_cases hc : p0.1 ≤ p0.1 + q0.1 ∧ p0.2 ≤ p0.2 + q0.2 + s ∧
          (p0.1 + q0.1 + s - p0.1) + (p0.2 + q0.2 + s - p0.2) ≤ b
      · rw [if_pos hc]
        by_cases hQq : Q (p0.1 + q0.1 + s - p0.1) (p0.2 + q0.2 + s - p0.2) = 0
        · rw [hQq, mul_zero]
        · exact absurd (vanish p0 hp0T s hc hp0P hQq).2 hs0
      · rw [if_neg hc]
  · intro p hp hpne
    apply sum_eq_zero
    intro s _
    by_cases hc : p.1 ≤ p0.1 + q0.1 ∧ p.2 ≤ p0.2 + q0.2 + s ∧
        (p0.1 + q0.1 + s - p.1) + (p0.2 + q0.2 + s - p.2) ≤ b
    · rw [if_pos hc]
      by_cases hPp : P p.1 p.2 = 0
      · rw [hPp]; simp
      by_cases hQq : Q (p0.1 + q0.1 + s - p.1) (p0.2 + q0.2 + s - p.2) = 0
      · rw [hQq, mul_zero]
      exact absurd (vanish p hp s hc hPp hQq).1 hpne
    · rw [if_neg hc]

end OMA.X195w1_285581

namespace OMA.X195w1_285581

open Finset

def linDep' (m : ℕ) (v : ℕ → ℕ → ℚ) : Prop :=
  ∃ c : ℕ → ℚ, (∃ idx, idx < m ∧ c idx ≠ 0) ∧ ∀ n : ℕ, sQ m (fun idx => c idx * v idx n) = 0

def dimLe' (k : ℕ) (F : ℕ → ℚ) (B : ℕ) : Prop :=
  ∀ Ps : ℕ → ℕ → ℕ → ℚ, linDep' (B + 1) (fun idx => wA k (Ps idx) F)

def ext (k : ℕ) (r : ↥(T k) → ℚ) : ℕ → ℕ → ℚ := fun i j =>
  if h : (i, j) ∈ T k then r ⟨(i, j), h⟩ else 0

lemma wA_restrict (k : ℕ) (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) :
    wA k P F = wA k (ext k (fun p => P p.1.1 p.1.2)) F := by
  funext n
  rw [wA_eq, wA_eq]
  apply sum_congr rfl
  intro p hp
  simp only [ext, dif_pos hp]

def Phi (k : ℕ) (F : ℕ → ℚ) : (↥(T k) → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun r := wA k (ext k r) F
  map_add' r1 r2 := by
    funext n
    simp only [Pi.add_apply, wA_eq, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    simp only [ext, dif_pos hp, Pi.add_apply]; ring
  map_smul' t r := by
    funext n
    simp only [Pi.smul_apply, wA_eq, smul_eq_mul, mul_sum, RingHom.id_apply]
    apply sum_congr rfl
    intro p hp
    simp only [ext, dif_pos hp, Pi.smul_apply, smul_eq_mul]; ring

lemma dimLe_of_rank (k : ℕ) (F : ℕ → ℚ) (B : ℕ)
    (h : Module.finrank ℚ (LinearMap.range (Phi k F)) ≤ B) : dimLe' k F B := by
  intro Ps
  let w : Fin (B + 1) → LinearMap.range (Phi k F) := fun i =>
    ⟨wA k (Ps i) F, by
      rw [wA_restrict]; exact LinearMap.mem_range_self (Phi k F) _⟩
  have hnli : ¬ LinearIndependent ℚ w := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this; omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  refine ⟨fun idx => if hidx : idx < B + 1 then g ⟨idx, hidx⟩ else 0, ⟨i0.1, i0.2, ?_⟩, ?_⟩
  · simp only [dif_pos i0.2]; exact hi0
  · intro n
    have hg' := congrArg (fun z : LinearMap.range (Phi k F) => (z : ℕ → ℚ) n) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, w, ZeroMemClass.coe_zero, Pi.zero_apply] at hg'
    rw [sQ_eq, ← hg', ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [dif_pos i.2]

lemma card_T (k : ℕ) : (T k).card = (k + 1) * (k + 2) / 2 := by
  have h1 : (T k).card = ∑ i ∈ range (k + 1), (k + 1 - i) := by
    rw [T, card_filter, sum_product]
    apply sum_congr rfl
    intro i hi
    rw [← card_filter]
    rw [show (range (k + 1)).filter (fun j => (i, j).1 + (i, j).2 ≤ k) = range (k + 1 - i) by
      ext j; simp only [mem_range, mem_filter] at hi ⊢; omega]
    simp
  have h2 : ∀ k : ℕ, ∑ i ∈ range (k + 1), (k + 1 - i) = ∑ i ∈ range (k + 2), i := by
    intro k
    induction k with
    | zero => simp [sum_range_succ]
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ (fun i => i) (k + 2), ← ih]
      have : ∑ i ∈ range (k + 1), (k + 1 + 1 - i) = ∑ i ∈ range (k + 1), ((k + 1 - i) + 1) := by
        apply sum_congr rfl; intro i hi; simp at hi; omega
      rw [this, sum_add_distrib]; simp; omega
  rw [h1, h2, mul_comm (k + 1)]
  have := Finset.sum_range_id_mul_two (k + 2)
  rw [show k + 2 - 1 = k + 1 by omega] at this
  omega

end OMA.X195w1_285581

namespace OMA.X195w1_285581

open Finset

def Psi (m e : ℕ) (P : ℕ → ℕ → ℚ) : (↥(T m) → ℚ) →ₗ[ℚ] (↥(T (m + e)) → ℚ) where
  toFun r p := wM m e (ext m r) P p.1.1 p.1.2
  map_add' r1 r2 := by
    funext p
    simp only [Pi.add_apply, wM_eq, ← sum_add_distrib]
    apply sum_congr rfl; intro q hq
    apply sum_congr rfl; intro s _
    simp only [ext, dif_pos hq, Pi.add_apply]
    split_ifs <;> ring
  map_smul' t r := by
    funext p
    simp only [Pi.smul_apply, wM_eq, smul_eq_mul, mul_sum, RingHom.id_apply]
    apply sum_congr rfl; intro q hq
    apply sum_congr rfl; intro s _
    simp only [ext, dif_pos hq, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

lemma wA_zero_fn (k : ℕ) (P : ℕ → ℕ → ℚ) (n : ℕ) : wA k P (fun _ => 0) n = 0 := by
  rw [wA_eq]; apply sum_eq_zero; intro p _; rw [M_apply]; split_ifs <;> simp

lemma rank_bound (F : ℕ → ℚ) (e : ℕ) (P : ℕ → ℕ → ℚ) (hP : ∃ i j, i + j ≤ e ∧ P i j ≠ 0)
    (hann : ∀ n, wA e P F n = 0) (m : ℕ) :
    Module.finrank ℚ (LinearMap.range (Phi (m + e) F)) ≤ (T (m + e)).card - (T m).card := by
  have hcomp : ∀ r, Phi (m + e) F (Psi m e P r) = 0 := by
    intro r
    funext n
    show wA (m + e) (ext (m + e) (fun p => wM m e (ext m r) P p.1.1 p.1.2)) F n = 0
    rw [← wA_restrict, part1c]
    have : wA e P F = fun _ => 0 := funext hann
    rw [this, wA_zero_fn]
  have hinj : Function.Injective (Psi m e P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    by_contra hne
    obtain ⟨p, hp⟩ : ∃ p, r p ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hR : ∃ i j, i + j ≤ m ∧ ext m r i j ≠ 0 :=
      ⟨p.1.1, p.1.2, mem_T.1 p.2, by simp only [ext, dif_pos p.2]; exact hp⟩
    obtain ⟨u, v, huv, hw⟩ := part1d m e (ext m r) P hR hP
    have := congrArg (fun z => z ⟨(u, v), mem_T.2 huv⟩) hr
    exact hw this
  have h1 := LinearMap.finrank_range_add_finrank_ker (Phi (m + e) F)
  have h2 : LinearMap.range (Psi m e P) ≤ LinearMap.ker (Phi (m + e) F) := by
    rintro _ ⟨r, rfl⟩; exact hcomp r
  have h3 := Submodule.finrank_mono h2
  have h4 := LinearMap.finrank_range_of_inj hinj
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h4
  omega

lemma part2b (F : ℕ → ℚ) (e : ℕ) (P : ℕ → ℕ → ℚ) (hP : ∃ i j, i + j ≤ e ∧ P i j ≠ 0)
    (hann : ∀ n, wA e P F n = 0) (k : ℕ) (hk : e ≤ k) :
    dimLe' k F (((k + 1) * (k + 2)) / 2 - ((k - e + 1) * (k - e + 2)) / 2) := by
  apply dimLe_of_rank
  have := rank_bound F e P hP hann (k - e)
  rw [show k - e + e = k by omega, card_T, card_T] at this
  exact this

end OMA.X195w1_285581

namespace OMA.X195w1_285581

open Finset

lemma part2a (F : ℕ → ℚ) (hF : ∃ n, F n ≠ 0) (k : ℕ) :
    ¬ linDep' (k + 1) (fun idx => it idx Xo F) := by
  rintro ⟨c, hc, hsum⟩
  classical
  let n0 := Nat.find hF
  have hn0 : F n0 ≠ 0 := Nat.find_spec hF
  have hn0min : ∀ n < n0, F n = 0 := fun n hn => by
    have := Nat.find_min hF hn; push Not at this; exact this
  let i1 := Nat.find hc
  have hi1 : i1 < k + 1 ∧ c i1 ≠ 0 := Nat.find_spec hc
  have hi1min : ∀ idx < i1, ¬ (idx < k + 1 ∧ c idx ≠ 0) := fun idx h => Nat.find_min hc h
  have h := hsum (n0 + i1)
  beta_reduce at h
  rw [sQ_eq, sum_eq_single_of_mem i1 (by simp [hi1.1])] at h
  · rw [itX, if_pos (by omega), show n0 + i1 - i1 = n0 by omega] at h
    exact mul_ne_zero hi1.2 hn0 h
  · intro idx hidx hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hi1min idx hlt
      have hk : idx < k + 1 := by simp at hidx; omega
      have : c idx = 0 := by by_contra h'; exact this ⟨hk, h'⟩
      rw [this, zero_mul]
    · rw [itX]
      split_ifs with hle
      · rw [hn0min _ (by omega), mul_zero]
      · rw [mul_zero]

lemma wA_lin (k : ℕ) (m : ℕ) (c : ℕ → ℚ) (Ps : ℕ → ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    wA k (fun i j => ∑ idx ∈ range m, c idx * Ps idx i j) F n =
      ∑ idx ∈ range m, c idx * wA k (Ps idx) F n := by
  simp only [wA_eq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro _ _
  apply sum_congr rfl; intro _ _
  ring

lemma box (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe' k F (c * k + c0)) (r d : ℕ)
    (h : c * (r + d) + c0 < (r + 1) * (d + 1)) :
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, d < i → P i j = 0) ∧
      (∀ i j, r < j → P i j = 0) ∧
      (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
      (∀ n, wA (r + d) P F n = 0) := by
  classical
  set B := c * (r + d) + c0
  let Ps : ℕ → ℕ → ℕ → ℚ := fun idx i j =>
    if i = idx / (r + 1) ∧ j = idx % (r + 1) then 1 else 0
  obtain ⟨cc, ⟨idx0, hidx0, hc0⟩, hsum⟩ := hdim (r + d) Ps
  have hdiv : ∀ idx, idx < B + 1 → idx / (r + 1) ≤ d := by
    intro idx hidx
    have : idx / (r + 1) < d + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm]; omega
    omega
  have hmod : ∀ idx, idx % (r + 1) ≤ r := fun idx => by
    have := Nat.mod_lt idx (show r + 1 > 0 by omega); omega
  refine ⟨fun i j => ∑ idx ∈ range (B + 1), cc idx * Ps idx i j, ?_, ?_, ?_, ?_⟩
  · intro i j hi
    apply sum_eq_zero; intro idx hidx
    have := hdiv idx (by simpa using hidx)
    simp only [Ps]; rw [if_neg (by omega), mul_zero]
  · intro i j hj
    apply sum_eq_zero; intro idx _
    have := hmod idx
    simp only [Ps]; rw [if_neg (by omega), mul_zero]
  · refine ⟨idx0 / (r + 1), idx0 % (r + 1), hdiv idx0 hidx0, hmod idx0, ?_⟩
    show ∑ idx ∈ range (B + 1), cc idx * Ps idx _ _ ≠ 0
    rw [sum_eq_single_of_mem idx0 (by simpa using hidx0)]
    · simpa [Ps] using hc0
    · intro idx _ hne
      simp only [Ps]
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      apply hne
      rw [← Nat.div_add_mod idx (r + 1), ← Nat.div_add_mod idx0 (r + 1), h1, h2]
  · intro n
    rw [wA_lin, ← sQ_eq]
    exact hsum n

lemma part3b (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe' k F (c * k + c0)) (r : ℕ) (hr : c ≤ r) :
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, (c * r + c0) / (r + 1 - c) < i → P i j = 0) ∧
      (∀ i j, r < j → P i j = 0) ∧
      (∃ i j, i ≤ (c * r + c0) / (r + 1 - c) ∧ j ≤ r ∧ P i j ≠ 0) ∧
      (∀ n, wA (r + (c * r + c0) / (r + 1 - c)) P F n = 0) := by
  apply box F c c0 hdim
  obtain ⟨q, hq⟩ : ∃ q, q = r + 1 - c := ⟨_, rfl⟩
  rw [← hq]
  have hq' : q + c = r + 1 := by omega
  have h1 := Nat.div_add_mod (c * r + c0) q
  have h2 := Nat.mod_lt (c * r + c0) (show q > 0 by omega)
  generalize (c * r + c0) / q = d at h1 ⊢
  generalize (c * r + c0) % q = t at h1 h2
  have h3 : (r + 1) * (d + 1) = q * d + q + c * d + c := by rw [← hq']; ring
  rw [h3, mul_add]
  omega

lemma part3c (F : ℕ → ℚ) (c c0 : ℕ) (hdim : ∀ k : ℕ, dimLe' k F (c * k + c0)) (d : ℕ) (hd : c ≤ d) :
    ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, d < i → P i j = 0) ∧
      (∀ i j, (c * d + c0) / (d + 1 - c) < j → P i j = 0) ∧
      (∃ i j, i ≤ d ∧ j ≤ (c * d + c0) / (d + 1 - c) ∧ P i j ≠ 0) ∧
      (∀ n, wA ((c * d + c0) / (d + 1 - c) + d) P F n = 0) := by
  apply box F c c0 hdim
  obtain ⟨q, hq⟩ : ∃ q, q = d + 1 - c := ⟨_, rfl⟩
  rw [← hq]
  have hq' : q + c = d + 1 := by omega
  have h1 := Nat.div_add_mod (c * d + c0) q
  have h2 := Nat.mod_lt (c * d + c0) (show q > 0 by omega)
  generalize (c * d + c0) / q = r at h1 ⊢
  generalize (c * d + c0) % q = t at h1 h2
  have h3 : (r + 1) * (d + 1) = q * r + q + c * r + c := by rw [← hq']; ring
  rw [h3, mul_add]
  omega

lemma part2c (F : ℕ → ℚ) (hdim : ∃ c c0 : ℕ, ∀ k : ℕ, dimLe' k F (c * k + c0)) :
    ∃ e : ℕ, 1 ≤ e ∧ ∃ P : ℕ → ℕ → ℚ,
      (∀ i j, e < i + j → P i j = 0) ∧ (∃ i j, i + j ≤ e ∧ P i j ≠ 0) ∧ ∀ n, wA e P F n = 0 := by
  obtain ⟨c, c0, hdim⟩ := hdim
  obtain ⟨m, hm0⟩ : ∃ m, m = 2 * c + c0 + 1 := ⟨_, rfl⟩
  have hm : c * (m + m) + c0 < (m + 1) * (m + 1) := by
    subst hm0; nlinarith
  obtain ⟨P, h1, h2, ⟨i, j, hi, hj, hP⟩, h4⟩ := box F c c0 hdim m m hm
  refine ⟨m + m, by omega, P, ?_, ⟨i, j, by omega, hP⟩, h4⟩
  intro a b hab
  by_cases ha : m < a
  · exact h1 a b ha
  · exact h2 a b (by omega)

end OMA.X195w1_285581

namespace OMA.X195w1_285581

open Finset

def pQ (n : ℕ) (f : ℕ → ℚ) : ℚ := Nat.rec 1 (fun k acc => acc * f k) n

lemma pQ_const (n : ℕ) (f : ℕ → ℚ) (c : ℚ) (hf : ∀ i, f i = c) : pQ n f = c ^ n := by
  induction n with
  | zero => show (1 : ℚ) = c ^ 0; simp
  | succ n ih => show pQ n f * f n = c ^ (n + 1); rw [ih, hf, pow_succ]

lemma sgn (k0 : ℕ) : (if (k0 + 1) % 2 = 0 then (1 : ℚ) else -1) = -(-1) ^ k0 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' k0
  · rw [if_neg (by omega), pow_mul]; simp
  · rw [if_pos (by omega), pow_succ, pow_mul]; simp

lemma fco_big (cG : ℚ) (d : ℕ) (hd : 2 ≤ d) (g : ℕ → ℕ → ℚ) (hg : ∀ a b, g a b = cG) :
    sQ d (fun k0 => (if (k0 + 1) % 2 = 0 then (1 : ℚ) else -1) *
      ((Nat.choose (d - 1) k0 : ℕ) : ℚ) * pQ d (fun i0 => g i0 k0)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [sQ_eq]
  have hterm : ∀ k0 ∈ range (m + 2), (if (k0 + 1) % 2 = 0 then (1 : ℚ) else -1) *
      ((Nat.choose (m + 2 - 1) k0 : ℕ) : ℚ) * pQ (m + 2) (fun i0 => g i0 k0) =
      -(cG ^ (m + 2)) * ((-1) ^ k0 * 1 ^ (m + 1 - k0) * ((Nat.choose (m + 1) k0 : ℕ) : ℚ)) := by
    intro k0 _
    rw [sgn, pQ_const _ _ cG (fun i => hg i k0), show m + 2 - 1 = m + 1 by omega]
    simp; ring
  rw [sum_congr rfl hterm, ← mul_sum, ← add_pow]
  simp

lemma fco_one (cG : ℚ) (g : ℕ → ℕ → ℚ) (hg : ∀ a b, g a b = cG) :
    sQ 1 (fun k0 => (if (k0 + 1) % 2 = 0 then (1 : ℚ) else -1) *
      ((Nat.choose (1 - 1) k0 : ℕ) : ℚ) * pQ 1 (fun i0 => g i0 k0)) = -cG := by
  rw [sQ_eq, sum_range_one, pQ_const _ _ cG (fun i => hg i 0)]
  simp

def Pegf : ℕ → ℕ → ℚ := fun i j => if i = 1 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0

lemma egf_ann (Fe : ℕ → ℚ) (h0 : Fe 0 = 0) (h2 : ∀ m, Fe (m + 2) = 0) (n : ℕ) :
    wA 2 Pegf Fe n = 0 := by
  simp only [wA, sQ_eq, sum_range_succ, Pegf, M_apply]
  rcases n with _ | _ | m
  · simp [h0]
  · simp
  · simp [h2]

def Pex : ℕ → ℕ → ℚ := fun i j => if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0

def expS : ℕ → ℚ := fun n => 1 / ((Nat.factorial n : ℕ) : ℚ)

lemma exp_ann (n : ℕ) : wA 1 Pex expS n = 0 := by
  simp only [wA, sQ_eq, sum_range_succ, Pex, M_apply, expS]
  simp [Nat.factorial_succ]
  field_simp
  ring

lemma exp_dim (k : ℕ) : dimLe' k expS (k + 1) := by
  rcases k with _ | k
  · apply dimLe_of_rank
    have := LinearMap.finrank_range_le (Phi 0 expS)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_T] at this
    simpa using this
  · have hP : ∃ i j, i + j ≤ 1 ∧ Pex i j ≠ 0 := ⟨0, 1, by omega, by simp [Pex]⟩
    have := part2b expS 1 Pex hP exp_ann (k + 1) (by omega)
    have e : ((k + 1 + 1) * (k + 1 + 2)) / 2 - ((k + 1 - 1 + 1) * (k + 1 - 1 + 2)) / 2 = k + 1 + 1 := by
      rw [show k + 1 - 1 = k by omega]
      have e1 : (k + 1 + 1) * (k + 1 + 2) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
      rw [e1]
      omega
    rw [e] at this
    exact this

end OMA.X195w1_285581

theorem OMA.solution : type_of% @OMA.S_mo_285581.main := by
  intro sumQ prodQ iter X D weylAct inBernstein isNonzeroOp weylMul linDep dimLe
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro F n
    rcases n with _ | n
    · show ((0 + 1 : ℕ) : ℚ) * F 0 - 0 = F 0
      simp
    · show ((n + 1 + 1 : ℕ) : ℚ) * F (n + 1) - ((n + 1 : ℕ) : ℚ) * F (n + 1) = F (n + 1)
      push_cast; ring
  · intro a b P Q u v huv
    exact OMA.X195w1_285581.part1b a b P Q u v huv
  · intro a b P Q F n
    exact OMA.X195w1_285581.part1c a b P Q F n
  · intro a b P Q hP hQ
    exact OMA.X195w1_285581.part1d a b P Q hP hQ
  · intro F hF k
    exact OMA.X195w1_285581.part2a F hF k
  · intro F e _ P hP hann k hk
    exact OMA.X195w1_285581.part2b F e P hP hann k hk
  · intro F hdim
    exact OMA.X195w1_285581.part2c F hdim
  · intro F c c0 hdim r d h
    exact OMA.X195w1_285581.box F c c0 hdim r d h
  · intro F c c0 hdim r hr
    exact OMA.X195w1_285581.part3b F c c0 hdim r hr
  · intro F c c0 hdim d hd
    exact OMA.X195w1_285581.part3c F c c0 hdim d hd
  · refine ⟨⟨0, by simp⟩, OMA.X195w1_285581.exp_ann, fun k =>
      ⟨OMA.X195w1_285581.part2a OMA.X195w1_285581.expS ⟨0, by simp [OMA.X195w1_285581.expS]⟩ k,
        OMA.X195w1_285581.exp_dim k⟩⟩
  · intro cG h hcG G f_coeff F_egf P_egf
    have hg : ∀ a b : ℕ, (fun (i0 k0 : ℕ) => G ((((i0 + 1 : ℕ) : ℚ) - ((k0 + 1 : ℕ) : ℚ)) * h)) a b = cG :=
      fun _ _ => rfl
    have f1 : f_coeff 1 = -cG := OMA.X195w1_285581.fco_one cG _ hg
    have f2 : ∀ d : ℕ, 2 ≤ d → f_coeff d = 0 := fun d hd => OMA.X195w1_285581.fco_big cG d hd _ hg
    refine ⟨f1, f2, ⟨1, ?_⟩, ?_⟩
    · show f_coeff 1 / ((Nat.factorial 1 : ℕ) : ℚ) ≠ 0
      rw [f1]; simp [hcG]
    · exact OMA.X195w1_285581.egf_ann F_egf rfl (fun m => by
        show f_coeff (m + 2) / ((Nat.factorial (m + 2) : ℕ) : ℚ) = 0
        rw [f2 (m + 2) (by omega), zero_div])
