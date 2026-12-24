import OMAStatements.S_arxiv_2610_26774
import Mathlib

-- Theorem Qidentity of arXiv:2610.26774, following the paper's proof. Additivity gives
-- A_pq = x_p - x_q; put z_p = δ x_p in ZMod K. Each factor is 1 or t according to whether a
-- residue lies in a cyclic interval of δ residues, so L_r = t^α_r and R_r = t^β_r. For a
-- residue c and a cut j, G_c(j) counts the points before the cut outside I_c and the points
-- after it outside I_{c-1}. Then G_{z_r}(r) = α_r + 1, G_{z_r+δ}(r+1) = β_r + 1, and passing r
-- changes G_c only when z_r = c (down by one) or z_r = c - δ (up by one). Telescoping
-- t^G over the cut and summing over c gives (t - 1)(Σ t^β - Σ t^α) = 0 in ℤ[t].

namespace OMA.Proof_arxiv_2610_26774

open Polynomial Finset OMA.S_arxiv_2610_26774

section

variable {K δ : ℕ}

lemma condA (hK : δ < K) [NeZero K] (w : ℤ) :
    (1 ≤ w % K ∧ w % K ≤ δ) ↔ (((δ : ℤ) - w : ℤ) : ZMod K).val < δ := by
  have hK0 : (0 : ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  rw [← Nat.cast_lt (α := ℤ), ZMod.val_intCast, Int.sub_emod,
    Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ δ) (by exact_mod_cast hK)]
  have hm0 : 0 ≤ w % K := Int.emod_nonneg _ hK0.ne'
  have hmK : w % K < K := Int.emod_lt_of_pos _ hK0
  by_cases hm : w % K ≤ δ
  · have e : ((δ : ℤ) - w % K) % K = δ - w % K := Int.emod_eq_of_lt (by omega) (by omega)
    rw [e]
    omega
  · have e : ((δ : ℤ) - w % K) % K = δ - w % K + K := by
      rw [← Int.add_emod_right ((δ : ℤ) - w % K) K]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e]
    omega

lemma condB (hK : δ < K) (h1K : 1 < K) [NeZero K] (w : ℤ) :
    (1 ≤ w % K ∧ w % K ≤ δ) ↔ ((w - 1 : ℤ) : ZMod K).val < δ := by
  have hK0 : (0 : ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  rw [← Nat.cast_lt (α := ℤ), ZMod.val_intCast, Int.sub_emod,
    Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by exact_mod_cast h1K)]
  have hm0 : 0 ≤ w % K := Int.emod_nonneg _ hK0.ne'
  have hmK : w % K < K := Int.emod_lt_of_pos _ hK0
  by_cases hm : 1 ≤ w % K
  · have e : (w % K - 1) % (K : ℤ) = w % K - 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [e]
    omega
  · have e : (w % K - 1) % (K : ℤ) = w % K - 1 + K := by
      rw [← Int.add_emod_right (w % K - 1) K]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e]
    omega

/-- v lies in the cyclic interval I_c = {c - δ + 1, ..., c}. -/
abbrev mem (δ : ℕ) (c v : ZMod K) : Prop := (c - v).val < δ

lemma val_pred [NeZero K] [Fact (1 < K)] (a : ZMod K) :
    (a - 1).val + 1 = a.val ∨ ((a - 1).val + 1 = K ∧ a.val = 0) := by
  have h := ZMod.val_add (a - 1) 1
  rw [sub_add_cancel, ZMod.val_one] at h
  have hl := ZMod.val_lt (a - 1)
  by_cases hc : (a - 1).val + 1 < K
  · left
    rw [h, Nat.mod_eq_of_lt hc]
  · right
    have he : (a - 1).val + 1 = K := by omega
    refine ⟨he, ?_⟩
    rw [h, he, Nat.mod_self]

lemma val_delta (hK : δ < K) [NeZero K] : ((δ : ZMod K)).val = δ := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hK]

variable [NeZero K] [Fact (1 < K)]

lemma L1 (c v : ZMod K) (h1 : mem δ c v) (h2 : ¬ mem δ (c - 1) v) : v = c := by
  have e : c - 1 - v = (c - v) - 1 := by ring
  rw [mem, e] at h2
  rcases val_pred (c - v) with h | ⟨_, h⟩
  · exact absurd (by omega) h2
  · rw [ZMod.val_eq_zero, sub_eq_zero] at h
    exact h.symm

lemma L2 (hK : δ < K) (c v : ZMod K) (h1 : ¬ mem δ c v) (h2 : mem δ (c - 1) v) :
    v + (δ : ZMod K) = c := by
  have e : c - 1 - v = (c - v) - 1 := by ring
  rw [mem, e] at h2
  rw [mem] at h1
  rcases val_pred (c - v) with h | ⟨h, _⟩
  · have hv : (c - v).val = (δ : ZMod K).val := by rw [val_delta hK]; omega
    have := ZMod.val_injective K hv
    rw [← this]
    ring
  · omega

lemma L3 (hδ : 1 ≤ δ) (c : ZMod K) : mem δ c c := by
  simp only [mem, sub_self, ZMod.val_zero]
  omega

lemma L4 (hK : δ < K) (c : ZMod K) : ¬ mem δ (c - 1) c := by
  have e : c - 1 - c = (0 : ZMod K) - 1 := by ring
  rw [mem, e]
  rcases val_pred (0 : ZMod K) with h | ⟨h, _⟩
  · rw [ZMod.val_zero] at h
    omega
  · omega

lemma L5 (hK : δ < K) (v : ZMod K) : ¬ mem δ (v + (δ : ZMod K)) v := by
  rw [mem, add_sub_cancel_left, val_delta hK]
  omega

lemma L6 (hδ : 1 ≤ δ) (hK : δ < K) (v : ZMod K) : mem δ (v + (δ : ZMod K) - 1) v := by
  have e : v + (δ : ZMod K) - 1 - v = (δ : ZMod K) - 1 := by ring
  rw [mem, e]
  rcases val_pred (δ : ZMod K) with h | ⟨_, h⟩
  · rw [val_delta hK] at h
    omega
  · rw [val_delta hK] at h
    omega

lemma L7 (hδ : 1 ≤ δ) (hK : δ < K) (v : ZMod K) : v + (δ : ZMod K) ≠ v := by
  intro h
  have : (δ : ZMod K) = 0 := by
    have := congrArg (· - v) h
    simpa using this
  have h2 := congrArg ZMod.val this
  rw [val_delta hK, ZMod.val_zero] at h2
  omega

end

lemma sum_sep {N : ℕ} (r : Fin N) (f g : Fin N → ℕ) (d1 d2 : ℕ)
    (h1 : ∀ p, p ≠ r → f p = g p) (h2 : f r + d1 = g r + d2) :
    ∑ p, f p + d1 = ∑ p, g p + d2 := by
  have hf := Finset.add_sum_erase Finset.univ f (Finset.mem_univ r)
  have hg := Finset.add_sum_erase Finset.univ g (Finset.mem_univ r)
  have hs : ∑ x ∈ Finset.univ.erase r, f x = ∑ x ∈ Finset.univ.erase r, g x :=
    Finset.sum_congr rfl (fun p hp => h1 p (Finset.ne_of_mem_erase hp))
  omega

lemma prod_form {N : ℕ} (P M : Fin N → Prop) [DecidablePred P] [DecidablePred M]
    (f : Fin N → ℤ[X]) (hf : ∀ p, P p → f p = if M p then 1 else X) :
    ∏ p ∈ univ.filter P, f p = X ^ ∑ p, (if P p ∧ ¬ M p then 1 else 0) := by
  rw [Finset.prod_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : P p
  · rw [hf p hp]
    by_cases hm : M p <;> simp [hp, hm]
  · simp [hp]

section

variable {K δ : ℕ} {N : ℕ} (z : Fin N → ZMod K)

def G (δ : ℕ) (c : ZMod K) (j : ℕ) : ℕ :=
  ∑ p, ((if p.val < j ∧ ¬ mem δ c (z p) then 1 else 0) +
    (if j ≤ p.val ∧ ¬ mem δ (c - 1) (z p) then 1 else 0))

def α (δ : ℕ) (r : Fin N) : ℕ :=
  ∑ p, ((if p < r ∧ ¬ mem δ (z r) (z p) then 1 else 0) +
    (if r < p ∧ ¬ mem δ (z r - 1) (z p) then 1 else 0))

def β (δ : ℕ) (r : Fin N) : ℕ :=
  ∑ p, ((if p < r ∧ ¬ mem δ (z r + (δ : ZMod K)) (z p) then 1 else 0) +
    (if r < p ∧ ¬ mem δ (z r + (δ : ZMod K) - 1) (z p) then 1 else 0))

variable [NeZero K] [Fact (1 < K)]

lemma G_alpha (hK : δ < K) (r : Fin N) : G z δ (z r) r.val = α z δ r + 1 := by
  have := sum_sep r
    (fun p => (if p.val < r.val ∧ ¬ mem δ (z r) (z p) then 1 else 0) +
      (if r.val ≤ p.val ∧ ¬ mem δ (z r - 1) (z p) then 1 else 0))
    (fun p => (if p < r ∧ ¬ mem δ (z r) (z p) then 1 else 0) +
      (if r < p ∧ ¬ mem δ (z r - 1) (z p) then 1 else 0)) 0 1 ?_ ?_
  · simpa [G, α] using this
  · intro p hp
    have hne := Fin.val_ne_of_ne hp
    have e : (r.val ≤ p.val) ↔ (r < p) := by rw [Fin.lt_def]; omega
    simp only [Fin.lt_def, e]
  · have h4 := L4 (δ := δ) hK (z r)
    rw [if_neg (by simp), if_pos ⟨le_refl _, h4⟩, if_neg (by simp), if_neg (by simp)]

lemma G_beta (hK : δ < K) (r : Fin N) :
    G z δ (z r + (δ : ZMod K)) (r.val + 1) = β z δ r + 1 := by
  have := sum_sep r
    (fun p => (if p.val < r.val + 1 ∧ ¬ mem δ (z r + (δ : ZMod K)) (z p) then 1 else 0) +
      (if r.val + 1 ≤ p.val ∧ ¬ mem δ (z r + (δ : ZMod K) - 1) (z p) then 1 else 0))
    (fun p => (if p < r ∧ ¬ mem δ (z r + (δ : ZMod K)) (z p) then 1 else 0) +
      (if r < p ∧ ¬ mem δ (z r + (δ : ZMod K) - 1) (z p) then 1 else 0)) 0 1 ?_ ?_
  · simpa [G, β] using this
  · intro p hp
    have hne := Fin.val_ne_of_ne hp
    have e1 : (p.val < r.val + 1) ↔ (p < r) := by rw [Fin.lt_def]; omega
    have e2 : (r.val + 1 ≤ p.val) ↔ (r < p) := by rw [Fin.lt_def]; omega
    simp only [e1, e2]
  · have h5 := L5 (δ := δ) hK (z r)
    rw [if_pos ⟨Nat.lt_succ_self _, h5⟩, if_neg (by simp), if_neg (by simp), if_neg (by simp)]

lemma G_step (c : ZMod K) (r : Fin N) :
    G z δ c (r.val + 1) + (if ¬ mem δ (c - 1) (z r) then 1 else 0) =
      G z δ c r.val + (if ¬ mem δ c (z r) then 1 else 0) := by
  apply sum_sep r
  · intro p hp
    have hne := Fin.val_ne_of_ne hp
    have e1 : (p.val < r.val + 1) ↔ (p.val < r.val) := by omega
    have e2 : (r.val + 1 ≤ p.val) ↔ (r.val ≤ p.val) := by omega
    simp only [e1, e2]
  · simp only [lt_add_iff_pos_right, Nat.lt_one_iff, lt_irrefl, false_and, if_false,
      le_refl, true_and, Nat.not_succ_le_self, zero_add, add_zero]
    by_cases h1 : mem δ c (z r) <;> by_cases h2 : mem δ (c - 1) (z r) <;> simp [h1, h2]

lemma G_last (c : ZMod K) : G z δ c N = ∑ p, (if ¬ mem δ c (z p) then 1 else 0) := by
  unfold G
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := p.isLt
  have h2 : ¬ N ≤ p.val := by omega
  simp [h1, h2]

lemma G_zero (c : ZMod K) : G z δ c 0 = ∑ p, (if ¬ mem δ (c - 1) (z p) then 1 else 0) := by
  unfold G
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

lemma hcase (hδ : 1 ≤ δ) (hK : δ < K) (c : ZMod K) (r : Fin N) :
    (X : ℤ[X]) ^ G z δ c (r.val + 1) - X ^ G z δ c r.val =
      (X - 1) * ((if z r + (δ : ZMod K) = c then X ^ β z δ r else 0) -
        (if z r = c then X ^ α z δ r else 0)) := by
  have hs := G_step z (δ := δ) c r
  by_cases m1 : mem δ c (z r) <;> by_cases m2 : mem δ (c - 1) (z r)
  · have n1 : z r ≠ c := by
      intro h; rw [h] at m2; exact L4 hK c m2
    have n2 : z r + (δ : ZMod K) ≠ c := by
      intro h; rw [← h] at m1; exact L5 hK _ m1
    simp only [m1, m2, not_true_eq_false, if_false, add_zero] at hs
    rw [hs, if_neg n1, if_neg n2]
    ring
  · have e := L1 c (z r) m1 m2
    have n2 : z r + (δ : ZMod K) ≠ c := by rw [e]; exact L7 hδ hK c
    have ga := G_alpha z hK r
    rw [e] at ga
    simp only [m1, m2, not_true_eq_false, not_false_eq_true, if_true, if_false, add_zero] at hs
    rw [if_pos e, if_neg n2]
    have h3 : G z δ c (r.val + 1) = α z δ r := by omega
    rw [h3, ga, pow_succ]
    ring
  · have e := L2 hK c (z r) m1 m2
    have n1 : z r ≠ c := by
      intro h; rw [h] at m1; exact m1 (L3 hδ c)
    have gb := G_beta z hK r
    rw [e] at gb
    simp only [m1, m2, not_true_eq_false, not_false_eq_true, if_true, if_false, add_zero] at hs
    rw [if_pos e, if_neg n1]
    have h3 : G z δ c r.val = β z δ r := by omega
    rw [h3, gb, pow_succ]
    ring
  · have n1 : z r ≠ c := by
      intro h; rw [h] at m1; exact m1 (L3 hδ c)
    have n2 : z r + (δ : ZMod K) ≠ c := by
      intro h; rw [← h] at m2; exact m2 (L6 hδ hK _)
    simp only [m1, m2, not_false_eq_true, if_true] at hs
    have h3 : G z δ c (r.val + 1) = G z δ c r.val := by omega
    rw [h3, if_neg n1, if_neg n2]
    ring

lemma key (hδ : 1 ≤ δ) (hK : δ < K) :
    ∑ r, (X : ℤ[X]) ^ α z δ r = ∑ r, X ^ β z δ r := by
  have tele : ∀ c : ZMod K, ∑ r : Fin N, ((X : ℤ[X]) ^ G z δ c (r.val + 1) - X ^ G z δ c r.val) =
      X ^ G z δ c N - X ^ G z δ c 0 := by
    intro c
    rw [Fin.sum_univ_eq_sum_range (fun i => (X : ℤ[X]) ^ G z δ c (i + 1) - X ^ G z δ c i) N]
    exact Finset.sum_range_sub (fun i => (X : ℤ[X]) ^ G z δ c i) N
  have total : ∑ c : ZMod K, ((X : ℤ[X]) ^ G z δ c N - X ^ G z δ c 0) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simp only [G_zero, G_last]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod K)) _ _ (fun c => by simp)
  have hmain : (X - 1 : ℤ[X]) * (∑ r, X ^ β z δ r - ∑ r, X ^ α z δ r) = 0 := by
    rw [← total]
    simp_rw [← tele, hcase z hδ hK]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  have hX : (X - 1 : ℤ[X]) ≠ 0 := by
    have := X_sub_C_ne_zero (1 : ℤ)
    simpa using this
  rcases mul_eq_zero.mp hmain with h | h
  · exact absurd h hX
  · exact (sub_eq_zero.mp h).symm

end

theorem main_proof : ∀ (K δ : ℕ), 1 ≤ δ → δ < K →
    ∀ (N : ℕ) (A : Fin N → Fin N → ℤ),
      (∀ p q r : Fin N, p < q → q < r → A p r = A p q + A q r) →
      ∑ r : Fin N, (∏ p ∈ Finset.univ.filter (· < r), Q K δ (A p r + 1)) *
          (∏ q ∈ Finset.univ.filter (r < ·), Q K δ (A r q)) =
        ∑ r : Fin N, (∏ p ∈ Finset.univ.filter (· < r), Q K δ (A p r)) *
          (∏ q ∈ Finset.univ.filter (r < ·), Q K δ (A r q + 1)) := by
  intro K δ hδ hK N A hA
  haveI : NeZero K := ⟨by omega⟩
  haveI : Fact (1 < K) := ⟨by omega⟩
  cases N with
  | zero => simp
  | succ n =>
    set last : Fin (n + 1) := Fin.last n with hlast
    set x : Fin (n + 1) → ℤ := fun p => if p = last then 0 else A p last with hxdef
    have hx : ∀ p q, p < q → A p q = x p - x q := by
      intro p q hpq
      have hp : p ≠ last := by
        intro h; rw [h] at hpq; exact absurd (Fin.le_last q) (not_le.mpr hpq)
      by_cases hq : q = last
      · simp [hxdef, hp, hq]
      · have hql : q < last := lt_of_le_of_ne (Fin.le_last q) hq
        simp only [hxdef, hp, hq, if_false]
        rw [hA p q last hpq hql]
        ring
    set z : Fin (n + 1) → ZMod K := fun p => (((δ : ℤ) * x p : ℤ) : ZMod K) with hzdef
    have QA : ∀ (w : ℤ) (c v : ZMod K), (((δ : ℤ) - δ * w : ℤ) : ZMod K) = c - v →
        Q K δ w = if mem δ c v then 1 else X := by
      intro w c v h
      unfold Q
      by_cases h1 : 1 ≤ ((δ : ℤ) * w) % K ∧ ((δ : ℤ) * w) % K ≤ δ
      · have h2 := (condA hK (δ * w)).mp h1
        rw [h] at h2
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ mem δ c v := fun h' => h1 ((condA hK (δ * w)).mpr (by rw [h]; exact h'))
        rw [if_neg h1, if_neg h2]
    have QB : ∀ (w : ℤ) (c v : ZMod K), (((δ : ℤ) * w - 1 : ℤ) : ZMod K) = c - v →
        Q K δ w = if mem δ c v then 1 else X := by
      intro w c v h
      unfold Q
      by_cases h1 : 1 ≤ ((δ : ℤ) * w) % K ∧ ((δ : ℤ) * w) % K ≤ δ
      · have h2 := (condB hK (by omega) (δ * w)).mp h1
        rw [h] at h2
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ mem δ c v :=
          fun h' => h1 ((condB hK (by omega) (δ * w)).mpr (by rw [h]; exact h'))
        rw [if_neg h1, if_neg h2]
    have hL : ∀ r, (∏ p ∈ Finset.univ.filter (· < r), Q K δ (A p r + 1)) *
        (∏ q ∈ Finset.univ.filter (r < ·), Q K δ (A r q)) = X ^ α z δ r := by
      intro r
      rw [prod_form (· < r) (fun p => mem δ (z r) (z p)) _ (fun p hp => QA _ _ _ (by
            rw [hx p r hp, hzdef]; push_cast; ring)),
        prod_form (r < ·) (fun q => mem δ (z r - 1) (z q)) _ (fun q hq => QB _ _ _ (by
            rw [hx r q hq, hzdef]; push_cast; ring)),
        ← pow_add, ← Finset.sum_add_distrib]
      rfl
    have hR : ∀ r, (∏ p ∈ Finset.univ.filter (· < r), Q K δ (A p r)) *
        (∏ q ∈ Finset.univ.filter (r < ·), Q K δ (A r q + 1)) = X ^ β z δ r := by
      intro r
      rw [prod_form (· < r) (fun p => mem δ (z r + (δ : ZMod K)) (z p)) _ (fun p hp => QA _ _ _ (by
            rw [hx p r hp, hzdef]; push_cast; ring)),
        prod_form (r < ·) (fun q => mem δ (z r + (δ : ZMod K) - 1) (z q)) _ (fun q hq => QB _ _ _ (by
            rw [hx r q hq, hzdef]; push_cast; ring)),
        ← pow_add, ← Finset.sum_add_distrib]
      rfl
    rw [Finset.sum_congr rfl (fun r _ => hL r), Finset.sum_congr rfl (fun r _ => hR r)]
    exact key z hδ hK

end OMA.Proof_arxiv_2610_26774

open OMA.Proof_arxiv_2610_26774 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_26774.main := main_proof
