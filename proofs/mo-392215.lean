import OMAStatements.S_mo_392215
import Mathlib

namespace OMA_H_S

def D (u w : ℤ × ℤ) : ℤ := u.1 * w.2 - u.2 * w.1
def P (u : ℤ × ℤ) : Prop := Nat.gcd u.1.natAbs u.2.natAbs = 1

lemma P_iff (u : ℤ × ℤ) : P u ↔ IsCoprime u.1 u.2 := by
  rw [Int.isCoprime_iff_gcd_eq_one]; rfl

lemma res (w : ℤ × ℤ) (hw : P w) : ∀ n : ℕ, ∀ u : ℤ × ℤ, P u → 0 < D u w → (D u w).toNat = n →
    ∃ vs : List (ℤ × ℤ), vs.head? = some u ∧ vs.getLast? = some w ∧ 2 ≤ vs.length ∧
      (∀ v ∈ vs, P v ∧ 0 ≤ D u v ∧ 0 ≤ D v w) ∧ vs.IsChain (fun a b => D a b = 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hd hn
    have huu : D u u = 0 := by unfold D; ring
    have hww : D w w = 0 := by unfold D; ring
    by_cases h1 : D u w = 1
    · refine ⟨[u, w], rfl, rfl, le_refl 2, ?_, by simp [h1]⟩
      intro v hv
      simp at hv
      rcases hv with rfl | rfl
      · exact ⟨hu, by omega, by omega⟩
      · exact ⟨hw, by omega, by omega⟩
    have hd1 : 1 < D u w := by omega
    obtain ⟨x, y, hxy⟩ := (P_iff u).1 hu
    set d := D u w with hdd
    set t := -(D (-y, x) w / d) with ht
    set v : ℤ × ℤ := (-y + t * u.1, x + t * u.2) with hv
    have huv : D u v = 1 := by
      rw [← hxy]; simp only [D, hv]; ring
    have hvw : D v w = D (-y, x) w % d := by
      rw [Int.emod_def]
      have : D v w = D (-y, x) w + t * d := by
        rw [hdd]; simp only [D, hv]; ring
      rw [this, ht]; ring
    have hlt : D v w < d := by rw [hvw]; exact Int.emod_lt_of_pos _ hd
    have hge : 0 ≤ D v w := by rw [hvw]; exact Int.emod_nonneg _ (by omega)
    have id1 : d * v.1 = D v w * u.1 + D u v * w.1 := by
      rw [hdd]; simp only [D]; ring
    have id2 : d * v.2 = D v w * u.2 + D u v * w.2 := by
      rw [hdd]; simp only [D]; ring
    have hpos : 0 < D v w := by
      rcases hge.lt_or_eq with h | h
      · exact h
      exfalso
      rw [← h, huv] at id1 id2
      simp at id1 id2
      obtain ⟨p, q, hpq⟩ := (P_iff w).1 hw
      have : d ∣ 1 := ⟨p * v.1 + q * v.2, by rw [← hpq, ← id1, ← id2]; ring⟩
      have := Int.le_of_dvd one_pos this
      omega
    have hvp : P v := by
      rw [P_iff]
      refine ⟨-u.2, u.1, ?_⟩
      rw [← huv]; unfold D; ring
    obtain ⟨vs, h2, h3, h4, h5, h6⟩ := ih (D v w).toNat (by omega) v hvp hpos rfl
    obtain ⟨r, rfl⟩ : ∃ r, vs = v :: r := by
      cases vs with
      | nil => simp at h2
      | cons a r => simp at h2; exact ⟨r, by rw [h2]⟩
    refine ⟨u :: v :: r, rfl, ?_, by simp, ?_, ?_⟩
    · rw [List.getLast?_cons_cons]; exact h3
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨hu, by omega, by omega⟩
      obtain ⟨a, b, c⟩ := h5 z hz
      refine ⟨a, ?_, c⟩
      have key : D v w * D u z = D z w * D u v + D v z * d := by
        rw [hdd]; unfold D; ring
      rw [huv] at key
      have : 0 ≤ D v w * D u z := by
        rw [key]
        have := mul_nonneg b hd.le
        omega
      exact nonneg_of_mul_nonneg_right this hpos
    · exact List.isChain_cons_cons.2 ⟨huv, h6⟩

lemma ref (b : ℤ × ℤ) : ∀ (S : List (ℤ × ℤ)) (a : ℤ × ℤ), S.head? = some a → S.getLast? = some b →
    (∀ s ∈ S, P s) → S.IsChain (fun a b => 0 < D a b) →
    ∃ R : List (ℤ × ℤ), R.head? = some a ∧ R.getLast? = some b ∧ (∀ s ∈ S, s ∈ R) ∧
      (∀ v ∈ R, P v) ∧ R.IsChain (fun a b => D a b = 1) := by
  intro S
  induction S with
  | nil => intro a h; simp at h
  | cons x S ih =>
    intro a ha hb hp hc
    simp at ha
    subst ha
    cases S with
    | nil => exact ⟨[x], rfl, hb, fun _ h => h, hp, List.isChain_singleton _⟩
    | cons y T =>
      rw [List.getLast?_cons_cons] at hb
      rw [List.isChain_cons_cons] at hc
      obtain ⟨R, r1, r2, r3, r4, r5⟩ := ih y rfl hb (fun s hs => hp s (List.mem_cons_of_mem _ hs)) hc.2
      obtain ⟨vs, v1, v2, v3, v4, v5⟩ := res y (hp y (by simp)) _ x (hp x (by simp)) hc.1 rfl
      obtain ⟨r, rfl⟩ : ∃ r, R = y :: r := by
        cases R with
        | nil => simp at r1
        | cons a r => simp at r1; exact ⟨r, by rw [r1]⟩
      have hx : x ∈ vs := List.mem_of_mem_head? v1
      have hy : y ∈ vs := List.mem_of_mem_getLast? v2
      refine ⟨vs ++ r, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.head?_append, v1]; rfl
      · rw [List.getLast?_append]
        cases r with
        | nil => simp at r2 ⊢; rw [v2, r2]
        | cons c r =>
          rw [List.getLast?_cons_cons] at r2
          rw [r2]; rfl
      · intro s hs
        rw [List.mem_append]
        rcases List.mem_cons.1 hs with rfl | hs
        · exact Or.inl hx
        rcases List.mem_cons.1 (r3 s hs) with rfl | h
        · exact Or.inl hy
        · exact Or.inr h
      · intro s hs
        rcases List.mem_append.1 hs with h | h
        · exact (v4 s h).1
        · exact r4 s (List.mem_cons_of_mem _ h)
      · rw [List.isChain_cons] at r5
        refine v5.append r5.2 ?_
        intro p hp' q hq
        rw [v2] at hp'
        simp at hp'
        subst hp'
        exact r5.1 q hq

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_392215.main := by
  intro det prim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u w
    constructor
    · intro h
      obtain ⟨a, b, h1⟩ := h (1, 0)
      obtain ⟨c, d, h2⟩ := h (0, 1)
      simp [Prod.ext_iff] at h1 h2
      have : det u w * (a * d - b * c) = 1 := by
        change (u.1 * w.2 - u.2 * w.1) * (a * d - b * c) = 1
        have e : (u.1 * w.2 - u.2 * w.1) * (a * d - b * c) =
          (a * u.1 + b * w.1) * (c * u.2 + d * w.2) - (a * u.2 + b * w.2) * (c * u.1 + d * w.1) := by ring
        rw [e, h1.1, h1.2, h2.1, h2.2]; ring
      exact Int.eq_one_or_neg_one_of_mul_eq_one this
    · intro h z
      have hs : det u w * det u w = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
      change (u.1 * w.2 - u.2 * w.1) * (u.1 * w.2 - u.2 * w.1) = 1 at hs
      refine ⟨(z.1 * w.2 - z.2 * w.1) * (u.1 * w.2 - u.2 * w.1),
        (u.1 * z.2 - u.2 * z.1) * (u.1 * w.2 - u.2 * w.1), ?_⟩
      ext
      · simp
        linear_combination z.1 * hs
      · simp
        linear_combination z.2 * hs
  · intro u w hu hw hd
    exact OMA_H_S.res w hw _ u hu hd rfl
  · intro S h1 h2 h3 h4
    obtain ⟨R, a, b, c, d, e⟩ := OMA_H_S.ref (1, 0) S (0, 1) h1 h2 h3 h4
    exact ⟨R, a, b, c, d, e, by simp [det]⟩
  · refine ⟨fun k => [(0, 1), (-1, -(k:ℤ)), (0, -1), (1, 0)], ?_, ?_⟩
    · intro k
      refine ⟨rfl, rfl, ?_, ?_, by simp [det], ?_⟩
      · intro v hv
        simp at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp [prim]
      · simp [det]
      · intro a b hab
        rcases lt_trichotomy a 0 with ha | ha | ha
        · exact ⟨(1, 0), by simp, by simpa using ha⟩
        all_goals rcases lt_trichotomy b 0 with hb | hb | hb
        all_goals first
          | exact ⟨(0, 1), by simp, by simpa using hb⟩
          | exact ⟨(0, -1), by simp, by simpa using hb⟩
          | skip
        · exact absurd hab (by simp [ha, hb])
        · refine ⟨(-1, -(k:ℤ)), by simp, ?_⟩
          simp [hb, ha]
    · intro j k hjk h
      have : ((-1, -(j:ℤ)) : ℤ × ℤ) ∈ {v : ℤ × ℤ | v ∈ [(0, 1), (-1, -(k:ℤ)), (0, -1), (1, 0)]} := by
        rw [← h]; simp
      simp at this
      exact hjk this
