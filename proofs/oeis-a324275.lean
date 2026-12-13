import OMAStatements.S_oeis_a324275
import Mathlib

namespace OMA.Aux324275
open OMA.S_oeis_a324275

theorem tri_mod4 (d : ℕ) : d * (d + 1) / 2 % 2 = if d % 4 = 1 ∨ d % 4 = 2 then 1 else 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ d = 4 * q + r :=
    ⟨d / 4, d % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod d 4).symm⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4 * q * q + 2 * q * r + q := ⟨_, rfl⟩
  have h : (4 * q + r) * (4 * q + r + 1) / 2 = 2 * Q + r * (r + 1) / 2 := by
    have : (4 * q + r) * (4 * q + r + 1) = 2 * (2 * Q) + r * (r + 1) := by rw [hQ]; ring
    rw [this]; have : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
    omega
  rw [h]; interval_cases r <;> simp <;> omega

/-- label is odd iff (x + 3y) mod 4 < 2, i.e. (x - y) mod 4 ∈ {0,1}. -/
theorem label_mod_two (s : Square) : label s % 2 = if (s.1 + 3 * s.2) % 4 < 2 then 1 else 0 := by
  unfold label
  have := tri_mod4 (s.1 + s.2)
  simp only at this ⊢
  split_ifs at this ⊢ <;> omega

theorem find_strengthen {α : Type*} (p q : α → Bool) (hq : ∀ a, q a = true → p a = true) :
    ∀ (l : List α) (c : α), l.find? p = some c → q c = true → l.find? q = some c
  | [], c, h, _ => by simp at h
  | a :: l, c, h, hc => by
    by_cases hpa : p a = true
    · rw [List.find?_cons_of_pos hpa] at h
      cases h
      rw [List.find?_cons_of_pos hc]
    · rw [List.find?_cons_of_neg hpa] at h
      have hqa : ¬ q a = true := fun h' => hpa (hq a h')
      rw [List.find?_cons_of_neg hqa]
      exact find_strengthen p q hq l c h hc

theorem find_none_strengthen {α : Type*} (p q : α → Bool) (hq : ∀ a, q a = true → p a = true)
    (l : List α) (h : l.find? p = none) : l.find? q = none := by
  rw [List.find?_eq_none] at h ⊢
  intro a ha hqa; exact h a ha (hq a hqa)

theorem advance_ext (s c : Square) (v E : List Square)
    (h : advance (s :: v) = some (c :: s :: v)) (hc : c ∉ E) :
    advance (s :: (v ++ E)) = some (c :: s :: (v ++ E)) := by
  simp only [advance] at h ⊢
  cases hf : (destinations s (1 + label s % 2)).find?
      (fun t => label t % 2 != label s % 2 && !(s :: v).contains t) with
  | none => rw [hf] at h; simp at h
  | some c' =>
    rw [hf] at h
    simp at h
    subst h
    have := find_strengthen _ (fun t => label t % 2 != label s % 2 && !(s :: (v ++ E)).contains t)
      (by intro a ha; simp at ha ⊢; tauto) _ _ hf (by
        have := List.find?_some hf
        simp at this ⊢; tauto)
    rw [this]; rfl

theorem advance_ext_none (s : Square) (v E : List Square)
    (h : advance (s :: v) = none) : advance (s :: (v ++ E)) = none := by
  simp only [advance] at h ⊢
  cases hf : (destinations s (1 + label s % 2)).find?
      (fun t => label t % 2 != label s % 2 && !(s :: v).contains t) with
  | some c' => rw [hf] at h; simp at h
  | none =>
    rw [find_none_strengthen _ (fun t => label t % 2 != label s % 2 && !(s :: (v ++ E)).contains t)
      (by intro a ha; simp at ha ⊢; tauto) _ hf]
    rfl

def walkFrom (L : List Square) : ℕ → Option (List Square)
  | 0 => some L
  | j + 1 => (walkFrom L j).bind advance

theorem advance_head (s c : Square) (v w : List Square) (h : advance (s :: v) = some (c :: w)) :
    w = s :: v := by
  simp only [advance] at h
  cases hf : (destinations s (1 + label s % 2)).find?
      (fun t => label t % 2 != label s % 2 && !(s :: v).contains t) with
  | none => rw [hf] at h; simp at h
  | some c' => rw [hf] at h; simp at h; exact h.2.symm

theorem advance_some (L M : List Square) (h : advance L = some M) :
    ∃ c, M = c :: L ∧ c ∉ L := by
  match L, h with
  | s :: v, h =>
    simp only [advance] at h
    cases hf : (destinations s (1 + label s % 2)).find?
        (fun t => label t % 2 != label s % 2 && !(s :: v).contains t) with
    | none => rw [hf] at h; simp at h
    | some c' =>
      rw [hf] at h; simp at h
      refine ⟨c', h.symm, ?_⟩
      have := List.find?_some hf
      simp at this; simpa using this.2

/-- The walk from `s` with extra old history `E` that it never visits behaves the same. -/
theorem walkFrom_ext (s : Square) (E : List Square) :
    ∀ j M, walkFrom [s] j = some M → (∀ t ∈ M, t ∉ E) → walkFrom (s :: E) j = some (M ++ E)
  | 0, M, h, _ => by simp [walkFrom] at h ⊢; subst h; rfl
  | j + 1, M, h, hE => by
    simp only [walkFrom] at h ⊢
    cases hj : walkFrom [s] j with
    | none => rw [hj] at h; simp at h
    | some M0 =>
      rw [hj] at h
      simp only [Option.bind_some] at h
      obtain ⟨c, rfl, -⟩ := advance_some _ _ h
      have hM0 : ∀ t ∈ M0, t ∉ E := fun t ht => hE t (List.mem_cons_of_mem _ ht)
      rw [walkFrom_ext s E j M0 hj hM0]
      simp only [Option.bind_some]
      match M0, h with
      | s0 :: v, h =>
        have := advance_ext s0 c v E h (hE c (List.mem_cons_self ..))
        simpa using this

theorem walkFrom_ne_nil (s : Square) : ∀ j M, walkFrom [s] j = some M → M ≠ []
  | 0, M, h => by simp [walkFrom] at h; subst h; simp
  | j + 1, M, h => by
    simp only [walkFrom] at h
    cases hj : walkFrom [s] j with
    | none => rw [hj] at h; simp at h
    | some M0 =>
      rw [hj] at h; simp only [Option.bind_some] at h
      obtain ⟨c, rfl, -⟩ := advance_some _ _ h; simp

theorem walkFrom_ext_none (s : Square) (E : List Square) (j : ℕ) (M : List Square)
    (h : walkFrom [s] j = some M) (hn : advance M = none) (hE : ∀ t ∈ M, t ∉ E) :
    walkFrom (s :: E) (j + 1) = none := by
  simp only [walkFrom]
  rw [walkFrom_ext s E j M h hE]
  simp only [Option.bind_some]
  match M, hn with
  | s0 :: v, hn => simpa using advance_ext_none s0 v E hn
  | [], hn => exact absurd rfl (walkFrom_ne_nil s j [] h)

theorem walkFrom_add (L : List Square) (i : ℕ) : ∀ j,
    walkFrom L (i + j) = (walkFrom L i).bind (fun M => walkFrom M j)
  | 0 => by cases walkFrom L i <;> rfl
  | j + 1 => by
    rw [← Nat.add_assoc]; simp only [walkFrom]; rw [walkFrom_add L i j]
    cases walkFrom L i <;> rfl

theorem advance_cons (s : Square) (v : List Square) :
    advance (s :: v) = ((destinations s (1 + label s % 2)).find?
      (fun t => label t % 2 != label s % 2 && !(s :: v).contains t)).map (· :: s :: v) := by
  simp only [advance]; cases (destinations s (1 + label s % 2)).find? _ <;> rfl

theorem par (x y : ℕ) : label (x, y) % 2 = if (x + 3 * y) % 4 < 2 then 1 else 0 := label_mod_two _

/-- even square with (x + 3y) % 4 = 2: left if possible, else up. -/
theorem rule2_left (x y : ℕ) (v : List Square) (hq : (x + 1 + 3 * y) % 4 = 2)
    (hm : (x, y) ∉ (x + 1, y) :: v) :
    advance ((x + 1, y) :: v) = some ((x, y) :: (x + 1, y) :: v) := by
  rw [advance_cons]
  have h1 : label (x + 1, y) % 2 = 0 := by rw [par]; split_ifs <;> omega
  have h2 : label (x, y) % 2 = 1 := by rw [par]; split_ifs <;> omega
  simp only [h1, destinations]
  simp only [List.mem_cons, not_or] at hm
  simp [h2, hm.1, hm.2]


section rules
variable (x y : ℕ) (v : List Square)

theorem pOdd (hq : (x + 3 * y) % 4 < 2) : label (x, y) % 2 = 1 := by rw [par]; split_ifs <;> omega
theorem pEven (hq : 2 ≤ (x + 3 * y) % 4) : label (x, y) % 2 = 0 := by rw [par]; split_ifs <;> omega

theorem oddL (hq : (x + 3 * y) % 4 < 2) (hx : 2 ≤ x) (hm : (x - 2, y) ∉ v) :
    advance ((x, y) :: v) = some ((x - 2, y) :: (x, y) :: v) := by
  rw [advance_cons, pOdd x y hq]
  have h2 := pEven (x - 2) y (by omega)
  have h0 : (x - 2, y) ≠ (x, y) := by simp; omega
  simp [destinations, hx, h2, hm, h0]

theorem oddD (hq : (x + 3 * y) % 4 < 2) (hx : x < 2 ∨ (x - 2, y) ∈ v) (hy : 2 ≤ y)
    (hm : (x, y - 2) ∉ v) :
    advance ((x, y) :: v) = some ((x, y - 2) :: (x, y) :: v) := by
  rw [advance_cons, pOdd x y hq]
  have h3 := pEven x (y - 2) (by omega)
  have h0 : (x, y - 2) ≠ (x, y) := by simp; omega
  by_cases hx2 : 2 ≤ x
  · have hv := hx.resolve_left (by omega)
    simp [destinations, hx2, hy, h3, hm, hv, h0]
  · simp [destinations, hx2, hy, h3, hm, h0]

theorem oddU (hq : (x + 3 * y) % 4 < 2) (hx : x < 2 ∨ (x - 2, y) ∈ v)
    (hy : y < 2 ∨ (x, y - 2) ∈ v) (hm : (x, y + 2) ∉ v) :
    advance ((x, y) :: v) = some ((x, y + 2) :: (x, y) :: v) := by
  rw [advance_cons, pOdd x y hq]
  have h3 := pEven x (y + 2) (by omega)
  have h0 : (x, y + 2) ≠ (x, y) := by simp
  by_cases hx2 : 2 ≤ x <;> by_cases hy2 : 2 ≤ y
  · have hv := hx.resolve_left (by omega)
    have hw := hy.resolve_left (by omega)
    simp [destinations, hx2, hy2, h3, hm, hv, hw, h0]
  · have hv := hx.resolve_left (by omega)
    simp [destinations, hx2, hy2, h3, hm, hv, h0]
  · have hw := hy.resolve_left (by omega)
    simp [destinations, hx2, hy2, h3, hm, hw, h0]
  · simp [destinations, hx2, hy2, h3, hm, h0]

theorem oddR (hq : (x + 3 * y) % 4 < 2) (hx : x < 2 ∨ (x - 2, y) ∈ v)
    (hy : y < 2 ∨ (x, y - 2) ∈ v) (hu : (x, y + 2) ∈ v) (hm : (x + 2, y) ∉ v) :
    advance ((x, y) :: v) = some ((x + 2, y) :: (x, y) :: v) := by
  rw [advance_cons, pOdd x y hq]
  have h3 := pEven x (y + 2) (by omega)
  have h4 := pEven (x + 2) y (by omega)
  have h0 : (x + 2, y) ≠ (x, y) := by simp
  by_cases hx2 : 2 ≤ x <;> by_cases hy2 : 2 ≤ y
  · have hv := hx.resolve_left (by omega)
    have hw := hy.resolve_left (by omega)
    simp [destinations, hx2, hy2, h3, h4, hm, hv, hw, h0, hu]
  · have hv := hx.resolve_left (by omega)
    simp [destinations, hx2, hy2, h3, h4, hm, hv, h0, hu]
  · have hw := hy.resolve_left (by omega)
    simp [destinations, hx2, hy2, h3, h4, hm, hw, h0, hu]
  · simp [destinations, hx2, hy2, h3, h4, hm, h0, hu]

theorem oddStop (hq : (x + 3 * y) % 4 < 2) (hx : x < 2 ∨ (x - 2, y) ∈ v)
    (hy : y < 2 ∨ (x, y - 2) ∈ v) (hu : (x, y + 2) ∈ v) (hr : (x + 2, y) ∈ v) :
    advance ((x, y) :: v) = none := by
  rw [advance_cons, pOdd x y hq]
  by_cases hx2 : 2 ≤ x <;> by_cases hy2 : 2 ≤ y
  · have hv := hx.resolve_left (by omega)
    have hw := hy.resolve_left (by omega)
    simp [destinations, hx2, hy2, hv, hw, hu, hr]
  · have hv := hx.resolve_left (by omega)
    simp [destinations, hx2, hy2, hv, hu, hr]
  · have hw := hy.resolve_left (by omega)
    simp [destinations, hx2, hy2, hw, hu, hr]
  · simp [destinations, hx2, hy2, hu, hr]

theorem e2L (hq : (x + 3 * y) % 4 = 2) (hx : 1 ≤ x) (hm : (x - 1, y) ∉ v) :
    advance ((x, y) :: v) = some ((x - 1, y) :: (x, y) :: v) := by
  rw [advance_cons, pEven x y (by omega)]
  have h2 := pOdd (x - 1) y (by omega)
  have h0 : (x - 1, y) ≠ (x, y) := by simp; omega
  simp [destinations, hx, h2, hm, h0]

theorem e2U (hq : (x + 3 * y) % 4 = 2) (hx : x = 0 ∨ (x - 1, y) ∈ v) (hm : (x, y + 1) ∉ v) :
    advance ((x, y) :: v) = some ((x, y + 1) :: (x, y) :: v) := by
  rw [advance_cons, pEven x y (by omega)]
  have h3 := pOdd x (y + 1) (by omega)
  have h0 : (x, y + 1) ≠ (x, y) := by simp
  by_cases hx1 : 1 ≤ x <;> by_cases hy1 : 1 ≤ y
  · have hv := hx.resolve_left (by omega)
    have h5 := pEven x (y - 1) (by omega)
    simp [destinations, hx1, hy1, h3, h5, hm, hv, h0]
  · have hv := hx.resolve_left (by omega)
    simp [destinations, hx1, hy1, h3, hm, hv, h0]
  · have h5 := pEven x (y - 1) (by omega)
    simp [destinations, hx1, hy1, h3, h5, hm, h0]
  · simp [destinations, hx1, hy1, h3, hm, h0]

theorem e2Stop (hq : (x + 3 * y) % 4 = 2) (hx : x = 0 ∨ (x - 1, y) ∈ v) (hu : (x, y + 1) ∈ v) :
    advance ((x, y) :: v) = none := by
  rw [advance_cons, pEven x y (by omega)]
  have h6 := pEven (x + 1) y (by omega)
  by_cases hx1 : 1 ≤ x <;> by_cases hy1 : 1 ≤ y
  · have hv := hx.resolve_left (by omega)
    have h5 := pEven x (y - 1) (by omega)
    simp [destinations, hx1, hy1, h5, h6, hv, hu]
  · have hv := hx.resolve_left (by omega)
    simp [destinations, hx1, hy1, h6, hv, hu]
  · have h5 := pEven x (y - 1) (by omega)
    simp [destinations, hx1, hy1, h5, h6, hu]
  · simp [destinations, hx1, hy1, h6, hu]

theorem e3D (hq : (x + 3 * y) % 4 = 3) (hy : 1 ≤ y) (hm : (x, y - 1) ∉ v) :
    advance ((x, y) :: v) = some ((x, y - 1) :: (x, y) :: v) := by
  rw [advance_cons, pEven x y (by omega)]
  have h2 := pOdd x (y - 1) (by omega)
  have h0 : (x, y - 1) ≠ (x, y) := by simp; omega
  by_cases hx1 : 1 ≤ x
  · have h5 := pEven (x - 1) y (by omega)
    simp [destinations, hx1, hy, h2, h5, hm, h0]
  · simp [destinations, hx1, hy, h2, hm, h0]

theorem e3R (hq : (x + 3 * y) % 4 = 3) (hy : y = 0 ∨ (x, y - 1) ∈ v) (hm : (x + 1, y) ∉ v) :
    advance ((x, y) :: v) = some ((x + 1, y) :: (x, y) :: v) := by
  rw [advance_cons, pEven x y (by omega)]
  have h3 := pOdd (x + 1) y (by omega)
  have h7 := pEven x (y + 1) (by omega)
  have h0 : (x + 1, y) ≠ (x, y) := by simp
  by_cases hx1 : 1 ≤ x <;> by_cases hy1 : 1 ≤ y
  · have hv := hy.resolve_left (by omega)
    have h5 := pEven (x - 1) y (by omega)
    simp [destinations, hx1, hy1, h3, h5, h7, hm, hv, h0]
  · have h5 := pEven (x - 1) y (by omega)
    simp [destinations, hx1, hy1, h3, h5, h7, hm, h0]
  · have hv := hy.resolve_left (by omega)
    simp [destinations, hx1, hy1, h3, h7, hm, hv, h0]
  · simp [destinations, hx1, hy1, h3, h7, hm, h0]

theorem e3Stop (hq : (x + 3 * y) % 4 = 3) (hy : y = 0 ∨ (x, y - 1) ∈ v) (hr : (x + 1, y) ∈ v) :
    advance ((x, y) :: v) = none := by
  rw [advance_cons, pEven x y (by omega)]
  have h7 := pEven x (y + 1) (by omega)
  by_cases hx1 : 1 ≤ x <;> by_cases hy1 : 1 ≤ y
  · have hv := hy.resolve_left (by omega)
    have h5 := pEven (x - 1) y (by omega)
    simp [destinations, hx1, hy1, h5, h7, hv, hr]
  · have h5 := pEven (x - 1) y (by omega)
    simp [destinations, hx1, hy1, h5, h7, hr]
  · have hv := hy.resolve_left (by omega)
    simp [destinations, hx1, hy1, h7, hv, hr]
  · simp [destinations, hx1, hy1, h7, hr]

end rules

def St (L0 : List Square) (j : ℕ) (h : Square) (Φ : Square → Prop) : Prop :=
  ∃ v, walkFrom L0 j = some (h :: v) ∧ ∀ t, t ∈ v ↔ Φ t

theorem St_next {L0 j h Φ} (hS : St L0 j h Φ) (c : Square)
    (hadv : ∀ v, (∀ t, t ∈ v ↔ Φ t) → advance (h :: v) = some (c :: h :: v)) :
    St L0 (j + 1) c (fun t => t = h ∨ Φ t) := by
  obtain ⟨v, hw, hv⟩ := hS
  refine ⟨h :: v, ?_, ?_⟩
  · simp only [walkFrom, hw, Option.bind_some]; exact hadv v hv
  · intro t; simp [hv]

theorem St_none {L0 j h Φ} (hS : St L0 j h Φ)
    (hadv : ∀ v, (∀ t, t ∈ v ↔ Φ t) → advance (h :: v) = none) : walkFrom L0 (j + 1) = none := by
  obtain ⟨v, hw, hv⟩ := hS
  simp only [walkFrom, hw, Option.bind_some]; exact hadv v hv

theorem St_congr {L0 j h Φ} (Ψ : Square → Prop) (hS : St L0 j h Φ) (hΨ : ∀ t, Φ t ↔ Ψ t) :
    St L0 j h Ψ := by
  obtain ⟨v, hw, hv⟩ := hS; exact ⟨v, hw, fun t => (hv t).trans (hΨ t)⟩

theorem St_start (s : Square) : St [s] 0 s (fun _ => False) := ⟨[], rfl, by simp⟩

section srules
variable {L0 : List Square} {j : ℕ} {x y : ℕ} {Φ : Square → Prop}

theorem sOddL (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 < 2) (hx : 2 ≤ x) (hm : ¬ Φ (x - 2, y)) :
    St L0 (j + 1) (x - 2, y) (fun t => t = (x, y) ∨ Φ t) :=
  St_next hS _ fun v hv => oddL x y v hq hx (by rw [hv]; exact hm)

theorem sOddD (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 < 2) (hx : x < 2 ∨ Φ (x - 2, y))
    (hy : 2 ≤ y) (hm : ¬ Φ (x, y - 2)) :
    St L0 (j + 1) (x, y - 2) (fun t => t = (x, y) ∨ Φ t) :=
  St_next hS _ fun v hv => oddD x y v hq (by rw [hv]; exact hx) hy (by rw [hv]; exact hm)

theorem sOddU (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 < 2) (hx : x < 2 ∨ Φ (x - 2, y))
    (hy : y < 2 ∨ Φ (x, y - 2)) (hm : ¬ Φ (x, y + 2)) :
    St L0 (j + 1) (x, y + 2) (fun t => t = (x, y) ∨ Φ t) :=
  St_next hS _ fun v hv => oddU x y v hq (by rw [hv]; exact hx) (by rw [hv]; exact hy)
    (by rw [hv]; exact hm)

theorem sOddR (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 < 2) (hx : x < 2 ∨ Φ (x - 2, y))
    (hy : y < 2 ∨ Φ (x, y - 2)) (hu : Φ (x, y + 2)) (hm : ¬ Φ (x + 2, y)) :
    St L0 (j + 1) (x + 2, y) (fun t => t = (x, y) ∨ Φ t) :=
  St_next hS _ fun v hv => oddR x y v hq (by rw [hv]; exact hx) (by rw [hv]; exact hy)
    (by rw [hv]; exact hu) (by rw [hv]; exact hm)

theorem sOddStop (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 < 2) (hx : x < 2 ∨ Φ (x - 2, y))
    (hy : y < 2 ∨ Φ (x, y - 2)) (hu : Φ (x, y + 2)) (hr : Φ (x + 2, y)) :
    walkFrom L0 (j + 1) = none :=
  St_none hS fun v hv => oddStop x y v hq (by rw [hv]; exact hx) (by rw [hv]; exact hy)
    (by rw [hv]; exact hu) (by rw [hv]; exact hr)

theorem sE2L (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 = 2) (hx : 1 ≤ x) (hm : ¬ Φ (x - 1, y)) :
    St L0 (j + 1) (x - 1, y) (fun t => t = (x, y) ∨ Φ t) :=
  St_next hS _ fun v hv => e2L x y v hq hx (by rw [hv]; exact hm)

theorem sE2U (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 = 2) (hx : x = 0 ∨ Φ (x - 1, y))
    (hm : ¬ Φ (x, y + 1)) :
    St L0 (j + 1) (x, y + 1) (fun t => t = (x, y) ∨ Φ t) :=
  St_next hS _ fun v hv => e2U x y v hq (by rw [hv]; exact hx) (by rw [hv]; exact hm)

theorem sE2Stop (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 = 2) (hx : x = 0 ∨ Φ (x - 1, y))
    (hu : Φ (x, y + 1)) : walkFrom L0 (j + 1) = none :=
  St_none hS fun v hv => e2Stop x y v hq (by rw [hv]; exact hx) (by rw [hv]; exact hu)

theorem sE3D (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 = 3) (hy : 1 ≤ y) (hm : ¬ Φ (x, y - 1)) :
    St L0 (j + 1) (x, y - 1) (fun t => t = (x, y) ∨ Φ t) :=
  St_next hS _ fun v hv => e3D x y v hq hy (by rw [hv]; exact hm)

theorem sE3R (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 = 3) (hy : y = 0 ∨ Φ (x, y - 1))
    (hm : ¬ Φ (x + 1, y)) :
    St L0 (j + 1) (x + 1, y) (fun t => t = (x, y) ∨ Φ t) :=
  St_next hS _ fun v hv => e3R x y v hq (by rw [hv]; exact hy) (by rw [hv]; exact hm)

theorem sE3Stop (hS : St L0 j (x, y) Φ) (hq : (x + 3 * y) % 4 = 3) (hy : y = 0 ∨ Φ (x, y - 1))
    (hr : Φ (x + 1, y)) : walkFrom L0 (j + 1) = none :=
  St_none hS fun v hv => e3Stop x y v hq (by rw [hv]; exact hy) (by rw [hv]; exact hr)

end srules


def SE (L0 : List Square) (h : Square) (P A : Square → Prop) : Prop :=
  ∃ j, St L0 j h (fun t => P t ∨ A t)

theorem SE_congr {L0 h P A} (B : Square → Prop) (hS : SE L0 h P A) (hB : ∀ a b, A (a, b) ↔ B (a, b)) :
    SE L0 h P B := by
  obtain ⟨j, hj⟩ := hS
  exact ⟨j, St_congr _ hj (by rintro ⟨a, b⟩; rw [hB a b])⟩

section trules
variable {L0 : List Square} {x y : ℕ} {P A : Square → Prop}

theorem tOddL (x' : ℕ) (hx' : x = x' + 2) (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 < 2)
    (hmP : ¬ P (x', y)) (hmA : ¬ A (x', y)) :
    SE L0 (x', y) P (fun t => (t.1 = x ∧ t.2 = y) ∨ A t) := by
  subst hx'; obtain ⟨j, hj⟩ := hS
  refine ⟨j + 1, St_congr _ (sOddL hj hq (by omega) (by simpa using not_or.mpr ⟨hmP, hmA⟩)) ?_⟩
  rintro ⟨a, b⟩; simp only [Prod.mk.injEq]; exact or_left_comm

theorem tOddD (y' : ℕ) (hy' : y = y' + 2) (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 < 2)
    (hx : x < 2 ∨ P (x - 2, y) ∨ A (x - 2, y)) (hmP : ¬ P (x, y')) (hmA : ¬ A (x, y')) :
    SE L0 (x, y') P (fun t => (t.1 = x ∧ t.2 = y) ∨ A t) := by
  subst hy'; obtain ⟨j, hj⟩ := hS
  refine ⟨j + 1, St_congr _ (sOddD hj hq hx (by omega) (by simpa using not_or.mpr ⟨hmP, hmA⟩)) ?_⟩
  rintro ⟨a, b⟩; simp only [Prod.mk.injEq]; exact or_left_comm

theorem tOddU (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 < 2)
    (hx : x < 2 ∨ P (x - 2, y) ∨ A (x - 2, y)) (hy : y < 2 ∨ P (x, y - 2) ∨ A (x, y - 2))
    (hmP : ¬ P (x, y + 2)) (hmA : ¬ A (x, y + 2)) :
    SE L0 (x, y + 2) P (fun t => (t.1 = x ∧ t.2 = y) ∨ A t) := by
  obtain ⟨j, hj⟩ := hS
  refine ⟨j + 1, St_congr _ (sOddU hj hq hx hy (not_or.mpr ⟨hmP, hmA⟩)) ?_⟩
  rintro ⟨a, b⟩; simp only [Prod.mk.injEq]; exact or_left_comm

theorem tOddR (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 < 2)
    (hx : x < 2 ∨ P (x - 2, y) ∨ A (x - 2, y)) (hy : y < 2 ∨ P (x, y - 2) ∨ A (x, y - 2))
    (hu : P (x, y + 2) ∨ A (x, y + 2)) (hmP : ¬ P (x + 2, y)) (hmA : ¬ A (x + 2, y)) :
    SE L0 (x + 2, y) P (fun t => (t.1 = x ∧ t.2 = y) ∨ A t) := by
  obtain ⟨j, hj⟩ := hS
  refine ⟨j + 1, St_congr _ (sOddR hj hq hx hy hu (not_or.mpr ⟨hmP, hmA⟩)) ?_⟩
  rintro ⟨a, b⟩; simp only [Prod.mk.injEq]; exact or_left_comm

theorem tE2L (x' : ℕ) (hx' : x = x' + 1) (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 = 2)
    (hmP : ¬ P (x', y)) (hmA : ¬ A (x', y)) :
    SE L0 (x', y) P (fun t => (t.1 = x ∧ t.2 = y) ∨ A t) := by
  subst hx'; obtain ⟨j, hj⟩ := hS
  refine ⟨j + 1, St_congr _ (sE2L hj hq (by omega) (by simpa using not_or.mpr ⟨hmP, hmA⟩)) ?_⟩
  rintro ⟨a, b⟩; simp only [Prod.mk.injEq]; exact or_left_comm

theorem tE2U (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 = 2)
    (hx : x = 0 ∨ P (x - 1, y) ∨ A (x - 1, y)) (hmP : ¬ P (x, y + 1)) (hmA : ¬ A (x, y + 1)) :
    SE L0 (x, y + 1) P (fun t => (t.1 = x ∧ t.2 = y) ∨ A t) := by
  obtain ⟨j, hj⟩ := hS
  refine ⟨j + 1, St_congr _ (sE2U hj hq hx (not_or.mpr ⟨hmP, hmA⟩)) ?_⟩
  rintro ⟨a, b⟩; simp only [Prod.mk.injEq]; exact or_left_comm

theorem tE3D (y' : ℕ) (hy' : y = y' + 1) (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 = 3)
    (hmP : ¬ P (x, y')) (hmA : ¬ A (x, y')) :
    SE L0 (x, y') P (fun t => (t.1 = x ∧ t.2 = y) ∨ A t) := by
  subst hy'; obtain ⟨j, hj⟩ := hS
  refine ⟨j + 1, St_congr _ (sE3D hj hq (by omega) (by simpa using not_or.mpr ⟨hmP, hmA⟩)) ?_⟩
  rintro ⟨a, b⟩; simp only [Prod.mk.injEq]; exact or_left_comm

theorem tE3R (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 = 3)
    (hy : y = 0 ∨ P (x, y - 1) ∨ A (x, y - 1)) (hmP : ¬ P (x + 1, y)) (hmA : ¬ A (x + 1, y)) :
    SE L0 (x + 1, y) P (fun t => (t.1 = x ∧ t.2 = y) ∨ A t) := by
  obtain ⟨j, hj⟩ := hS
  refine ⟨j + 1, St_congr _ (sE3R hj hq hy (not_or.mpr ⟨hmP, hmA⟩)) ?_⟩
  rintro ⟨a, b⟩; simp only [Prod.mk.injEq]; exact or_left_comm

end trules

def Fin' (L0 : List Square) (Q : Square → Prop) : Prop :=
  ∃ T M, walkFrom L0 T = some M ∧ advance M = none ∧ ∀ t ∈ M, Q t

theorem SE_stop {L0 h P A} (hS : SE L0 h P A)
    (hadv : ∀ v, (∀ t, t ∈ v ↔ P t ∨ A t) → advance (h :: v) = none) :
    Fin' L0 (fun t => t = h ∨ P t ∨ A t) := by
  obtain ⟨j, v, hw, hv⟩ := hS
  refine ⟨j, h :: v, hw, hadv v hv, ?_⟩
  intro t ht; simp only [List.mem_cons] at ht; rcases ht with ht | ht
  · exact Or.inl ht
  · exact Or.inr ((hv t).1 ht)

section tstop
variable {L0 : List Square} {x y : ℕ} {P A : Square → Prop}
theorem tOddStop (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 < 2)
    (hx : x < 2 ∨ P (x - 2, y) ∨ A (x - 2, y)) (hy : y < 2 ∨ P (x, y - 2) ∨ A (x, y - 2))
    (hu : P (x, y + 2) ∨ A (x, y + 2)) (hr : P (x + 2, y) ∨ A (x + 2, y)) :
    Fin' L0 (fun t => t = (x, y) ∨ P t ∨ A t) :=
  SE_stop hS fun v hv => oddStop x y v hq (by rw [hv]; exact hx) (by rw [hv]; exact hy)
    (by rw [hv]; exact hu) (by rw [hv]; exact hr)
theorem tE2Stop (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 = 2)
    (hx : x = 0 ∨ P (x - 1, y) ∨ A (x - 1, y)) (hu : P (x, y + 1) ∨ A (x, y + 1)) :
    Fin' L0 (fun t => t = (x, y) ∨ P t ∨ A t) :=
  SE_stop hS fun v hv => e2Stop x y v hq (by rw [hv]; exact hx) (by rw [hv]; exact hu)
theorem tE3Stop (hS : SE L0 (x, y) P A) (hq : (x + 3 * y) % 4 = 3)
    (hy : y = 0 ∨ P (x, y - 1) ∨ A (x, y - 1)) (hr : P (x + 1, y) ∨ A (x + 1, y)) :
    Fin' L0 (fun t => t = (x, y) ∨ P t ∨ A t) :=
  SE_stop hS fun v hv => e3Stop x y v hq (by rw [hv]; exact hy) (by rw [hv]; exact hr)
end tstop

theorem colDown1 {L0 P A} (i : ℕ) (hS : SE L0 (0, 4 * i + 4) P A)
    (hP : ∀ y, y < 4 * i + 4 → ¬ P (0, y)) (hA : ∀ y, y < 4 * i + 4 → ¬ A (0, y)) :
    SE L0 (0, 4 * i) P (fun t => A t ∨ (t.1 = 0 ∧ 4 * i + 1 ≤ t.2 ∧ t.2 ≤ 4 * i + 4)) := by
  have h1 := tOddD (4 * i + 2) rfl hS (by omega) (by omega) (hP _ (by omega)) (hA _ (by omega))
  have h2 := tE2U h1 (by omega) (by omega) (hP _ (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, hA _ (by omega)⟩)
  have h3 := tOddD (4 * i + 1) rfl h2 (by omega) (by omega) (hP _ (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, by omega, hA _ (by omega)⟩)
  have h4 := tE3D (4 * i) rfl h3 (by omega) (hP _ (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, by omega, by omega, hA _ (by omega)⟩)
  refine SE_congr _ h4 ?_
  intro a b; simp only; constructor
  · rintro (h | h | h | h | h) <;> first | (right; omega) | (left; exact h)
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · omega

theorem colDownN {L0 P} (i : ℕ) : ∀ (n : ℕ) (A : Square → Prop), SE L0 (0, 4 * (i + n)) P A →
    (∀ y, y < 4 * (i + n) → ¬ P (0, y)) → (∀ y, y < 4 * (i + n) → ¬ A (0, y)) →
    SE L0 (0, 4 * i) P (fun t => A t ∨ (t.1 = 0 ∧ 4 * i + 1 ≤ t.2 ∧ t.2 ≤ 4 * (i + n)))
  | 0, A, hS, _, _ => SE_congr _ hS (by intro a b; exact ⟨Or.inl, fun h => h.elim id (fun h => by simp at h; try omega)⟩)
  | n + 1, A, hS, hP, hA => by
    have h1 := colDown1 (i + n) (by rw [show 4 * (i + n) + 4 = 4 * (i + (n + 1)) by ring]; exact hS)
      (fun y hy => hP y (by omega)) (fun y hy => hA y (by omega))
    have h2 := colDownN i n _ h1 (fun y hy => hP y (by omega))
      (by intro y hy; simp only [not_or, not_and]; exact ⟨hA y (by omega), by omega⟩)
    refine SE_congr _ h2 ?_
    intro a b; simp only; constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · right; omega
      · right; omega
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hb : b ≤ 4 * (i + n)
        · right; omega
        · left; right; omega

theorem climb1 {L0 P A} (i : ℕ) (hS : SE L0 (1, 4 * i + 3) P A) (h0 : A (0, 4 * i + 3))
    (h2 : A (1, 4 * i + 2)) (hfP : ∀ y, 4 * i + 4 ≤ y → y ≤ 4 * i + 7 → ¬ P (1, y))
    (hfA : ∀ y, 4 * i + 4 ≤ y → y ≤ 4 * i + 7 → ¬ A (1, y)) :
    SE L0 (1, 4 * i + 7) P (fun t => A t ∨ (t.1 = 1 ∧ 4 * i + 3 ≤ t.2 ∧ t.2 ≤ 4 * i + 6)) := by
  have s1 := tE2U hS (by omega) (Or.inr (Or.inr h0)) (hfP _ (by omega) (by omega))
    (hfA _ (by omega) (by omega))
  have s2 := tOddU s1 (by omega) (by omega) (Or.inr (Or.inr (Or.inr h2)))
    (hfP _ (by omega) (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, hfA _ (by omega) (by omega)⟩)
  have s3 := tE3D (4 * i + 5) rfl s2 (by omega) (hfP _ (by omega) (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, by omega, hfA _ (by omega) (by omega)⟩)
  have s4 := tOddU s3 (by omega) (by omega) (Or.inr (Or.inr (by simp)))
    (hfP _ (by omega) (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, by omega, by omega, hfA _ (by omega) (by omega)⟩)
  refine SE_congr _ s4 ?_
  intro a b; simp only; constructor
  · rintro (h | h | h | h | h) <;> first | (right; omega) | (left; exact h)
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · omega

theorem climbN {L0 P} (i : ℕ) : ∀ (n : ℕ) (A : Square → Prop), SE L0 (1, 4 * i + 3) P A →
    (∀ y, y ≤ 4 * (i + n) + 3 → y % 4 = 3 → A (0, y)) → A (1, 4 * i + 2) →
    (∀ y, 4 * i + 4 ≤ y → y ≤ 4 * (i + n) + 3 → ¬ P (1, y)) →
    (∀ y, 4 * i + 4 ≤ y → y ≤ 4 * (i + n) + 3 → ¬ A (1, y)) →
    SE L0 (1, 4 * (i + n) + 3) P
      (fun t => A t ∨ (t.1 = 1 ∧ 4 * i + 3 ≤ t.2 ∧ t.2 ≤ 4 * (i + n) + 2))
  | 0, A, hS, _, _, _, _ => SE_congr _ hS (by intro a b; exact ⟨Or.inl, fun h => h.elim id (fun h => by simp at h; try omega)⟩)
  | n + 1, A, hS, h0, h2, hfP, hfA => by
    have s1 := climb1 i hS (h0 _ (by omega) (by omega)) h2
      (fun y hy1 hy2 => hfP y hy1 (by omega)) (fun y hy1 hy2 => hfA y hy1 (by omega))
    have s2 := climbN (i + 1) n _ (by rw [show 4 * (i + 1) + 3 = 4 * i + 7 by ring]; exact s1)
      (fun y hy hy3 => Or.inl (h0 y (by omega) hy3)) (by exact Or.inr ⟨rfl, by omega, by omega⟩)
      (fun y hy1 hy2 => hfP y (by omega) (by omega))
      (by intro y hy1 hy2; simp only [not_or, not_and]; exact ⟨hfA y (by omega) (by omega), by omega⟩)
    rw [show 4 * (i + (n + 1)) + 3 = 4 * (i + 1 + n) + 3 by ring]
    refine SE_congr _ s2 ?_
    intro a b; simp only; constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · right; omega
      · right; omega
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hb : b ≤ 4 * i + 6
        · left; right; omega
        · right; omega

/-- core: down column 0 from (0,4m+4), across the bottom, up column 1 to (1,4m+3). -/
theorem core {L0} (m : ℕ) (P : Square → Prop) (hS : SE L0 (0, 4 * m + 4) P (fun _ => False))
    (hP : ∀ a b, P (a, b) → 4 * m + 4 ≤ b) :
    SE L0 (1, 4 * m + 3) P
      (fun t => (t.1 = 0 ∧ t.2 ≤ 4 * m + 4) ∨ (t.1 = 2 ∧ t.2 = 0) ∨ (t.1 = 1 ∧ t.2 ≤ 4 * m + 2)) := by
  have d := colDownN 0 (m + 1) _ (by rw [show 4 * (0 + (m + 1)) = 4 * m + 4 by ring]; exact hS) (fun y hy h => by have := hP _ _ h; omega)
    (by simp)
  simp only [Nat.mul_zero, Nat.zero_add] at d
  have b1 := tOddR d (by omega) (by omega) (by omega) (Or.inr (Or.inr (by simp; omega)))
    (fun h => by have := hP _ _ h; omega) (by simp)
  have b2 := tE2L 1 rfl b1 (by omega) (fun h => by have := hP _ _ h; omega) (by simp)
  have b3 := tOddU b2 (by omega) (by omega) (by omega) (fun h => by have := hP _ _ h; omega) (by simp)
  have b4 := tE3D 1 rfl b3 (by omega) (fun h => by have := hP _ _ h; omega) (by simp)
  have b5 := tOddU b4 (by omega) (by omega) (by omega) (fun h => by have := hP _ _ h; omega) (by simp)
  have c := climbN 0 m _ b5 (by intro y hy _; simp; omega) (by simp)
    (fun y hy1 hy2 h => by have := hP _ _ h; omega) (by intro y hy1 hy2; simp; omega)
  simp only [Nat.mul_zero, Nat.zero_add] at c
  refine SE_congr _ c ?_
  intro a b; simp only; constructor
  · intro h; simp only [false_or] at h; omega
  · intro h; omega

/-- One period of the column-2 descent, from (2,4i+5) to (2,4i+1). -/
theorem col2Down1 {L0 P A} (i : ℕ) (hS : SE L0 (2, 4 * i + 5) P A)
    (h05 : A (0, 4 * i + 5)) (h02 : A (0, 4 * i + 2)) (h01 : A (0, 4 * i + 1)) (h10 : A (1, 4 * i))
    (hfP : ∀ y, 4 * i ≤ y → y ≤ 4 * i + 3 → ¬ P (2, y))
    (hfA : ∀ y, 4 * i ≤ y → y ≤ 4 * i + 3 → ¬ A (2, y)) :
    SE L0 (2, 4 * i + 1) P (fun t => A t ∨ (t.1 = 2 ∧ (t.2 = 4 * i ∨ t.2 = 4 * i + 2 ∨
      t.2 = 4 * i + 3 ∨ t.2 = 4 * i + 5))) := by
  have s1 := tOddD (4 * i + 3) rfl hS (by omega) (Or.inr (Or.inr h05)) (hfP _ (by omega) (by omega))
    (hfA _ (by omega) (by omega))
  have s2 := tE3D (4 * i + 2) rfl s1 (by omega) (hfP _ (by omega) (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, hfA _ (by omega) (by omega)⟩)
  have s3 := tOddD (4 * i) rfl s2 (by omega) (Or.inr (Or.inr (Or.inr (Or.inr h02))))
    (hfP _ (by omega) (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, by omega, hfA _ (by omega) (by omega)⟩)
  have s4 := tE2U s3 (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h10)))))
    (hfP _ (by omega) (by omega))
    (by simp only [not_or, not_and]; exact ⟨by omega, by omega, by omega, hfA _ (by omega) (by omega)⟩)
  refine SE_congr _ s4 ?_
  intro a b; simp only; constructor
  · rintro (h | h | h | h | h) <;> first | (right; omega) | (left; exact h)
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · omega

theorem col2DownN {L0 P} (i : ℕ) : ∀ (n : ℕ) (A : Square → Prop), SE L0 (2, 4 * (i + n) + 5) P A →
    (∀ y, y ≤ 4 * (i + n) + 5 → A (0, y)) → (∀ y, y ≤ 4 * (i + n) → A (1, y)) →
    (∀ y, 4 * i + 4 ≤ y → y ≤ 4 * (i + n) + 3 → ¬ P (2, y)) →
    (∀ y, 4 * i + 4 ≤ y → y ≤ 4 * (i + n) + 3 → ¬ A (2, y)) →
    SE L0 (2, 4 * i + 5) P (fun t => A t ∨ (t.1 = 2 ∧ 4 * i + 4 ≤ t.2 ∧ t.2 ≤ 4 * (i + n) + 5 ∧
      t.2 ≠ 4 * i + 5 ∧ t.2 ≠ 4 * (i + n) + 4))
  | 0, A, hS, _, _, _, _ =>
    SE_congr _ hS (by intro a b; exact ⟨Or.inl, fun h => h.elim id (fun h => by simp at h; try omega)⟩)
  | n + 1, A, hS, h0, h1, hfP, hfA => by
    have s1 := col2Down1 (i + n + 1) (by rw [show 4 * (i + n + 1) + 5 = 4 * (i + (n + 1)) + 5 by ring]; exact hS)
      (h0 _ (by omega)) (h0 _ (by omega)) (h0 _ (by omega)) (h1 _ (by omega))
      (fun y hy1 hy2 => hfP y (by omega) (by omega)) (fun y hy1 hy2 => hfA y (by omega) (by omega))
    have s2 := col2DownN i n _ (by rw [show 4 * (i + n) + 5 = 4 * (i + n + 1) + 1 by ring]; exact s1)
      (fun y hy => Or.inl (h0 y (by omega))) (fun y hy => Or.inl (h1 y (by omega)))
      (fun y hy1 hy2 => hfP y (by omega) (by omega))
      (by intro y hy1 hy2; simp only [not_or, not_and]; exact ⟨hfA y (by omega) (by omega), by omega⟩)
    refine SE_congr _ s2 ?_
    intro a b; simp only; constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · right; omega
      · right; omega
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hb : b ≤ 4 * (i + n) + 5 ∧ b ≠ 4 * (i + n) + 4
        · right; omega
        · left; right; omega

theorem SE_merge {L0 h P A} (hS : SE L0 h P A) : SE L0 h (fun t => P t ∨ A t) (fun _ => False) := by
  obtain ⟨j, hj⟩ := hS; exact ⟨j, St_congr _ hj (by intro t; simp)⟩

theorem SE_shift {L0 h} {P B A : Square → Prop} (hS : SE L0 h (fun t => P t ∨ B t) A) : SE L0 h P (fun t => B t ∨ A t) := by
  obtain ⟨j, hj⟩ := hS; exact ⟨j, St_congr _ hj (by intro t; simp only [or_assoc])⟩

theorem Fin'_mono {L0 Q Q'} (h : Fin' L0 Q) (hQ : ∀ t, Q t → Q' t) : Fin' L0 Q' := by
  obtain ⟨T, M, h1, h2, h3⟩ := h; exact ⟨T, M, h1, h2, fun t ht => hQ t (h3 t ht)⟩

/-- column-1 family body: from (1, 4m+11) with old history P above. -/
theorem bodyF1 {L0} (m : ℕ) (P : Square → Prop) (hS : SE L0 (1, 4 * m + 11) P (fun _ => False))
    (hP : ∀ a b, P (a, b) → a ≤ 1 ∧ 4 * m + 12 ≤ b) :
    Fin' L0 (fun t => P t ∨ t.1 ≤ 1 ∨ t.1 + t.2 ≤ 4 * m + 12) := by
  have a1 := tE2L (0) rfl hS (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear hS
  have a2 := tOddD (4*m+9) rfl a1 (by omega) (Or.inl (by omega)) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear a1
  have a3 := tE3D (4*m+8) rfl a2 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear a2
  have c0 := core (m + 1) _ (by rw [show 4 * (m + 1) + 4 = 4 * m + 8 by ring]; exact SE_merge a3)
    (fun a b h => by
      rcases h with h | h
      · have := hP _ _ h; omega
      · simp only [false_or, or_false] at h; omega)
  have c1 := SE_shift c0
  have b1 := tE2U c1 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear c1
  have b2 := tOddU b1 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b1
  have b3 := tE3D (4*m+9) rfl b2 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b2
  have b4 := tOddR b3 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b3
  have b5 := tE2L (2) rfl b4 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b4
  have d1 := col2DownN 0 (m + 1) _ (by rw [show 4 * (0 + (m + 1)) + 5 = 4 * m + 9 by ring]; exact b5)
    (fun y hy => by (try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)
    (fun y hy => by (try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)
    (fun y hy1 hy2 h => by have := hP _ _ h; omega)
    (fun y hy1 hy2 => by (try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)
  have e1 := tOddD (3) rfl d1 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear d1
  have e2 := tE3D (2) rfl e1 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e1
  have e3 := tOddR e2 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e2
  have e4 := tE2L (3) rfl e3 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e3
  have e5 := tOddD (0) rfl e4 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e4
  have e6 := tE3R e5 (by omega) (Or.inl (by omega)) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e5
  have e7 := tOddR e6 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (Or.inl (by omega)) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e6
  have e8 := tE2L (5) rfl e7 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e7
  have e9 := tOddU e8 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (Or.inl (by omega)) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e8
  have e10 := tE3D (1) rfl e9 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e9
  have e11 := tOddL (3) rfl e10 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e10
  have e12 := tE2L (2) rfl e11 (by omega) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e11
  have e13 := tOddR e12 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (Or.inl (by omega)) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))) (fun h => by have := hP _ _ h; omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear e12
  have e14 := tE3Stop e13 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))
  clear e13
  refine Fin'_mono e14 ?_
  rintro ⟨a, b⟩ h
  rcases h with h | h | h
  · right; simp only [Prod.mk.injEq] at h; omega
  · left; exact h
  · right; (try simp only [false_or, or_false, true_and, and_true] at h); omega


theorem famA (m : ℕ) : Fin' [(0, 4 * m + 4)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 2) := by
  have hS0 : SE [(0, 4 * m + 4)] (0, 4 * m + 4) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩

  have c0 := core m _ (SE_merge hS0) (fun a b h => by
    simp only [false_or, or_false, true_and, and_true] at h; try omega)
  have c1 := SE_shift c0
  have b1 := tE2U c1 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear c1
  have b2 := tOddU b1 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b1
  have b3 := tE3D (4*m+5) rfl b2 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b2
  have b4 := tOddU b3 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b3
  have b5 := tE2L (0) rfl b4 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b4
  have b6 := tOddD (4*m+5) rfl b5 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b5
  have b7 := tE3Stop b6 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))
  clear b6
  refine Fin'_mono b7 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  omega


theorem famB (m : ℕ) : Fin' [(0, 4 * m + 5)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 2) := by
  have hS0 : SE [(0, 4 * m + 5)] (0, 4 * m + 5) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE3D (4*m+4) rfl hS0 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear hS0
  have c0 := core m _ (SE_merge a1) (fun a b h => by
    simp only [false_or, or_false, true_and, and_true] at h; try omega)
  have c1 := SE_shift c0
  have b1 := tE2U c1 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear c1
  have b2 := tOddU b1 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b1
  have b3 := tE3D (4*m+5) rfl b2 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b2
  have b4 := tOddU b3 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b3
  have b5 := tE2L (0) rfl b4 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b4
  have b6 := tOddU b5 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b5
  have b7 := tE3D (4*m+8) rfl b6 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b6
  have b8 := tOddD (4*m+6) rfl b7 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b7
  have b9 := tE2Stop b8 (by omega) (Or.inl (by omega)) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))
  clear b8
  refine Fin'_mono b9 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  omega


theorem famC (m : ℕ) : Fin' [(0, 4 * m + 6)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 2) := by
  have hS0 : SE [(0, 4 * m + 6)] (0, 4 * m + 6) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE2U hS0 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear hS0
  have a2 := tOddD (4*m+5) rfl a1 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear a1
  have a3 := tE3D (4*m+4) rfl a2 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear a2
  have c0 := core m _ (SE_merge a3) (fun a b h => by
    simp only [false_or, or_false, true_and, and_true] at h; try omega)
  have c1 := SE_shift c0
  have b1 := tE2U c1 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear c1
  have b2 := tOddU b1 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b1
  have b3 := tE3D (4*m+5) rfl b2 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b2
  have b4 := tOddU b3 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b3
  have b5 := tE2U b4 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b4
  have b6 := tOddU b5 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b5
  have b7 := tE3D (4*m+9) rfl b6 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b6
  have b8 := tOddU b7 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b7
  have b9 := tE2L (0) rfl b8 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b8
  have b10 := tOddD (4*m+9) rfl b9 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b9
  have b11 := tE3D (4*m+8) rfl b10 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b10
  have b12 := tOddU b11 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b11
  have b13 := tE2Stop b12 (by omega) (Or.inl (by omega)) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))
  clear b12
  refine Fin'_mono b13 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  omega


theorem famD (m : ℕ) : Fin' [(0, 4 * m + 7)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 2) := by
  have hS0 : SE [(0, 4 * m + 7)] (0, 4 * m + 7) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (4*m+5) rfl hS0 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear hS0
  have a2 := tE3D (4*m+4) rfl a1 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear a1
  have c0 := core m _ (SE_merge a2) (fun a b h => by
    simp only [false_or, or_false, true_and, and_true] at h; try omega)
  have c1 := SE_shift c0
  have b1 := tE2U c1 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear c1
  have b2 := tOddU b1 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b1
  have b3 := tE3D (4*m+5) rfl b2 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b2
  have b4 := tOddU b3 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b3
  have b5 := tE2U b4 (by omega) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b4
  have b6 := tOddU b5 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b5
  have b7 := tE3D (4*m+9) rfl b6 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b6
  have b8 := tOddU b7 (by omega) (Or.inl (by omega)) (Or.inr (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b7
  have b9 := tE2L (0) rfl b8 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b8
  have b10 := tOddD (4*m+9) rfl b9 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b9
  have b11 := tE3D (4*m+8) rfl b10 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b10
  have b12 := tOddD (4*m+6) rfl b11 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear b11
  have b13 := tE2Stop b12 (by omega) (Or.inl (by omega)) (Or.inr (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)))
  clear b12
  refine Fin'_mono b13 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  omega


theorem famG11 (m : ℕ) : Fin' [(1, 4 * m + 11)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 4 * m + 12) := by
  have hS0 : SE [(1, 4 * m + 11)] (1, 4 * m + 11) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩

  have h := bodyF1 m _ (SE_merge hS0) (fun a b h => by
    simp only [false_or, or_false, true_and, and_true] at h; try omega)
  refine Fin'_mono h ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  omega


theorem famG16 (m : ℕ) : Fin' [(1, 4 * m + 16)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 4 * m + 12) := by
  have hS0 : SE [(1, 4 * m + 16)] (1, 4 * m + 16) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (4*m+14) rfl hS0 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear hS0
  have a2 := tE3D (4*m+13) rfl a1 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear a1
  have a3 := tOddD (4*m+11) rfl a2 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear a2
  have h := bodyF1 m _ (SE_merge a3) (fun a b h => by
    simp only [false_or, or_false, true_and, and_true] at h; try omega)
  refine Fin'_mono h ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  omega


theorem famG13 (m : ℕ) : Fin' [(1, 4 * m + 13)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 4 * m + 12) := by
  have hS0 : SE [(1, 4 * m + 13)] (1, 4 * m + 13) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (4*m+11) rfl hS0 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear hS0
  have h := bodyF1 m _ (SE_merge a1) (fun a b h => by
    simp only [false_or, or_false, true_and, and_true] at h; try omega)
  refine Fin'_mono h ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  omega


theorem famG14 (m : ℕ) : Fin' [(1, 4 * m + 14)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 4 * m + 12) := by
  have hS0 : SE [(1, 4 * m + 14)] (1, 4 * m + 14) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE3D (4*m+13) rfl hS0 (by omega) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear hS0
  have a2 := tOddD (4*m+11) rfl a1 (by omega) (Or.inl (by omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega)) (by first | (simp; done) | ((try simp only [false_or, or_false, true_and, and_true, not_false_eq_true, true_or, or_true, not_true_eq_false, and_false, false_and]); try omega))
  clear a1
  have h := bodyF1 m _ (SE_merge a2) (fun a b h => by
    simp only [false_or, or_false, true_and, and_true] at h; try omega)
  refine Fin'_mono h ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  omega


def Allowed (s t : Square) : Prop :=
  t.1 + t.2 ≤ s.1 + s.2 ∨ t.1 < s.1 ∨ t.1 ≤ 1 ∨ (s.2 = 0 ∧ s.1 % 4 = 3 ∧ t.1 = s.1 + 1 ∧ t.2 = 0)

def Done (s : Square) : Prop := Fin' [s] (fun t => t = s ∨ Allowed s t)

def chainSq (s : Square) : Prop :=
  1 ≤ s.2 ∧ (s.1 + 5 = 5 * s.2 ∨ s.1 + 3 = 5 * s.2 ∨ s.1 + 2 = 5 * s.2 ∨ s.1 = 5 * s.2)

theorem walkFrom_one (s : Square) : walkFrom [s] 1 = advance [s] := rfl

theorem reduceDone (s b : Square) (k : ℕ) (E : List Square) (hb : walkFrom [s] k = some (b :: E))
    (hD : Done b) (hE : ∀ t ∈ E, ¬ (t = b ∨ Allowed b t)) (hEs : ∀ t ∈ E, t = s ∨ Allowed s t)
    (hmono : ∀ t, (t = b ∨ Allowed b t) → t = s ∨ Allowed s t) : Done s := by
  obtain ⟨T, M, h1, h2, h3⟩ := hD
  have hM : ∀ t ∈ M, t ∉ E := fun t ht htE => hE t htE (h3 t ht)
  have hw := walkFrom_ext b E T M h1 hM
  refine ⟨k + T, M ++ E, ?_, ?_, ?_⟩
  · rw [walkFrom_add, hb]; exact hw
  · match M, h2, h1 with
    | h :: v, h2, _ => simpa using advance_ext_none h v E h2
    | [], _, h1 => exact absurd rfl (walkFrom_ne_nil b T [] h1)
  · intro t ht; rcases List.mem_append.1 ht with ht | ht
    · exact hmono t (h3 t ht)
    · exact hEs t ht

theorem fin_done (s : Square) (Q : Square → Prop) (h : Fin' [s] Q) (hQ : ∀ t, Q t → Allowed s t) :
    Done s := Fin'_mono h (fun t ht => Or.inr (hQ t ht))

def chk (s : Square) (T : ℕ) : Bool :=
  match walkFrom [s] T with
  | some M => (advance M).isNone && M.all (fun t => decide (t.1 ≤ 1) || decide (t.1 + t.2 ≤ s.1 + s.2))
  | none => false

theorem chk_done (s : Square) (T : ℕ) (h : chk s T = true) : Done s := by
  unfold chk at h
  cases hw : walkFrom [s] T with
  | none => rw [hw] at h; simp at h
  | some M =>
    rw [hw] at h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    refine ⟨T, M, hw, h.1, fun t ht => Or.inr ?_⟩
    rcases h.2 t ht with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inl h'

theorem small_0_2 : Done (0, 2) := by
  have hS0 : SE [(0, 2)] (0, 2) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE2U hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tOddD (1) rfl a1 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tE3D (0) rfl a2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tOddR a3 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tE2L (1) rfl a4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tOddU a5 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tE3D (1) rfl a6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tOddU a7 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a7
  have a9 := tE2U a8 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a8
  have a10 := tOddU a9 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a9
  have a11 := tE3D (5) rfl a10 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a10
  have a12 := tOddU a11 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a11
  have a13 := tE2L (0) rfl a12 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a12
  have a14 := tOddD (5) rfl a13 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a13
  have a15 := tE3D (4) rfl a14 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a14
  have a16 := tOddU a15 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a15
  have a17 := tE2Stop a16 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a16
  refine Fin'_mono a17 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_0_3 : Done (0, 3) := by
  have hS0 : SE [(0, 3)] (0, 3) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (1) rfl hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE3D (0) rfl a1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddU a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE2Stop a3 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a3
  refine Fin'_mono a4 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_0 : Done (1, 0) := by
  have hS0 : SE [(1, 0)] (1, 0) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddU hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE3D (1) rfl a1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddU a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE2L (0) rfl a3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tOddD (1) rfl a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tE3D (0) rfl a5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tOddU a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tE2Stop a7 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a7
  refine Fin'_mono a8 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_1 : Done (1, 1) := by
  have hS0 : SE [(1, 1)] (1, 1) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddU hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE2L (0) rfl a1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddD (1) rfl a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE3D (0) rfl a3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tOddU a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tE2Stop a5 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a5
  refine Fin'_mono a6 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_2 : Done (1, 2) := by
  have hS0 : SE [(1, 2)] (1, 2) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE3D (1) rfl hS0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tOddU a1 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tE2L (0) rfl a2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tOddD (1) rfl a3 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tE3D (0) rfl a4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tOddU a5 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tE2Stop a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a6
  refine Fin'_mono a7 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_3 : Done (1, 3) := by
  have hS0 : SE [(1, 3)] (1, 3) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE2L (0) rfl hS0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tOddD (1) rfl a1 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tE3D (0) rfl a2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tOddU a3 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tE2Stop a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a4
  refine Fin'_mono a5 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_4 : Done (1, 4) := by
  have hS0 : SE [(1, 4)] (1, 4) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (2) rfl hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE3D (1) rfl a1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddU a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE2L (0) rfl a3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tOddD (1) rfl a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tE3D (0) rfl a5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tOddU a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tE2Stop a7 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a7
  refine Fin'_mono a8 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_5 : Done (1, 5) := by
  have hS0 : SE [(1, 5)] (1, 5) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (3) rfl hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE2L (0) rfl a1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddD (1) rfl a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE3D (0) rfl a3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tOddU a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tE2Stop a5 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a5
  refine Fin'_mono a6 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_6 : Done (1, 6) := by
  have hS0 : SE [(1, 6)] (1, 6) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE3D (5) rfl hS0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tOddD (3) rfl a1 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tE2L (0) rfl a2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tOddD (1) rfl a3 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tE3D (0) rfl a4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tOddU a5 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tE2Stop a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a6
  refine Fin'_mono a7 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_7 : Done (1, 7) := by
  have hS0 : SE [(1, 7)] (1, 7) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE2L (0) rfl hS0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tOddD (5) rfl a1 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tE3D (4) rfl a2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tOddD (2) rfl a3 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tE2U a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tOddD (1) rfl a5 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tE3D (0) rfl a6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tOddR a7 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a7
  have a9 := tE2L (1) rfl a8 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a8
  have a10 := tOddU a9 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a9
  have a11 := tE3D (1) rfl a10 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a10
  have a12 := tOddU a11 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a11
  have a13 := tE2U a12 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a12
  have a14 := tOddU a13 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a13
  have a15 := tE3D (5) rfl a14 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a14
  have a16 := tOddR a15 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a15
  have a17 := tE2L (2) rfl a16 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a16
  have a18 := tOddD (3) rfl a17 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a17
  have a19 := tE3D (2) rfl a18 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a18
  have a20 := tOddU a19 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a19
  have a21 := tE2Stop a20 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl))
  clear a20
  refine Fin'_mono a21 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_8 : Done (1, 8) := by
  have hS0 : SE [(1, 8)] (1, 8) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (6) rfl hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE3D (5) rfl a1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddD (3) rfl a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE2L (0) rfl a3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tOddD (1) rfl a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tE3D (0) rfl a5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tOddU a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tE2Stop a7 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl))
  clear a7
  refine Fin'_mono a8 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_9 : Done (1, 9) := by
  have hS0 : SE [(1, 9)] (1, 9) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (7) rfl hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE2L (0) rfl a1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddD (5) rfl a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE3D (4) rfl a3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tOddD (2) rfl a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tE2U a5 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tOddD (1) rfl a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tE3D (0) rfl a7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a7
  have a9 := tOddR a8 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a8
  have a10 := tE2L (1) rfl a9 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a9
  have a11 := tOddU a10 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a10
  have a12 := tE3D (1) rfl a11 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a11
  have a13 := tOddU a12 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a12
  have a14 := tE2U a13 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a13
  have a15 := tOddU a14 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a14
  have a16 := tE3D (5) rfl a15 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a15
  have a17 := tOddR a16 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a16
  have a18 := tE2L (2) rfl a17 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a17
  have a19 := tOddD (3) rfl a18 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a18
  have a20 := tE3D (2) rfl a19 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a19
  have a21 := tOddU a20 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a20
  have a22 := tE2Stop a21 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl))
  clear a21
  refine Fin'_mono a22 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_10 : Done (1, 10) := by
  have hS0 : SE [(1, 10)] (1, 10) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tE3D (9) rfl hS0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tOddD (7) rfl a1 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tE2L (0) rfl a2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tOddD (5) rfl a3 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tE3D (4) rfl a4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tOddD (2) rfl a5 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tE2U a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tOddD (1) rfl a7 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a7
  have a9 := tE3D (0) rfl a8 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a8
  have a10 := tOddR a9 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a9
  have a11 := tE2L (1) rfl a10 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a10
  have a12 := tOddU a11 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a11
  have a13 := tE3D (1) rfl a12 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a12
  have a14 := tOddU a13 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a13
  have a15 := tE2U a14 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a14
  have a16 := tOddU a15 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a15
  have a17 := tE3D (5) rfl a16 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a16
  have a18 := tOddR a17 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a17
  have a19 := tE2L (2) rfl a18 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a18
  have a20 := tOddD (3) rfl a19 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a19
  have a21 := tE3D (2) rfl a20 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a20
  have a22 := tOddU a21 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a21
  have a23 := tE2Stop a22 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl))
  clear a22
  refine Fin'_mono a23 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem small_1_12 : Done (1, 12) := by
  have hS0 : SE [(1, 12)] (1, 12) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddD (10) rfl hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE3D (9) rfl a1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddD (7) rfl a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE2L (0) rfl a3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tOddD (5) rfl a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tE3D (4) rfl a5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tOddD (2) rfl a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tE2U a7 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a7
  have a9 := tOddD (1) rfl a8 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a8
  have a10 := tE3D (0) rfl a9 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a9
  have a11 := tOddR a10 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a10
  have a12 := tE2L (1) rfl a11 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a11
  have a13 := tOddU a12 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a12
  have a14 := tE3D (1) rfl a13 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a13
  have a15 := tOddU a14 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a14
  have a16 := tE2U a15 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a15
  have a17 := tOddU a16 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a16
  have a18 := tE3D (5) rfl a17 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a17
  have a19 := tOddR a18 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a18
  have a20 := tE2L (2) rfl a19 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a19
  have a21 := tOddD (3) rfl a20 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a20
  have a22 := tE3D (2) rfl a21 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a21
  have a23 := tOddU a22 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a22
  have a24 := tE2Stop a23 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl))
  clear a23
  refine Fin'_mono a24 ?_
  rintro ⟨a, b⟩ h
  simp only [false_or, or_false, true_and, and_true, Prod.mk.injEq] at h
  right; unfold Allowed; simp only; omega

theorem fin00 : Fin' [(0, 0)] (fun _ => True) := by
  have hS0 : SE [(0, 0)] (0, 0) (fun _ => False) (fun _ => False) := ⟨0, St_congr _ (St_start _) (by simp)⟩
  have a1 := tOddU hS0 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear hS0
  have a2 := tE2U a1 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a1
  have a3 := tOddD (1) rfl a2 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a2
  have a4 := tE3R a3 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a3
  have a5 := tOddU a4 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a4
  have a6 := tE2U a5 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a5
  have a7 := tOddD (2) rfl a6 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a6
  have a8 := tE3R a7 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a7
  have a9 := tOddD (0) rfl a8 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a8
  have a10 := tE2L (1) rfl a9 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a9
  have a11 := tOddR a10 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (Or.inl (of_decide_eq_true rfl)) (Or.inr (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a10
  have a12 := tE3R a11 (of_decide_eq_true rfl) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a11
  have a13 := tOddU a12 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a12
  have a14 := tE2L (3) rfl a13 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a13
  have a15 := tOddU a14 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a14
  have a16 := tE3D (3) rfl a15 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a15
  have a17 := tOddD (1) rfl a16 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a16
  have a18 := tE2L (2) rfl a17 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a17
  have a19 := tOddU a18 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inl (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  clear a18
  have a20 := tE3Stop a19 (of_decide_eq_true rfl) (Or.inr (Or.inr (of_decide_eq_true rfl))) (Or.inr (of_decide_eq_true rfl))
  clear a19
  exact Fin'_mono a20 (fun _ _ => trivial)


theorem layer1_0 (y : ℕ) (h0 : y ≠ 0) (h1 : y ≠ 1) : Done (0, y) := by
  rcases (show y = 2 ∨ y = 3 ∨ 4 ≤ y by omega) with rfl | rfl | hy
  · exact small_0_2
  · exact small_0_3
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ y = 4 * m + 4 + r := ⟨(y - 4) / 4, (y - 4) % 4, by omega, by omega⟩
  have key : Fin' [(0, 4 * m + 4 + r)] (fun t => t.1 ≤ 1 ∨ t.1 + t.2 ≤ 2) := by
    obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    · rw [show 4 * m + 4 + 0 = 4 * m + 4 by omega]; exact famA m
    · rw [show 4 * m + 4 + 1 = 4 * m + 5 by omega]; exact famB m
    · rw [show 4 * m + 4 + 2 = 4 * m + 6 by omega]; exact famC m
    · rw [show 4 * m + 4 + 3 = 4 * m + 7 by omega]; exact famD m
  exact fin_done _ _ key (fun t ht => by unfold Allowed; simp only; omega)

theorem layer1_1 (y : ℕ) : Done (1, y) := by
  rcases (show y ≤ 10 ∨ y = 12 ∨ 11 ≤ y ∧ y ≠ 12 by omega) with hy | rfl | hy
  · interval_cases y
    · exact small_1_0
    · exact small_1_1
    · exact small_1_2
    · exact small_1_3
    · exact small_1_4
    · exact small_1_5
    · exact small_1_6
    · exact small_1_7
    · exact small_1_8
    · exact small_1_9
    · exact small_1_10
  · exact small_1_12
  obtain ⟨m, r, hr, hmr⟩ : ∃ m r, r < 4 ∧ y = 4 * m + 11 + r := ⟨(y - 11) / 4, (y - 11) % 4, by omega, by omega⟩
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · rw [show y = 4 * m + 11 by omega]; exact fin_done _ _ (famG11 m) (fun t ht => by unfold Allowed; simp only; omega)
  · obtain ⟨m', rfl⟩ : ∃ m', y = 4 * m' + 16 := ⟨m - 1, by omega⟩
    exact fin_done _ _ (famG16 m') (fun t ht => by unfold Allowed; simp only; omega)
  · obtain ⟨m', rfl⟩ : ∃ m', y = 4 * m' + 13 := ⟨m, by omega⟩
    exact fin_done _ _ (famG13 m') (fun t ht => by unfold Allowed; simp only; omega)
  · obtain ⟨m', rfl⟩ : ∃ m', y = 4 * m' + 14 := ⟨m, by omega⟩
    exact fin_done _ _ (famG14 m') (fun t ht => by unfold Allowed; simp only; omega)

theorem hmono_gen (s b : Square) (h1 : b.1 + b.2 < s.1 + s.2) (h2 : b.1 ≤ s.1)
    (h3 : b.2 = 0 → b.1 % 4 = 3 → b.1 + 1 + 0 ≤ s.1 + s.2) :
    ∀ t, (t = b ∨ Allowed b t) → t = s ∨ Allowed s t := by
  rintro ⟨a, c⟩ h
  obtain ⟨b1, b2⟩ := b; obtain ⟨s1, s2⟩ := s
  unfold Allowed at *; simp only [Prod.mk.injEq] at *; omega

theorem classify : ∀ d (s : Square), s.1 + s.2 = d → s ≠ (0, 0) → Done s ∨ chainSq s := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rintro ⟨x, y⟩ hd hne
  simp only at hd
  rcases (show x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with rfl | rfl | hx
  · by_cases hy : y = 1
    · subst hy; right; unfold chainSq; simp
    · left; exact layer1_0 y (by rintro rfl; exact hne rfl) hy
  · left; exact layer1_1 y
  by_cases hc : chainSq (x, y)
  · exact Or.inr hc
  left
  have hq : (x + 3 * y) % 4 < 2 ∨ (x + 3 * y) % 4 = 2 ∨ (x + 3 * y) % 4 = 3 ∧ 1 ≤ y ∨
      (x + 3 * y) % 4 = 3 ∧ y = 0 := by omega
  rcases hq with hq | hq | ⟨hq, hy⟩ | ⟨hq, rfl⟩
  · have hb : walkFrom [(x, y)] 1 = some [(x - 2, y), (x, y)] := by
      rw [walkFrom_one]; exact oddL x y [] hq hx (by simp)
    rcases ih (x - 2 + y) (by omega) (x - 2, y) rfl (by simp; omega) with hD | hD
    · refine reduceDone _ _ 1 [(x, y)] hb hD ?_ (by simp) (hmono_gen _ _ (by simp; omega) (by simp)
        (by simp; omega))
      simp only [List.mem_singleton, forall_eq]; unfold Allowed; simp only [Prod.mk.injEq]; omega
    · exfalso; unfold chainSq at hc hD; simp only at hc hD; omega
  · have hb : walkFrom [(x, y)] 1 = some [(x - 1, y), (x, y)] := by
      rw [walkFrom_one]; exact e2L x y [] hq (by omega) (by simp)
    rcases ih (x - 1 + y) (by omega) (x - 1, y) rfl (by simp; omega) with hD | hD
    · refine reduceDone _ _ 1 [(x, y)] hb hD ?_ (by simp) (hmono_gen _ _ (by simp; omega) (by simp)
        (by simp; omega))
      simp only [List.mem_singleton, forall_eq]; unfold Allowed; simp only [Prod.mk.injEq]; omega
    · exfalso; unfold chainSq at hc hD; simp only at hc hD; omega
  · have hb : walkFrom [(x, y)] 1 = some [(x, y - 1), (x, y)] := by
      rw [walkFrom_one]; exact e3D x y [] hq hy (by simp)
    rcases ih (x + (y - 1)) (by omega) (x, y - 1) rfl (by simp; omega) with hD | hD
    · refine reduceDone _ _ 1 [(x, y)] hb hD ?_ (by simp) (hmono_gen _ _ (by simp; omega) (by simp)
        (by simp; omega))
      simp only [List.mem_singleton, forall_eq]; unfold Allowed; simp only [Prod.mk.injEq]; omega
    · exfalso; unfold chainSq at hc hD; simp only at hc hD; omega
  · have hq' : x % 4 = 3 := by simpa using hq
    have hb : walkFrom [(x, 0)] 2 = some [(x - 1, 0), (x + 1, 0), (x, 0)] := by
      show (walkFrom [(x, 0)] 1).bind advance = _
      rw [walkFrom_one, e3R x 0 [] hq (Or.inl rfl) (by simp), Option.bind_some]
      have := oddL (x + 1) 0 [(x, 0)] (by omega) (by omega) (by simp; omega)
      rw [this, show x + 1 - 2 = x - 1 by omega]
    rcases ih (x - 1 + 0) (by omega) (x - 1, 0) rfl (by simp; omega) with hD | hD
    · refine reduceDone _ _ 2 [(x + 1, 0), (x, 0)] hb hD ?_ ?_ (hmono_gen _ _ (by simp; omega)
        (by simp) (by simp; omega))
      · simp only [List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq, List.not_mem_nil,
          or_false]
        unfold Allowed; simp only [Prod.mk.injEq]; omega
      · simp only [List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq, List.not_mem_nil,
          or_false]
        unfold Allowed; simp only [Prod.mk.injEq]
        simp [hq']
    · exfalso; unfold chainSq at hD; simp only at hD; omega

theorem walkFrom_sub (L M : List Square) : ∀ k M', walkFrom M k = some M' → ∀ t ∈ M, t ∈ M'
  | 0, M', h => by simp [walkFrom] at h; subst h; exact fun t ht => ht
  | k + 1, M', h => by
    simp only [walkFrom] at h
    cases hk : walkFrom M k with
    | none => rw [hk] at h; simp at h
    | some M0 =>
      rw [hk] at h; simp only [Option.bind_some] at h
      obtain ⟨c, rfl, -⟩ := advance_some _ _ h
      exact fun t ht => List.mem_cons_of_mem _ (walkFrom_sub L M k M0 hk t ht)

/-- climbing column 0 from square 2 = (0,1). -/
theorem climb0 : ∀ n, St [(0, 1)] (4 * n + 2) (0, 4 * n + 2) (fun t => t.1 = 0 ∧ t.2 ≤ 4 * n + 1)
  | 0 => by
    have h1 := sE3D (St_start (0, 1)) (by decide) (by decide) (by simp)
    have h2 := sOddU (x := 0) (y := 0) h1 (by decide) (by decide) (by decide) (by simp)
    exact St_congr _ h2 (by rintro ⟨a, b⟩; simp; omega)
  | n + 1 => by
    have h0 := climb0 n
    have h1 := sE2U h0 (by omega) (by omega) (by simp)
    have h2 := sOddU h1 (by omega) (by omega) (Or.inr (by simp <;> omega)) (by simp <;> omega)
    have h3 := sE3D (x := 0) (y := 4 * n + 5) h2 (by omega) (by omega) (by simp <;> omega)
    have h4 := sOddU (x := 0) (y := 4 * n + 4) h3 (by omega) (by omega) (Or.inr (by simp <;> omega))
      (by simp <;> omega)
    rw [show 4 * (n + 1) + 2 = 4 * n + 2 + 1 + 1 + 1 + 1 by ring]
    rw [show 4 * n + 2 + 1 + 1 + 1 + 1 = 4 * n + 4 + 2 by ring] at h4 ⊢
    refine St_congr _ (by simpa using h4) ?_
    rintro ⟨a, b⟩; simp; omega

theorem climb0_all (j : ℕ) : ∃ M, walkFrom [(0, 1)] j = some M ∧ ∀ t ∈ M, t.1 = 0 := by
  obtain ⟨v, hv, hmem⟩ := climb0 j
  have key := walkFrom_add [(0, 1)] j (4 * j + 2 - j)
  rw [show j + (4 * j + 2 - j) = 4 * j + 2 by omega, hv] at key
  cases hj : walkFrom [(0, 1)] j with
  | none => rw [hj] at key; simp at key
  | some M =>
    refine ⟨M, rfl, fun t ht => ?_⟩
    rw [hj] at key
    have := walkFrom_sub [(0, 1)] M _ _ key.symm t ht
    simp only [List.mem_cons] at this
    rcases this with rfl | h
    · rfl
    · exact ((hmem t).1 h).1

def cx (r : ℕ) : ℕ := if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 3 else 5

def csq (i : ℕ) : Square := (5 * (i / 4) + cx (i % 4), i / 4 + 1)

theorem cx_cases (r : ℕ) (hr : r < 4) : (r = 0 ∧ cx r = 0) ∨ (r = 1 ∧ cx r = 2) ∨ (r = 2 ∧ cx r = 3) ∨
    (r = 3 ∧ cx r = 5) := by
  interval_cases r <;> simp [cx]

theorem csq_cases (i : ℕ) : ∃ m r, i = 4 * m + r ∧ r < 4 ∧ (csq i).2 = m + 1 ∧
    ((r = 0 ∧ (csq i).1 = 5 * m) ∨ (r = 1 ∧ (csq i).1 = 5 * m + 2) ∨ (r = 2 ∧ (csq i).1 = 5 * m + 3) ∨
     (r = 3 ∧ (csq i).1 = 5 * m + 5)) := by
  refine ⟨i / 4, i % 4, by omega, by omega, rfl, ?_⟩
  have := cx_cases (i % 4) (by omega)
  simp only [csq]; omega

theorem csq_inj {i i' : ℕ} (h : csq i = csq i') : i = i' := by
  obtain ⟨m, r, h1, h2, h3, h4⟩ := csq_cases i
  obtain ⟨m', r', h1', h2', h3', h4'⟩ := csq_cases i'
  rw [h] at h3 h4; omega

theorem chainSq_iff (s : Square) : chainSq s ↔ ∃ i, s = csq i := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, y⟩ := s
    simp only at h1 h2
    rcases h2 with h | h | h | h
    · refine ⟨4 * (y - 1), ?_⟩
      obtain ⟨m, r, e1, e2, e3, e4⟩ := csq_cases (4 * (y - 1)); ext <;> simp <;> omega
    · refine ⟨4 * (y - 1) + 1, ?_⟩
      obtain ⟨m, r, e1, e2, e3, e4⟩ := csq_cases (4 * (y - 1) + 1); ext <;> simp <;> omega
    · refine ⟨4 * (y - 1) + 2, ?_⟩
      obtain ⟨m, r, e1, e2, e3, e4⟩ := csq_cases (4 * (y - 1) + 2); ext <;> simp <;> omega
    · refine ⟨4 * (y - 1) + 3, ?_⟩
      obtain ⟨m, r, e1, e2, e3, e4⟩ := csq_cases (4 * (y - 1) + 3); ext <;> simp <;> omega
  · rintro ⟨i, rfl⟩
    obtain ⟨m, r, e1, e2, e3, e4⟩ := csq_cases i
    unfold chainSq; omega

theorem csq_zero : csq 0 = (0, 1) := by decide

theorem csq_eq (i : ℕ) : ∃ m, (i = 4 * m ∧ csq i = (5 * m, m + 1)) ∨ (i = 4 * m + 1 ∧ csq i = (5 * m + 2, m + 1)) ∨
    (i = 4 * m + 2 ∧ csq i = (5 * m + 3, m + 1)) ∨ (i = 4 * m + 3 ∧ csq i = (5 * m + 5, m + 1)) := by
  obtain ⟨m, r, e1, e2, e3, e4⟩ := csq_cases i
  refine ⟨m, ?_⟩
  rcases e4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by omega, Prod.ext h2 e3⟩
  · right; left; exact ⟨by omega, Prod.ext h2 e3⟩
  · right; right; left; exact ⟨by omega, Prod.ext h2 e3⟩
  · right; right; right; exact ⟨by omega, Prod.ext h2 e3⟩

theorem csq_step (i : ℕ) : walkFrom [csq (i + 1)] 1 = some [csq i, csq (i + 1)] := by
  rw [walkFrom_one]
  obtain ⟨m, h | h | h | h⟩ := csq_eq (i + 1) <;> obtain ⟨m', g | g | g | g⟩ := csq_eq i <;>
    rw [h.2, g.2] <;> (try omega)
  · have := e3D (5 * m) (m + 1) [] (by omega) (by omega) (by simp)
    rw [this]; congr 3 <;> omega
  · have := oddL (5 * m + 2) (m + 1) [] (by omega) (by omega) (by simp)
    rw [this]; congr 3 <;> omega
  · have := e2L (5 * m + 3) (m + 1) [] (by omega) (by omega) (by simp)
    rw [this]; congr 3 <;> omega
  · have := oddL (5 * m + 5) (m + 1) [] (by omega) (by omega) (by simp)
    rw [this]; congr 3 <;> omega

theorem csq_x (i : ℕ) (hi : 1 ≤ i) : 2 ≤ (csq i).1 := by
  obtain ⟨m, h | h | h | h⟩ := csq_eq i <;> rw [h.2] <;> simp <;> omega

theorem chain_walk : ∀ i j, ∃ M, walkFrom [csq i] j = some M ∧
    (∀ t ∈ M, t.1 = 0 ∨ ∃ i', i' ≤ i ∧ t = csq i') ∧ (j ≤ i → M.head? = some (csq (i - j)))
  | 0, j => by
    obtain ⟨M, h1, h2⟩ := climb0_all j
    refine ⟨M, by rw [csq_zero]; exact h1, fun t ht => Or.inl (h2 t ht), fun hj => ?_⟩
    have : j = 0 := by omega
    subst this; simp [walkFrom] at h1; subst h1; simp [csq_zero]
  | i + 1, 0 => ⟨[csq (i + 1)], rfl, fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact Or.inr ⟨i + 1, le_rfl, rfl⟩, by simp⟩
  | i + 1, j + 1 => by
    obtain ⟨M, h1, h2, h3⟩ := chain_walk i j
    have hM : ∀ t ∈ M, t ∉ [csq (i + 1)] := by
      intro t ht hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      rcases h2 _ ht with h | ⟨i', hi', he⟩
      · have := csq_x (i + 1) (by omega); omega
      · have := csq_inj he; omega
    have hw := walkFrom_ext (csq i) [csq (i + 1)] j M h1 hM
    refine ⟨M ++ [csq (i + 1)], ?_, ?_, ?_⟩
    · rw [Nat.add_comm j 1, walkFrom_add, csq_step]; exact hw
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · rcases h2 t ht with h | ⟨i', hi', he⟩
        · exact Or.inl h
        · exact Or.inr ⟨i', by omega, he⟩
      · simp only [List.mem_singleton] at ht; exact Or.inr ⟨i + 1, le_rfl, ht⟩
    · intro hj
      have hne := walkFrom_ne_nil _ _ _ h1
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      have := h3 (by omega)
      simp only [List.head?_cons, Option.some.injEq] at this ⊢
      rw [this, show i + 1 - (j + 1) = i - j by omega]; rfl

theorem walk_eq (k : ℕ) : ∀ j, walk k j = walkFrom [square k] j
  | 0 => rfl
  | j + 1 => by simp only [walk, walkFrom, walk_eq k j]

theorem tri_succ (d : ℕ) : (d + 1) * (d + 1 + 1) / 2 = d * (d + 1) / 2 + d + 1 := by
  have h1 : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]; ring

theorem tri_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem tri_ge (d : ℕ) : d ≤ d * (d + 1) / 2 + 1 := by
  induction d with
  | zero => simp
  | succ n ih => rw [tri_succ]; omega

theorem square_label (s : Square) : square (label s) = s := by
  obtain ⟨x, y⟩ := s
  have hT := tri_succ (x + y)
  have hd : Nat.findGreatest (fun d => d * (d + 1) / 2 < label (x, y)) (label (x, y)) = x + y := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨?_, fun _ => ?_, fun k hk _ => ?_⟩
    · have := tri_ge (x + y); unfold label; simp only; omega
    · unfold label; simp only; omega
    · have := tri_mono (show x + y + 1 ≤ k by omega); unfold label; simp only; omega
  unfold square; simp only; rw [hd]; unfold label; simp only; ext <;> simp <;> omega

theorem label_square (k : ℕ) (hk : 1 ≤ k) : label (square k) = k := by
  set d := Nat.findGreatest (fun d => d * (d + 1) / 2 < k) k with hd
  have hP : d * (d + 1) / 2 < k := by
    by_cases h0 : d = 0
    · rw [h0]; simp; omega
    · exact Nat.findGreatest_of_ne_zero (P := fun d => d * (d + 1) / 2 < k) hd.symm h0
  have hQ : k ≤ (d + 1) * (d + 1 + 1) / 2 := by
    by_cases hdk : d + 1 ≤ k
    · have := Nat.findGreatest_is_greatest (P := fun d => d * (d + 1) / 2 < k) (show d < d + 1 by omega) hdk
      simp only [not_lt] at this; exact this
    · have hle : d ≤ k := Nat.findGreatest_le k
      have := tri_ge (d + 1); rw [tri_succ] at this ⊢; omega
  rw [tri_succ] at hQ
  unfold square label; simp only; rw [← hd]
  have e : d - (k - 1 - d * (d + 1) / 2) + (k - 1 - d * (d + 1) / 2) = d := by omega
  rw [Nat.add_comm (k - 1 - d * (d + 1) / 2) (d - (k - 1 - d * (d + 1) / 2)), e]; omega

theorem label_lt (s t : Square) (h : s.1 + s.2 < t.1 + t.2) : label s < label t := by
  obtain ⟨x, y⟩ := s; obtain ⟨x', y'⟩ := t
  simp only at h
  have h1 := tri_succ (x + y)
  have h2 := tri_mono (show x + y + 1 ≤ x' + y' by omega)
  unfold label; simp only; omega

theorem csq_diag (i : ℕ) : (csq i).1 + (csq i).2 < (csq (i + 1)).1 + (csq (i + 1)).2 := by
  obtain ⟨m, h | h | h | h⟩ := csq_eq (i + 1) <;> obtain ⟨m', g | g | g | g⟩ := csq_eq i <;>
    rw [h.2, g.2] <;> simp <;> omega

theorem f_strictMono : StrictMono (fun i => label (csq i)) :=
  strictMono_nat_of_lt_succ fun i => label_lt _ _ (csq_diag i)

theorem stops_one : stops 1 := by
  obtain ⟨T, M, h1, h2, -⟩ := fin00
  refine ⟨T + 1, ?_⟩
  rw [walk_eq, show square 1 = (0, 0) by decide]; simp only [walkFrom, h1, Option.bind_some, h2]

theorem not_stops_iff (k : ℕ) (hk : 1 ≤ k) : ¬ stops k ↔ ∃ i, k = label (csq i) := by
  constructor
  · intro hs
    by_cases h0 : square k = (0, 0)
    · exfalso; apply hs
      have : k = 1 := by rw [← label_square k hk, h0]; rfl
      subst this; exact stops_one
    rcases classify _ (square k) rfl h0 with hD | hc
    · exfalso; apply hs
      obtain ⟨T, M, h1, h2, -⟩ := hD
      refine ⟨T + 1, ?_⟩
      rw [walk_eq]; simp only [walkFrom, h1, Option.bind_some, h2]
    · obtain ⟨i, hi⟩ := (chainSq_iff _).1 hc
      exact ⟨i, by rw [← hi, label_square k hk]⟩
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    rw [walk_eq, square_label] at hj
    obtain ⟨M, hM, -⟩ := chain_walk i j
    rw [hM] at hj; exact absurd hj (by simp)

theorem label_pos (s : Square) : 1 ≤ label s := by unfold label; simp only; omega

theorem nth_eq (i : ℕ) : Nat.nth (fun k => 0 < k ∧ ¬ stops k) i = label (csq i) := by
  set p : ℕ → Prop := fun k => 0 < k ∧ ¬ stops k with hp
  have hmem : ∀ k, p k ↔ ∃ i, k = label (csq i) := by
    intro k; simp only [hp]
    constructor
    · rintro ⟨h1, h2⟩; exact (not_stops_iff k h1).1 h2
    · rintro ⟨i, rfl⟩; exact ⟨label_pos _, (not_stops_iff _ (label_pos _)).2 ⟨i, rfl⟩⟩
  have hinf : (Set.ofPred p).Infinite := by
    apply Set.infinite_of_injective_forall_mem f_strictMono.injective
    intro n; exact (hmem _).2 ⟨n, rfl⟩
  have hS : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred p), n < hf.toFinset.card } :=
    fun n hf => absurd hf hinf
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (fun i => label (csq i)) ?_ ?_ ?_ (hS i)).symm
  · intro k hk
    obtain ⟨j, rfl⟩ := (hmem k).1 hk
    exact ⟨j, hS j, rfl⟩
  · intro n _; exact (hmem _).2 ⟨n, rfl⟩
  · exact f_strictMono.strictMonoOn _

theorem alg_rec (a : ℕ → ℕ)
    (h0 : ∀ m, a (4 * m + 1) = 18 * m * m + 14 * m + 2) (h1 : ∀ m, a (4 * m + 2) = 18 * m * m + 26 * m + 9)
    (h2 : ∀ m, a (4 * m + 3) = 18 * m * m + 32 * m + 14) (h3 : ∀ m, a (4 * m + 4) = 18 * m * m + 44 * m + 27) :
    ∀ n : ℕ, 7 < n → (a n : ℤ) =
      (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) + (a (n - 4) : ℤ) -
        (a (n - 5) : ℤ) - (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  intro n hn
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + 8 + r := ⟨(n - 8) / 4, (n - 8) % 4, by omega, by omega⟩
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · rw [show 4 * m + 8 + 0 - 7 = 4 * (m + 0) + 1 from rfl, h0 (m + 0)]
    rw [show 4 * m + 8 + 0 - 6 = 4 * (m + 0) + 2 from rfl, h1 (m + 0)]
    rw [show 4 * m + 8 + 0 - 5 = 4 * (m + 0) + 3 from rfl, h2 (m + 0)]
    rw [show 4 * m + 8 + 0 - 4 = 4 * (m + 0) + 4 from rfl, h3 (m + 0)]
    rw [show 4 * m + 8 + 0 - 3 = 4 * (m + 1) + 1 from rfl, h0 (m + 1)]
    rw [show 4 * m + 8 + 0 - 2 = 4 * (m + 1) + 2 from rfl, h1 (m + 1)]
    rw [show 4 * m + 8 + 0 - 1 = 4 * (m + 1) + 3 from rfl, h2 (m + 1)]
    rw [show 4 * m + 8 + 0 = 4 * (m + 1) + 4 from rfl, h3 (m + 1)]
    push_cast; ring
  · rw [show 4 * m + 8 + 1 - 7 = 4 * (m + 0) + 2 from rfl, h1 (m + 0)]
    rw [show 4 * m + 8 + 1 - 6 = 4 * (m + 0) + 3 from rfl, h2 (m + 0)]
    rw [show 4 * m + 8 + 1 - 5 = 4 * (m + 0) + 4 from rfl, h3 (m + 0)]
    rw [show 4 * m + 8 + 1 - 4 = 4 * (m + 1) + 1 from rfl, h0 (m + 1)]
    rw [show 4 * m + 8 + 1 - 3 = 4 * (m + 1) + 2 from rfl, h1 (m + 1)]
    rw [show 4 * m + 8 + 1 - 2 = 4 * (m + 1) + 3 from rfl, h2 (m + 1)]
    rw [show 4 * m + 8 + 1 - 1 = 4 * (m + 1) + 4 from rfl, h3 (m + 1)]
    rw [show 4 * m + 8 + 1 = 4 * (m + 2) + 1 from rfl, h0 (m + 2)]
    push_cast; ring
  · rw [show 4 * m + 8 + 2 - 7 = 4 * (m + 0) + 3 from rfl, h2 (m + 0)]
    rw [show 4 * m + 8 + 2 - 6 = 4 * (m + 0) + 4 from rfl, h3 (m + 0)]
    rw [show 4 * m + 8 + 2 - 5 = 4 * (m + 1) + 1 from rfl, h0 (m + 1)]
    rw [show 4 * m + 8 + 2 - 4 = 4 * (m + 1) + 2 from rfl, h1 (m + 1)]
    rw [show 4 * m + 8 + 2 - 3 = 4 * (m + 1) + 3 from rfl, h2 (m + 1)]
    rw [show 4 * m + 8 + 2 - 2 = 4 * (m + 1) + 4 from rfl, h3 (m + 1)]
    rw [show 4 * m + 8 + 2 - 1 = 4 * (m + 2) + 1 from rfl, h0 (m + 2)]
    rw [show 4 * m + 8 + 2 = 4 * (m + 2) + 2 from rfl, h1 (m + 2)]
    push_cast; ring
  · rw [show 4 * m + 8 + 3 - 7 = 4 * (m + 0) + 4 from rfl, h3 (m + 0)]
    rw [show 4 * m + 8 + 3 - 6 = 4 * (m + 1) + 1 from rfl, h0 (m + 1)]
    rw [show 4 * m + 8 + 3 - 5 = 4 * (m + 1) + 2 from rfl, h1 (m + 1)]
    rw [show 4 * m + 8 + 3 - 4 = 4 * (m + 1) + 3 from rfl, h2 (m + 1)]
    rw [show 4 * m + 8 + 3 - 3 = 4 * (m + 1) + 4 from rfl, h3 (m + 1)]
    rw [show 4 * m + 8 + 3 - 2 = 4 * (m + 2) + 1 from rfl, h0 (m + 2)]
    rw [show 4 * m + 8 + 3 - 1 = 4 * (m + 2) + 2 from rfl, h1 (m + 2)]
    rw [show 4 * m + 8 + 3 = 4 * (m + 2) + 3 from rfl, h2 (m + 2)]
    push_cast; ring

theorem pow4 (z : ℂ) (hz : z ^ 4 = 1) (m j : ℕ) : z ^ (4 * m + j) = z ^ j := by
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

theorem alg_closed (a : ℕ → ℕ)
    (h0 : ∀ m, a (4 * m + 1) = 18 * m * m + 14 * m + 2) (h1 : ∀ m, a (4 * m + 2) = 18 * m * m + 26 * m + 9)
    (h2 : ∀ m, a (4 * m + 3) = 18 * m * m + 32 * m + 14) (h3 : ∀ m, a (4 * m + 4) = 18 * m * m + 44 * m + 27) :
    ∀ n : ℕ, 1 ≤ n → (a n : ℂ) = (5 + 7 * (-1 : ℂ) ^ n + (2 - 2 * Complex.I) * (-Complex.I) ^ n +
      (2 + 2 * Complex.I) * Complex.I ^ n + (26 + 6 * (-1 : ℂ) ^ n) * (n : ℂ) + 18 * (n : ℂ) ^ 2) / 16 := by
  intro n hn
  have e1 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  have e2 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have e3 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, e2]; norm_num
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + (r + 1) := ⟨(n - 1) / 4, (n - 1) % 4, by omega, by omega⟩
  rw [pow4 _ e1, pow4 _ e2, pow4 _ e3]
  have i5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, Complex.I_pow_four, one_mul]
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  · rw [h0]; push_cast; ring_nf; (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, i5]); ring_nf
  · rw [h1]; push_cast; ring_nf; (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, i5]); ring_nf
  · rw [h2]; push_cast; ring_nf; (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, i5]); ring_nf
  · rw [h3]; push_cast; ring_nf; (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four, i5]); ring_nf


open PowerSeries in
theorem alg_gf (a : ℕ → ℕ) (ha0 : a 0 = 0)
    (h0 : ∀ m, a (4 * m + 1) = 18 * m * m + 14 * m + 2) (h1 : ∀ m, a (4 * m + 2) = 18 * m * m + 26 * m + 9)
    (h2 : ∀ m, a (4 * m + 3) = 18 * m * m + 32 * m + 14) (h3 : ∀ m, a (4 * m + 4) = 18 * m * m + 44 * m + 27)
    (hrec : ∀ n : ℕ, 7 < n → (a n : ℤ) =
      (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) + (a (n - 4) : ℤ) -
        (a (n - 5) : ℤ) - (a (n - 6) : ℤ) + (a (n - 7) : ℤ)) :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      X * (2 + 7 * X + 3 * X ^ 2 + 6 * X ^ 3 - X ^ 5 + X ^ 6) := by
  set G := PowerSeries.mk (fun n => (a n : ℚ))
  have hD : G * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      G - G * X ^ 1 - G * X ^ 2 + G * X ^ 3 - G * X ^ 4 + G * X ^ 5 + G * X ^ 6 - G * X ^ 7 := by ring
  have hN : (X * (2 + 7 * X + 3 * X ^ 2 + 6 * X ^ 3 - X ^ 5 + X ^ 6) : PowerSeries ℚ) =
      C (2 : ℚ) * X ^ 1 + C (7 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 3 + C (6 : ℚ) * X ^ 4 - C (1 : ℚ) * X ^ 6 +
        C (1 : ℚ) * X ^ 7 := by
    simp only [map_ofNat, map_one]; ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C_mul_X_pow, G, coeff_mk]
  rcases (show n ≤ 7 ∨ 7 < n by omega) with hn | hn
  · interval_cases n
    all_goals
      simp [ha0, show a 1 = 2 from h0 0, show a 2 = 9 from h1 0, show a 3 = 14 from h2 0,
        show a 4 = 27 from h3 0, show a 5 = 34 from h0 1, show a 6 = 53 from h1 1,
        show a 7 = 64 from h2 1]
      try norm_num
  · have := hrec n hn
    have hq : ((a n : ℤ) : ℚ) = (((a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) + (a (n - 4) : ℤ) -
        (a (n - 5) : ℤ) - (a (n - 6) : ℤ) + (a (n - 7) : ℤ) : ℤ) : ℚ) := by rw [this]
    push_cast at hq
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, if_true,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, if_false, coeff_C, show n - 1 ≠ 0 by omega,
      show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 6 ≠ 0 by omega,
      show n - 7 ≠ 0 by omega]
    linarith


theorem lab_eq (x y v : ℕ) (h : (x + y) * (x + y + 1) = 2 * v) : label (x, y) = v + x + 1 := by
  unfold label; simp only; rw [h, Nat.mul_div_cancel_left _ (by norm_num)]

theorem labF0 (m : ℕ) : label (csq (4 * m)) = 18 * m * m + 14 * m + 2 := by
  obtain ⟨m', h | h | h | h⟩ := csq_eq (4 * m) <;> (try omega)
  rw [h.2, show m' = m by omega, lab_eq _ _ (18 * m * m + 9 * m + 1) (by ring)]; ring
theorem labF1 (m : ℕ) : label (csq (4 * m + 1)) = 18 * m * m + 26 * m + 9 := by
  obtain ⟨m', h | h | h | h⟩ := csq_eq (4 * m + 1) <;> (try omega)
  rw [h.2, show m' = m by omega, lab_eq _ _ (18 * m * m + 21 * m + 6) (by ring)]; ring
theorem labF2 (m : ℕ) : label (csq (4 * m + 2)) = 18 * m * m + 32 * m + 14 := by
  obtain ⟨m', h | h | h | h⟩ := csq_eq (4 * m + 2) <;> (try omega)
  rw [h.2, show m' = m by omega, lab_eq _ _ (18 * m * m + 27 * m + 10) (by ring)]; ring
theorem labF3 (m : ℕ) : label (csq (4 * m + 3)) = 18 * m * m + 44 * m + 27 := by
  obtain ⟨m', h | h | h | h⟩ := csq_eq (4 * m + 3) <;> (try omega)
  rw [h.2, show m' = m by omega, lab_eq _ _ (18 * m * m + 39 * m + 21) (by ring)]; ring

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = label (csq (n - 1)) := by
  unfold a; rw [if_neg (by omega)]; exact nth_eq (n - 1)

theorem squareAt_chain (i j : ℕ) (hj : j ≤ i) : squareAt (label (csq i)) j = some (label (csq (i - j))) := by
  unfold squareAt
  rw [walk_eq, square_label]
  obtain ⟨M, hM, -, hh⟩ := chain_walk i j
  rw [hM]; simp only [Option.bind_some]; rw [hh hj]; rfl

end OMA.Aux324275

open OMA.Aux324275 OMA.S_oeis_a324275 in
theorem OMA.solution : type_of% @OMA.S_oeis_a324275.main := by
  have A0 : ∀ m, a (4 * m + 1) = 18 * m * m + 14 * m + 2 := fun m => by
    rw [a_eq _ (by omega), show 4 * m + 1 - 1 = 4 * m by omega, labF0]
  have A1 : ∀ m, a (4 * m + 2) = 18 * m * m + 26 * m + 9 := fun m => by
    rw [a_eq _ (by omega), show 4 * m + 2 - 1 = 4 * m + 1 by omega, labF1]
  have A2 : ∀ m, a (4 * m + 3) = 18 * m * m + 32 * m + 14 := fun m => by
    rw [a_eq _ (by omega), show 4 * m + 3 - 1 = 4 * m + 2 by omega, labF2]
  have A3 : ∀ m, a (4 * m + 4) = 18 * m * m + 44 * m + 27 := fun m => by
    rw [a_eq _ (by omega), show 4 * m + 4 - 1 = 4 * m + 3 by omega, labF3]
  have Aa0 : a 0 = 0 := by unfold a; simp
  have hrec := alg_rec a A0 A1 A2 A3
  refine ⟨?_, alg_gf a Aa0 A0 A1 A2 A3 hrec, ?_, hrec⟩
  · intro k hk
    by_cases hs : stops k
    · exact Or.inl hs
    right
    obtain ⟨i, rfl⟩ := (not_stops_iff k hk).1 hs
    refine ⟨i + 1, by omega, ?_, ?_, ?_⟩
    · rw [a_eq _ (by omega)]; rfl
    · rw [show i + 1 - 1 = i by omega, squareAt_chain i i le_rfl, Nat.sub_self, csq_zero]; rfl
    · intro j hj
      rw [squareAt_chain i j (by omega), a_eq _ (by omega), show i + 1 - j - 1 = i - j by omega]
  · intro n hn
    rw [alg_closed a A0 A1 A2 A3 n hn]
    simp only [closedForm]
