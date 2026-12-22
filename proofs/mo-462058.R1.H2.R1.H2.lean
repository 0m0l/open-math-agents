import OMAReductions.R_mo_462058_R1_H2_R1

-- Step mo-462058.R1.H2.R1.H2: hypothesis H2 of reduction mo-462058.R1.H2.R1
-- Credit: @chenyangsu

namespace OMA.Sol_mo_462058_R1_H2_R1_H2

open OMA.S_mo_462058 (Vertex neighbors walkSums)

/-- Number of walks of length m from v to the corner. -/
def N : ℕ → Vertex → ℤ
  | 0, v => if v = (0,0) then 1 else 0
  | m+1, v => ((neighbors v).map (N m)).sum

/-- First moment of the walk sums for an integer weight h. -/
def T (h : Vertex → ℤ) : ℕ → Vertex → ℤ
  | 0, v => if v = (0,0) then h v else 0
  | m+1, v => ((neighbors v).map (fun w => h v * N m w + T h m w)).sum

/-- Polarized second moment of the walk sums. -/
def B (h k : Vertex → ℤ) : ℕ → Vertex → ℤ
  | 0, v => if v = (0,0) then h v * k v else 0
  | m+1, v => ((neighbors v).map (fun w =>
      h v * k v * N m w + h v * T k m w + k v * T h m w + B h k m w)).sum

theorem lsum_lin (l : List Vertex) (F G : Vertex → ℤ) (a b : ℤ) :
    (l.map (fun w => a * F w + b * G w)).sum = a * (l.map F).sum + b * (l.map G).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; ring

theorem T_lin (h1 h2 : Vertex → ℤ) (a b : ℤ) (m : ℕ) (v : Vertex) :
    T (fun x => a * h1 x + b * h2 x) m v = a * T h1 m v + b * T h2 m v := by
  induction m generalizing v with
  | zero => simp only [T]; split_ifs <;> ring
  | succ m ih =>
    simp only [T, ih]
    rw [← lsum_lin]
    congr 1
    apply List.map_congr_left
    intro w _
    ring

theorem B_lin (h1 h2 k : Vertex → ℤ) (a b : ℤ) (m : ℕ) (v : Vertex) :
    B (fun x => a * h1 x + b * h2 x) k m v = a * B h1 k m v + b * B h2 k m v := by
  induction m generalizing v with
  | zero => simp only [B]; split_ifs <;> ring
  | succ m ih =>
    simp only [B, ih, T_lin]
    rw [← lsum_lin]
    congr 1
    apply List.map_congr_left
    intro w _
    ring

theorem B_symm (h k : Vertex → ℤ) (m : ℕ) (v : Vertex) : B h k m v = B k h m v := by
  induction m generalizing v with
  | zero => simp only [B]; split_ifs <;> ring
  | succ m ih =>
    simp only [B, ih]
    congr 1
    apply List.map_congr_left
    intro w _
    ring

theorem nb_swap_sum (F : Vertex → ℤ) (v : Vertex) :
    ((neighbors v.swap).map F).sum = ((neighbors v).map (fun w => F w.swap)).sum := by
  have eq : (↑(neighbors v.swap) : Multiset Vertex) =
      (↑(neighbors v) : Multiset Vertex).map Prod.swap := by
    obtain ⟨x,y⟩ := v
    by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [neighbors,hx,hy]
    · exact .swap _ _ _
    · exact .swap _ _ _
    · exact .swap _ _ _
    · exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ (.swap _ _ _)))
  rw [← Multiset.sum_coe, ← Multiset.map_coe, eq, Multiset.map_map, ← Multiset.sum_coe,
    ← Multiset.map_coe]
  rfl

theorem N_swap (m : ℕ) (v : Vertex) : N m v.swap = N m v := by
  induction m generalizing v with
  | zero => obtain ⟨x,y⟩ := v; simp [N, and_comm]
  | succ m ih =>
    simp only [N]
    rw [nb_swap_sum]
    congr 1
    apply List.map_congr_left
    intro w _
    exact ih w

theorem T_swap (h : Vertex → ℤ) (m : ℕ) (v : Vertex) :
    T (fun x => h x.swap) m v = T h m v.swap := by
  induction m generalizing v with
  | zero => obtain ⟨x,y⟩ := v; simp [T, and_comm]
  | succ m ih =>
    simp only [T]
    rw [nb_swap_sum]
    congr 1
    apply List.map_congr_left
    intro w _
    rw [ih, N_swap]

theorem B_swap (h k : Vertex → ℤ) (m : ℕ) (v : Vertex) :
    B (fun x => h x.swap) (fun x => k x.swap) m v = B h k m v.swap := by
  induction m generalizing v with
  | zero => obtain ⟨x,y⟩ := v; simp [B, and_comm]
  | succ m ih =>
    simp only [B]
    rw [nb_swap_sum]
    congr 1
    apply List.map_congr_left
    intro w _
    rw [ih, N_swap, T_swap, T_swap]

theorem shift1 (W : Multiset ℕ) (c : ℕ) :
    (W.map (fun s : ℕ => (((c + s : ℕ)) : ℤ))).sum = (c : ℤ) * W.card + (W.map (fun s : ℕ => (s : ℤ))).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    push_cast
    ring

theorem shift2 (W : Multiset ℕ) (c : ℕ) :
    (W.map (fun s : ℕ => (((c + s : ℕ)) : ℤ)^2)).sum =
      (c : ℤ)^2 * W.card + 2 * c * (W.map (fun s : ℕ => (s : ℤ))).sum +
        (W.map (fun s : ℕ => (s : ℤ)^2)).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    push_cast
    ring

theorem card_ws (h : Vertex → Bool) (m : ℕ) (v : Vertex) :
    ((walkSums h m v).card : ℤ) = N m v := by
  induction m generalizing v with
  | zero => by_cases hv : v = (0,0) <;> simp [walkSums, N, hv]
  | succ m ih =>
    simp only [walkSums, N, Multiset.card_map, Multiset.card_bind]
    rw [Nat.cast_multiset_sum, Multiset.map_map, ← Multiset.sum_coe, ← Multiset.map_coe]
    congr 1
    apply Multiset.map_congr rfl
    intro w _
    exact ih w

theorem sum_ws (h : Vertex → Bool) (m : ℕ) (v : Vertex) :
    ((walkSums h m v).map (fun x : ℕ => (x : ℤ))).sum = T (fun x => ((h x).toNat : ℤ)) m v := by
  induction m generalizing v with
  | zero => by_cases hv : v = (0,0) <;> simp [walkSums, T, hv]
  | succ m ih =>
    simp only [walkSums, T, Multiset.map_map, Multiset.map_bind, Multiset.sum_bind]
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    congr 1
    apply Multiset.map_congr rfl
    intro w _
    have := shift1 (walkSums h m w) (h v).toNat
    simp only [Function.comp_def] at this ⊢
    rw [this, ih, card_ws]

theorem sq_ws (h : Vertex → Bool) (m : ℕ) (v : Vertex) :
    ((walkSums h m v).map (fun x : ℕ => (x : ℤ)^2)).sum =
      B (fun x => ((h x).toNat : ℤ)) (fun x => ((h x).toNat : ℤ)) m v := by
  induction m generalizing v with
  | zero => by_cases hv : v = (0,0) <;> simp [walkSums, B, hv]; ring
  | succ m ih =>
    simp only [walkSums, B, Multiset.map_map, Multiset.map_bind, Multiset.sum_bind]
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    congr 1
    apply Multiset.map_congr rfl
    intro w _
    have := shift2 (walkSums h m w) (h v).toNat
    simp only [Function.comp_def] at this ⊢
    rw [this, ih, card_ws, sum_ws]
    ring

theorem N_nonneg (m : ℕ) (v : Vertex) : 0 ≤ N m v := by
  induction m generalizing v with
  | zero => simp only [N]; split_ifs <;> norm_num
  | succ m ih =>
    simp only [N]
    apply List.sum_nonneg
    intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hz
    exact ih w

theorem mem_nb {v w : Vertex} (hw : w ∈ neighbors v) :
    (w.1 = v.1 + 1 ∧ w.2 = v.2) ∨ (w.1 = v.1 ∧ w.2 = v.2 + 1) ∨
      (0 < v.1 ∧ w.1 = v.1 - 1 ∧ w.2 = v.2) ∨ (0 < v.2 ∧ w.1 = v.1 ∧ w.2 = v.2 - 1) := by
  obtain ⟨x,y⟩ := v
  obtain ⟨a,b⟩ := w
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [neighbors, hx, hy] at hw ⊢ <;> omega

theorem nbr_wlow {v w : Vertex} (hv : v.2 < v.1) (hw : w ∈ neighbors v) : w.2 ≤ w.1 := by
  have := mem_nb hw
  omega

theorem swap_diag {x : Vertex} (hx : x.2 = x.1) : x.swap = x := by
  obtain ⟨a,b⟩ := x
  simp only at hx
  simp [hx]

theorem nb_right (v : Vertex) : (v.1 + 1, v.2) ∈ neighbors v := by
  obtain ⟨x,y⟩ := v; simp [neighbors]

theorem nb_up (v : Vertex) : (v.1, v.2 + 1) ∈ neighbors v := by
  obtain ⟨x,y⟩ := v; simp [neighbors]

theorem nb_left (v : Vertex) (h : 0 < v.1) : (v.1 - 1, v.2) ∈ neighbors v := by
  obtain ⟨x,y⟩ := v
  have hx : x ≠ 0 := by simp only at h; omega
  simp [neighbors, hx]

theorem nb_down (v : Vertex) (h : 0 < v.2) : (v.1, v.2 - 1) ∈ neighbors v := by
  obtain ⟨x,y⟩ := v
  have hy : y ≠ 0 := by simp only at h; omega
  simp [neighbors, hy]

theorem le_sum_of_mem {l : List Vertex} {F : Vertex → ℤ} (h : ∀ w ∈ l, 0 ≤ F w) {w : Vertex}
    (hw : w ∈ l) : F w ≤ (l.map F).sum := by
  induction l with
  | nil => simp at hw
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hw with e | e
    · subst e
      have : 0 ≤ (l.map F).sum := List.sum_nonneg (by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
        exact h u (List.mem_cons_of_mem _ hu))
      linarith
    · have := ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) e
      have := h a (List.mem_cons_self)
      linarith

section pos

variable {φ χ : Vertex → ℤ}

theorem anti_diag (hφ : ∀ x, φ x.swap = -φ x) {x : Vertex} (hx : x.2 = x.1) : φ x = 0 := by
  have h := hφ x
  rw [swap_diag hx] at h
  linarith

theorem wlow_nonneg (hφ : ∀ x, φ x.swap = -φ x) (hn : ∀ x : Vertex, x.2 < x.1 → 0 ≤ φ x)
    {x : Vertex} (hx : x.2 ≤ x.1) : 0 ≤ φ x := by
  rcases lt_or_eq_of_le hx with h | h
  · exact hn x h
  · rw [anti_diag hφ h]

theorem T_anti (hφ : ∀ x, φ x.swap = -φ x) (m : ℕ) (v : Vertex) : T φ m v.swap = -T φ m v := by
  rw [← T_swap]
  have e : (fun x => φ x.swap) = (fun x => (-1) * φ x + 0 * φ x) := funext fun x => by
    rw [hφ]; ring
  rw [e, T_lin]
  ring

theorem T_nonneg (hφ : ∀ x, φ x.swap = -φ x) (hn : ∀ x : Vertex, x.2 < x.1 → 0 ≤ φ x) :
    ∀ m v, v.2 ≤ v.1 → 0 ≤ T φ m v := by
  intro m
  induction m with
  | zero =>
    intro v hv
    simp only [T]
    split_ifs
    · exact wlow_nonneg hφ hn hv
    · exact le_refl _
  | succ m ih =>
    intro v hv
    rcases lt_or_eq_of_le hv with h | h
    · simp only [T]
      apply List.sum_nonneg
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact add_nonneg (mul_nonneg (hn v h) (N_nonneg m w)) (ih w (nbr_wlow h hw))
    · have e := T_anti hφ (m+1) v
      rw [swap_diag h] at e
      linarith

theorem B_symm_v (hφ : ∀ x, φ x.swap = -φ x) (hχ : ∀ x, χ x.swap = -χ x) (m : ℕ) (v : Vertex) :
    B φ χ m v.swap = B φ χ m v := by
  rw [← B_swap]
  have e1 : (fun x => φ x.swap) = (fun x => (-1) * φ x + 0 * φ x) := funext fun x => by
    rw [hφ]; ring
  have e2 : (fun x => χ x.swap) = (fun x => (-1) * χ x + 0 * χ x) := funext fun x => by
    rw [hχ]; ring
  rw [e1, e2, B_lin, B_symm, B_lin, B_symm χ φ]
  ring

theorem term_nonneg (hφ : ∀ x, φ x.swap = -φ x) (hn : ∀ x : Vertex, x.2 < x.1 → 0 ≤ φ x)
    (hχ : ∀ x, χ x.swap = -χ x) (hnχ : ∀ x : Vertex, x.2 < x.1 → 0 ≤ χ x)
    {v w : Vertex} (hv : v.2 ≤ v.1) (hw : w ∈ neighbors v) (m : ℕ) :
    0 ≤ φ v * T χ m w := by
  rcases lt_or_eq_of_le hv with h | h
  · exact mul_nonneg (hn v h) (T_nonneg hχ hnχ m w (nbr_wlow h hw))
  · rw [anti_diag hφ h]; simp

theorem B_nonneg (hφ : ∀ x, φ x.swap = -φ x) (hn : ∀ x : Vertex, x.2 < x.1 → 0 ≤ φ x)
    (hχ : ∀ x, χ x.swap = -χ x) (hnχ : ∀ x : Vertex, x.2 < x.1 → 0 ≤ χ x) :
    ∀ m v, 0 ≤ B φ χ m v := by
  intro m
  induction m with
  | zero =>
    intro v
    simp only [B]
    split_ifs with h
    · subst h
      rw [anti_diag hφ (x := (0,0)) rfl]; simp
    · exact le_refl _
  | succ m ih =>
    have key : ∀ v : Vertex, v.2 ≤ v.1 → 0 ≤ B φ χ (m+1) v := by
      intro v hv
      simp only [B]
      apply List.sum_nonneg
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      have h1 := mul_nonneg (mul_nonneg (wlow_nonneg hφ hn hv) (wlow_nonneg hχ hnχ hv))
        (N_nonneg m w)
      have h2 := term_nonneg hφ hn hχ hnχ hv hw m
      have h3 := term_nonneg hχ hnχ hφ hn hv hw m
      have h4 := ih w
      linarith
    intro v
    by_cases hv : v.2 ≤ v.1
    · exact key v hv
    · rw [← B_symm_v hφ hχ]
      apply key
      simp only [Prod.snd_swap, Prod.fst_swap]
      omega

end pos

section strict

variable {φ χ : Vertex → ℤ}
variable (hφ : ∀ x, φ x.swap = -φ x) (hn : ∀ x : Vertex, x.2 < x.1 → 0 ≤ φ x)
variable (hχ : ∀ x, χ x.swap = -χ x) (hnχ : ∀ x : Vertex, x.2 < x.1 → 0 ≤ χ x)
include hφ hn hχ hnχ

theorem B_step {v w : Vertex} (hv : v.2 ≤ v.1) (hw : w ∈ neighbors v) (m : ℕ) :
    B φ χ m w ≤ B φ χ (m+1) v := by
  simp only [B]
  refine le_trans ?_ (le_sum_of_mem ?_ hw)
  · have h1 := mul_nonneg (mul_nonneg (wlow_nonneg hφ hn hv) (wlow_nonneg hχ hnχ hv))
      (N_nonneg m w)
    have h2 := term_nonneg hφ hn hχ hnχ hv hw m
    have h3 := term_nonneg hχ hnχ hφ hn hv hw m
    linarith
  · intro z hz
    have h1 := mul_nonneg (mul_nonneg (wlow_nonneg hφ hn hv) (wlow_nonneg hχ hnχ hv))
      (N_nonneg m z)
    have h2 := term_nonneg hφ hn hχ hnχ hv hz m
    have h3 := term_nonneg hχ hnχ hφ hn hv hz m
    have h4 := B_nonneg hφ hn hχ hnχ m z
    linarith

theorem B_ge_T {v : Vertex} (hv : v.2 ≤ v.1) (K : ℕ) : φ v * T χ K v ≤ B φ χ K v := by
  cases K with
  | zero => simp only [B, T]; split_ifs <;> simp
  | succ k =>
    simp only [B, T]
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro w hw
    have h3 := term_nonneg hχ hnχ hφ hn hv hw k
    have h4 := B_nonneg hφ hn hχ hnχ k w
    have e : φ v * (χ v * N k w + T χ k w) = φ v * χ v * N k w + φ v * T χ k w := by ring
    linarith

omit hφ hn in
theorem T_step {w w' : Vertex} (hw0 : w.2 < w.1) (hw : w' ∈ neighbors w) (j : ℕ) :
    T χ j w' ≤ T χ (j+1) w := by
  simp only [T]
  refine le_trans ?_ (le_sum_of_mem ?_ hw)
  · have h1 := mul_nonneg (hnχ w hw0) (N_nonneg j w')
    linarith
  · intro z hz
    have h1 := mul_nonneg (hnχ w hw0) (N_nonneg j z)
    have h2 := T_nonneg hχ hnχ j z (nbr_wlow hw0 hz)
    linarith

omit hφ hn in
theorem T_ge_N {v : Vertex} (hv : v.2 < v.1) (J : ℕ) : χ v * N J v ≤ T χ J v := by
  cases J with
  | zero => simp only [T, N]; split_ifs <;> simp
  | succ j =>
    simp only [T, N]
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro w hw
    have h2 := T_nonneg hχ hnχ j w (nbr_wlow hv hw)
    linarith

theorem B_origin : ∀ d (u : Vertex), u.2 ≤ u.1 → u.1 + u.2 = d → ∀ k,
    B φ χ k u ≤ B φ χ (d + k) (0,0) := by
  intro d
  induction d with
  | zero =>
    intro u _ hd k
    have : u = (0,0) := Prod.ext (by simp; omega) (by simp; omega)
    subst this
    simp
  | succ d ih =>
    intro u hu hd k
    obtain ⟨x,y⟩ := u
    simp only at hu hd
    by_cases hy : 0 < y
    · have hm : (x, y) ∈ neighbors (x, y - 1) := by
        have := nb_up (x, y - 1)
        simp only at this
        rwa [Nat.sub_add_cancel hy] at this
      have a := B_step hφ hn hχ hnχ (v := (x, y - 1)) (by simp only; omega) hm k
      have b := ih (x, y - 1) (by simp only; omega) (by simp only; omega) (k+1)
      rw [show d + 1 + k = d + (k + 1) by omega]
      linarith
    · have hy0 : y = 0 := by omega
      subst hy0
      have hx : 0 < x := by omega
      have hm : (x, 0) ∈ neighbors (x - 1, 0) := by
        have := nb_right (x - 1, 0)
        simp only at this
        rwa [Nat.sub_add_cancel hx] at this
      have a := B_step hφ hn hχ hnχ (v := (x - 1, 0)) (by simp only; omega) hm k
      have b := ih (x - 1, 0) (by simp only; omega) (by simp only; omega) (k+1)
      rw [show d + 1 + k = d + (k + 1) by omega]
      linarith

omit hφ hn in
theorem T_path {v : Vertex} (hv : v.2 < v.1) : ∀ d (w : Vertex), w.2 < w.1 →
    (max w.1 v.1 - min w.1 v.1) + (max w.2 v.2 - min w.2 v.2) = d → ∀ j,
    T χ j v ≤ T χ (d + j) w := by
  intro d
  induction d with
  | zero =>
    intro w _ hd j
    have : w = v := Prod.ext (by omega) (by omega)
    subst this
    simp
  | succ d ih =>
    intro w hw0 hd j
    obtain ⟨w', hw', hlow, hd'⟩ : ∃ w' : Vertex, w' ∈ neighbors w ∧ w'.2 < w'.1 ∧
        (max w'.1 v.1 - min w'.1 v.1) + (max w'.2 v.2 - min w'.2 v.2) = d := by
      by_cases h1 : w.1 < v.1
      · exact ⟨(w.1+1, w.2), nb_right w, by dsimp only; omega, by dsimp only; omega⟩
      by_cases h2 : v.2 < w.2
      · exact ⟨(w.1, w.2-1), nb_down w (by omega), by dsimp only; omega, by dsimp only; omega⟩
      by_cases h3 : v.1 < w.1
      · exact ⟨(w.1-1, w.2), nb_left w (by omega), by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨(w.1, w.2+1), nb_up w, by dsimp only; omega, by dsimp only; omega⟩
    have a := ih w' hlow hd' j
    have b := T_step hχ hnχ hw0 hw' (d + j)
    rw [show d + 1 + j = d + j + 1 by omega]
    linarith

omit hφ hn hχ hnχ in
theorem N_pos : ∀ d (v : Vertex), v.1 + v.2 = d → 1 ≤ N d v := by
  intro d
  induction d with
  | zero =>
    intro v hd
    have : v = (0,0) := Prod.ext (by simp; omega) (by simp; omega)
    subst this
    simp [N]
  | succ d ih =>
    intro v hd
    simp only [N]
    by_cases hx : 0 < v.1
    · have a := le_sum_of_mem (F := N d) (fun z _ => N_nonneg d z) (nb_left v hx)
      have b := ih (v.1 - 1, v.2) (by dsimp only; omega)
      linarith
    · have a := le_sum_of_mem (F := N d) (fun z _ => N_nonneg d z) (nb_down v (by omega))
      have b := ih (v.1, v.2 - 1) (by dsimp only; omega)
      linarith

theorem strict_pos {u v : Vertex} (hu : u.2 < u.1) (hv : v.2 < v.1) (h1 : 1 ≤ φ u)
    (h2 : 1 ≤ χ v) : 0 < B φ χ (2 * (max u.1 v.1 + max u.2 v.2)) (0,0) := by
  have e : 2 * (max u.1 v.1 + max u.2 v.2) = (u.1 + u.2) +
      (((max u.1 v.1 - min u.1 v.1) + (max u.2 v.2 - min u.2 v.2)) + (v.1 + v.2)) := by omega
  rw [e]
  have a1 := B_origin hφ hn hχ hnχ (u.1 + u.2) u hu.le rfl
    (((max u.1 v.1 - min u.1 v.1) + (max u.2 v.2 - min u.2 v.2)) + (v.1 + v.2))
  have a2 := B_ge_T hφ hn hχ hnχ hu.le
    (((max u.1 v.1 - min u.1 v.1) + (max u.2 v.2 - min u.2 v.2)) + (v.1 + v.2))
  have a3 := T_path hχ hnχ hv ((max u.1 v.1 - min u.1 v.1) + (max u.2 v.2 - min u.2 v.2)) u hu
    rfl (v.1 + v.2)
  have a4 := T_ge_N hχ hnχ hv (v.1 + v.2)
  have a5 := N_pos (v.1 + v.2) v rfl
  have b1 : 1 ≤ χ v * N (v.1 + v.2) v := by nlinarith
  have b2 : 1 ≤ φ u * T χ (((max u.1 v.1 - min u.1 v.1) + (max u.2 v.2 - min u.2 v.2)) +
      (v.1 + v.2)) u := by nlinarith
  linarith

end strict

theorem B_sub1 (h1 h2 k : Vertex → ℤ) (m : ℕ) (v : Vertex) :
    B (fun x => h1 x - h2 x) k m v = B h1 k m v - B h2 k m v := by
  have e : (fun x => h1 x - h2 x) = (fun x => 1 * h1 x + (-1) * h2 x) := funext fun x => by ring
  rw [e, B_lin]; ring

theorem B_add2 (h k1 k2 : Vertex → ℤ) (m : ℕ) (v : Vertex) :
    B h (fun x => k1 x + k2 x) m v = B h k1 m v + B h k2 m v := by
  have e : (fun x => k1 x + k2 x) = (fun x => 1 * k1 x + 1 * k2 x) := funext fun x => by ring
  rw [B_symm, e, B_lin, B_symm k1, B_symm k2]; ring

theorem moment_diff (F G : Vertex → ℤ) (hFG : ∀ x, F x + F x.swap = G x + G x.swap) (m : ℕ) :
    B F F m (0,0) - B G G m (0,0) =
      B (fun x => F x - G x) (fun x => G x - F x.swap) m (0,0) := by
  have L1 : B (fun x => F x - G x) (fun x => F x + G x) m (0,0) =
      B F F m (0,0) - B G G m (0,0) := by
    rw [B_sub1, B_add2, B_add2, B_symm G F]; ring
  have e : (fun x => F x + G x) = (fun x => (F x + F x.swap) + (G x - F x.swap)) :=
    funext fun x => by ring
  have L3 : B (fun x => F x - G x) (fun x => F x + F x.swap) m (0,0) = 0 := by
    have h := B_swap (fun x => F x - G x) (fun x => F x + F x.swap) m (0,0)
    have e1 : (fun x : Vertex => F x.swap - G x.swap) = (fun x => (-1) * (F x - G x) + 0 * (F x - G x)) :=
      funext fun x => by have := hFG x; linarith
    have e2 : (fun x : Vertex => F x.swap + F x.swap.swap) = (fun x => F x + F x.swap) :=
      funext fun x => by rw [Prod.swap_swap]; ring
    simp only [e1, e2] at h
    rw [B_lin] at h
    have h0 : ((0:ℕ), (0:ℕ)).swap = ((0:ℕ), (0:ℕ)) := rfl
    rw [h0] at h
    linarith
  rw [← L1, e, B_add2, L3]; ring

end OMA.Sol_mo_462058_R1_H2_R1_H2

open OMA.S_mo_462058 (Vertex neighbors walkSums)
open OMA.Sol_mo_462058_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_462058_R1_H2_R1.H2 := by
  intro f g hprof hf r hmom
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have e1 : ∃ v : Vertex, v.1 + v.2 ≤ r ∧ f v ≠ g v := by
    by_contra hh
    apply h1
    intro v hv
    by_contra hne
    exact hh ⟨v, hv, hne⟩
  have e2 : ∃ v : Vertex, v.1 + v.2 ≤ r ∧ f v ≠ g v.swap := by
    by_contra hh
    apply h2
    intro v hv
    by_contra hne
    exact hh ⟨v, hv, hne⟩
  obtain ⟨v1, hv1, hne1⟩ := e1
  obtain ⟨v2, hv2, hne2⟩ := e2
  obtain ⟨u1, hu1, hr1, a1, b1⟩ : ∃ u : Vertex, u.2 < u.1 ∧ u.1 + u.2 ≤ r ∧
      f u = true ∧ g u = false := by
    rcases lt_trichotomy v1.2 v1.1 with h | h | h
    · refine ⟨v1, h, hv1, ?_⟩
      have p := hprof v1
      have q := hf v1 h
      revert p q hne1
      cases f v1 <;> cases f v1.swap <;> cases g v1 <;> cases g v1.swap <;> decide
    · exfalso
      have p := hprof v1
      rw [swap_diag h] at p
      revert p hne1
      cases f v1 <;> cases g v1 <;> decide
    · refine ⟨v1.swap, by simp only [Prod.fst_swap, Prod.snd_swap]; omega,
        by simp only [Prod.fst_swap, Prod.snd_swap]; omega, ?_⟩
      have p := hprof v1
      have q := hf v1.swap (by simp only [Prod.fst_swap, Prod.snd_swap]; omega)
      rw [Prod.swap_swap] at q
      revert p q hne1
      cases f v1 <;> cases f v1.swap <;> cases g v1 <;> cases g v1.swap <;> decide
  obtain ⟨u2, hu2, hr2, a2, b2⟩ : ∃ u : Vertex, u.2 < u.1 ∧ u.1 + u.2 ≤ r ∧
      g u = true ∧ f u.swap = false := by
    rcases lt_trichotomy v2.2 v2.1 with h | h | h
    · refine ⟨v2, h, hv2, ?_⟩
      have p := hprof v2
      have q := hf v2 h
      revert p q hne2
      cases f v2 <;> cases f v2.swap <;> cases g v2 <;> cases g v2.swap <;> decide
    · exfalso
      have p := hprof v2
      rw [swap_diag h] at p hne2
      revert p hne2
      cases f v2 <;> cases g v2 <;> decide
    · refine ⟨v2.swap, by simp only [Prod.fst_swap, Prod.snd_swap]; omega,
        by simp only [Prod.fst_swap, Prod.snd_swap]; omega, ?_⟩
      have p := hprof v2
      have q := hf v2.swap (by simp only [Prod.fst_swap, Prod.snd_swap]; omega)
      rw [Prod.swap_swap] at q ⊢
      revert p q hne2
      cases f v2 <;> cases f v2.swap <;> cases g v2 <;> cases g v2.swap <;> decide
  have hFG : ∀ x : Vertex, ((f x).toNat : ℤ) + ((f x.swap).toNat : ℤ) =
      ((g x).toNat : ℤ) + ((g x.swap).toNat : ℤ) := fun x => by
    have := hprof x; omega
  have hn : max u1.1 u2.1 + max u1.2 u2.2 ≤ r + (r-1)/2 := by omega
  have heq := hmom _ hn
  rw [sq_ws, sq_ws] at heq
  have hd := moment_diff (fun x => ((f x).toNat : ℤ)) (fun x => ((g x).toNat : ℤ)) hFG
    (2 * (max u1.1 u2.1 + max u1.2 u2.2))
  have hpos := strict_pos (φ := fun x => ((f x).toNat : ℤ) - ((g x).toNat : ℤ))
    (χ := fun x => ((g x).toNat : ℤ) - ((f x.swap).toNat : ℤ))
    (fun x => by have := hFG x; linarith)
    (fun x hx => by
      have p := hprof x
      have q := hf x hx
      have := Bool.toNat_le (f x); have := Bool.toNat_le (g x)
      have := Bool.toNat_le (f x.swap); have := Bool.toNat_le (g x.swap)
      omega)
    (fun x => by have := hFG x; rw [Prod.swap_swap]; linarith)
    (fun x hx => by
      have p := hprof x
      have q := hf x hx
      have := Bool.toNat_le (f x); have := Bool.toNat_le (g x)
      have := Bool.toNat_le (f x.swap); have := Bool.toNat_le (g x.swap)
      omega)
    hu1 hu2 (by simp [a1, b1]) (by simp [a2, b2])
  linarith
