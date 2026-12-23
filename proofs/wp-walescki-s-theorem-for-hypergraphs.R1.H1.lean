import OMAReductions.R_wp_walescki_s_theorem_for_hypergraphs_R1
import Mathlib

/-!
Walecki's construction. For `n = 2r+1`, vertex `2r` is the hub and the other vertices form
`ℤ/2r`. Cycle `c < r` visits the hub, then `c, c+1, c-1, c+2, c-2, ..., c+r`. Its rim edges are
the pairs with sum `2c` or `2c+1` modulo `2r`, and its hub edges reach `c` and `c+r`; so every
edge determines its cycle through the function `key`.
-/

namespace OMA.WaleckiK2

/-- Vertex at position `p` of cycle `c`. -/
def zz (r c p : ℕ) : ℕ :=
  if p = 0 then 2 * r
  else if p % 2 = 0 then c + p / 2
  else if (p - 1) / 2 ≤ c then c - (p - 1) / 2
  else c + 2 * r - (p - 1) / 2

/-- Successor position on the cycle of length `2r+1`. -/
def nx (r p : ℕ) : ℕ := if p = 2 * r then 0 else p + 1

/-- The cycle an edge belongs to. -/
def key (r x y : ℕ) : ℕ :=
  if x = 2 * r then (if y < r then y else y - r)
  else if y = 2 * r then (if x < r then x else x - r)
  else if x + y < 2 * r then (x + y) / 2 else (x + y - 2 * r) / 2

theorem zz_lt {r c p : ℕ} (hc : c < r) (hp : p < 2 * r + 1) : zz r c p < 2 * r + 1 := by
  unfold zz; split_ifs <;> omega

theorem zz_inj {r c p q : ℕ} (hc : c < r) (hp : p < 2 * r + 1) (hq : q < 2 * r + 1)
    (h : zz r c p = zz r c q) : p = q := by
  unfold zz at h; split_ifs at h <;> omega

theorem key_symm (r x y : ℕ) (hx : x < 2 * r + 1) (hy : y < 2 * r + 1) (hxy : x ≠ y) :
    key r x y = key r y x := by
  unfold key; split_ifs <;> omega

theorem nx_lt {r p : ℕ} (hp : p < 2 * r) : nx r p = p + 1 := by
  unfold nx; rw [if_neg (by omega)]

theorem nx_top (r : ℕ) : nx r (2 * r) = 0 := by
  unfold nx; rw [if_pos rfl]

theorem zz_zero (r c : ℕ) : zz r c 0 = 2 * r := by
  unfold zz; rw [if_pos rfl]

theorem zz_even {r c p : ℕ} (h : p % 2 = 0) (hp : p ≠ 0) : zz r c p = c + p / 2 := by
  unfold zz; rw [if_neg hp, if_pos h]

theorem zz_odd {r c p : ℕ} (h : p % 2 = 1) :
    zz r c p = if (p - 1) / 2 ≤ c then c - (p - 1) / 2 else c + 2 * r - (p - 1) / 2 := by
  unfold zz; rw [if_neg (by omega), if_neg (by omega)]

theorem key_rim {r x y : ℕ} (hx : x < 2 * r) (hy : y < 2 * r) :
    key r x y = if x + y < 2 * r then (x + y) / 2 else (x + y - 2 * r) / 2 := by
  unfold key; rw [if_neg (by omega), if_neg (by omega)]

theorem zz_rim {r c p : ℕ} (hc : c < r) (h1 : 1 ≤ p) (hp : p < 2 * r + 1) : zz r c p < 2 * r := by
  unfold zz; split_ifs <;> omega

theorem key_edge {r c p : ℕ} (hc : c < r) (hp : p < 2 * r + 1) :
    key r (zz r c p) (zz r c (nx r p)) = c := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [nx_lt (by omega), zz_zero, zz_odd (by omega)]
    unfold key; simp only [if_pos rfl]; split_ifs <;> omega
  by_cases htop : p = 2 * r
  · subst htop
    rw [nx_top, zz_zero, zz_even (by omega) (by omega)]
    unfold key; split_ifs <;> omega
  rw [nx_lt (by omega), key_rim (zz_rim hc (by omega) hp) (zz_rim hc (by omega) (by omega))]
  rcases Nat.mod_two_eq_zero_or_one p with he | ho
  · rw [zz_even he (by omega), zz_odd (by omega)]
    split_ifs <;> omega
  · rw [zz_odd ho, zz_even (by omega) (by omega)]
    split_ifs <;> omega

theorem exists_edge {r x y : ℕ} (hx : x < 2 * r + 1) (hy : y < 2 * r + 1) (hxy : x ≠ y) :
    ∃ c p, c < r ∧ p < 2 * r + 1 ∧
      ((zz r c p = x ∧ zz r c (nx r p) = y) ∨ (zz r c p = y ∧ zz r c (nx r p) = x)) := by
  -- hub edges
  have hub : ∀ x y, x < 2 * r → y = 2 * r → ∃ c p, c < r ∧ p < 2 * r + 1 ∧
      ((zz r c p = x ∧ zz r c (nx r p) = y) ∨ (zz r c p = y ∧ zz r c (nx r p) = x)) := by
    intro x y hx hy
    by_cases h : x < r
    · refine ⟨x, 0, h, by omega, Or.inr ⟨?_, ?_⟩⟩
      · rw [zz_zero, hy]
      · rw [nx_lt (by omega), zz_odd (by omega)]; split_ifs <;> omega
    · refine ⟨x - r, 2 * r, by omega, by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [zz_even (by omega) (by omega)]; omega
      · rw [nx_top, zz_zero, hy]
  by_cases hy2 : y = 2 * r
  · exact hub x y (by omega) hy2
  by_cases hx2 : x = 2 * r
  · obtain ⟨c, p, hc, hp, h⟩ := hub y x (by omega) hx2
    exact ⟨c, p, hc, hp, h.symm⟩
  -- rim edges: the pair with x at the earlier position, in one of two parities
  have rim : ∀ x y, x < 2 * r → y < 2 * r → x ≠ y →
      (∃ c p, c < r ∧ p < 2 * r + 1 ∧ zz r c p = x ∧ zz r c (nx r p) = y) ∨
        (∃ c p, c < r ∧ p < 2 * r + 1 ∧ zz r c p = y ∧ zz r c (nx r p) = x) := by
    intro x y hx hy hxy
    obtain ⟨s, hs⟩ : ∃ s, s = if x + y < 2 * r then x + y else x + y - 2 * r := ⟨_, rfl⟩
    obtain ⟨c, hcs⟩ : ∃ c, c = s / 2 := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = if c ≤ x then x - c else x + 2 * r - c := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = if c ≤ y then y - c else y + 2 * r - c := ⟨_, rfl⟩
    have hs' : s < 2 * r := by rw [hs]; split_ifs <;> omega
    by_cases hev : s % 2 = 0
    · by_cases hdr : d < r
      · have hd0 : d ≠ 0 := by
          intro h0; rw [hd] at h0; rw [hs] at hs'; split_ifs at h0 hs hs' <;> omega
        left; refine ⟨c, 2 * d, by omega, by omega, ?_, ?_⟩
        · rw [zz_even (by omega) (by omega)]; split_ifs at hd <;> omega
        · rw [nx_lt (by omega), zz_odd (by omega)]
          split_ifs at hd hs ⊢ <;> omega
      · have he0 : e ≠ 0 ∧ e < r := by
          rw [he]; rw [hd] at hdr; split_ifs at hdr hs ⊢ <;> omega
        right; refine ⟨c, 2 * e, by omega, by omega, ?_, ?_⟩
        · rw [zz_even (by omega) (by omega)]; split_ifs at he <;> omega
        · rw [nx_lt (by omega), zz_odd (by omega)]
          split_ifs at hd he hs ⊢ <;> omega
    · by_cases hdr : 1 ≤ d ∧ d ≤ r
      · right; refine ⟨c, 2 * d - 1, by omega, by omega, ?_, ?_⟩
        · rw [zz_odd (by omega)]
          split_ifs at hd hs ⊢ <;> omega
        · rw [nx_lt (by omega), zz_even (by omega) (by omega)]
          split_ifs at hd <;> omega
      · have he1 : 1 ≤ e ∧ e ≤ r := by
          rw [he]; rw [hd] at hdr; split_ifs at hdr hs ⊢ <;> omega
        left; refine ⟨c, 2 * e - 1, by omega, by omega, ?_, ?_⟩
        · rw [zz_odd (by omega)]
          split_ifs at he hs ⊢ <;> omega
        · rw [nx_lt (by omega), zz_even (by omega) (by omega)]
          split_ifs at he <;> omega
  rcases rim x y (by omega) (by omega) hxy with ⟨c, p, hc, hp, h1, h2⟩ | ⟨c, p, hc, hp, h1, h2⟩
  · exact ⟨c, p, hc, hp, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨c, p, hc, hp, Or.inr ⟨h1, h2⟩⟩

theorem nx_lt' {r p : ℕ} (hp : p < 2 * r + 1) : nx r p < 2 * r + 1 := by
  unfold nx; split_ifs <;> omega

theorem mod_nx {r p : ℕ} (hp : p < 2 * r + 1) : (p + 1) % (2 * r + 1) = nx r p := by
  unfold nx
  split_ifs with h
  · subst h; exact Nat.mod_self _
  · exact Nat.mod_eq_of_lt (by omega)

theorem window_two {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    OMA.S_wp_walescki_s_theorem_for_hypergraphs.window 2 σ i =
      {σ i, σ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩} := by
  have h0 : (⟨(i.val + 0) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = i :=
    Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  ext x
  simp only [OMA.S_wp_walescki_s_theorem_for_hypergraphs.window, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two,
    Fin.val_zero, Fin.val_one]
  rw [h0]
  constructor
  · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]
  · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]

theorem pair_cases {α : Type*} [DecidableEq α] {a b x y : α} (hxy : x ≠ y)
    (h : ({a, b} : Finset α) = {x, y}) : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ha : a ∈ ({x, y} : Finset α) := h ▸ by simp
  have hb : b ∈ ({x, y} : Finset α) := h ▸ by simp
  have hx : x ∈ ({a, b} : Finset α) := h.symm ▸ by simp
  have hy : y ∈ ({a, b} : Finset α) := h.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hx hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd (hy.elim id id).symm hxy
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd (hx.elim id id) hxy

end OMA.WaleckiK2

open OMA.WaleckiK2 OMA.S_wp_walescki_s_theorem_for_hypergraphs in
theorem OMA.solution : OMA.R_wp_walescki_s_theorem_for_hypergraphs_R1.H1 := by
  intro n hn hdvd
  obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r + 1 := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      subst hk
      have hk0 : 0 < k := by omega
      have e : (k + k).choose 2 = k * (2 * k - 1) := by
        rw [Nat.choose_two_right, show (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) by
          rw [show k + k = 2 * k by ring]; ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [e, show k + k = k * 2 by ring] at hdvd
      have := Nat.dvd_of_mul_dvd_mul_left hk0 hdvd
      omega
    · exact ⟨k, hk⟩
  have hr : 1 ≤ r := by omega
  let f : Fin r → Fin (2 * r + 1) → Fin (2 * r + 1) :=
    fun c p => ⟨zz r c p, zz_lt c.isLt p.isLt⟩
  have finj : ∀ c, Function.Injective (f c) := fun c p q h =>
    Fin.ext (zz_inj c.isLt p.isLt q.isLt (congrArg Fin.val h))
  let σ : Fin r → Equiv.Perm (Fin (2 * r + 1)) :=
    fun c => Equiv.ofBijective (f c) (Finite.injective_iff_bijective.mp (finj c))
  have hσ : ∀ c p, ((σ c p : Fin (2 * r + 1)) : ℕ) = zz r c p := fun _ _ => rfl
  -- an edge of cycle c, written in coordinates
  have mem : ∀ (c : Fin r) (s : Finset (Fin (2 * r + 1))), s ∈ tightCycleEdges 2 (σ c) ↔
      ∃ p : Fin (2 * r + 1), s = {σ c p, σ c ⟨nx r p, nx_lt' p.isLt⟩} := by
    intro c s
    simp only [tightCycleEdges, Finset.mem_image, Finset.mem_univ, true_and, window_two]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rw [← hp]
      rw [show (⟨(p.val + 1) % (2 * r + 1), Nat.mod_lt _ p.pos⟩ : Fin (2 * r + 1)) =
        ⟨nx r p, nx_lt' p.isLt⟩ from Fin.ext (mod_nx p.isLt)]
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rw [hp]
      rw [show (⟨(p.val + 1) % (2 * r + 1), Nat.mod_lt _ p.pos⟩ : Fin (2 * r + 1)) =
        ⟨nx r p, nx_lt' p.isLt⟩ from Fin.ext (mod_nx p.isLt)]
  refine ⟨r, σ, fun s hs => ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  -- every cycle containing the edge is the cycle `key x y`
  have uniq : ∀ c : Fin r, ({x, y} : Finset (Fin (2 * r + 1))) ∈ tightCycleEdges 2 (σ c) →
      c.val = key r x y := by
    intro c hc
    obtain ⟨p, hp⟩ := (mem c _).1 hc
    have hk := key_edge (r := r) c.isLt p.isLt
    rcases pair_cases hxy hp.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hσ, ← hσ c ⟨nx r p, nx_lt' p.isLt⟩, h1, h2] at hk
      exact hk.symm
    · rw [← hσ, ← hσ c ⟨nx r p, nx_lt' p.isLt⟩, h1, h2] at hk
      rw [key_symm r _ _ y.isLt x.isLt (Ne.symm hxy')] at hk
      exact hk.symm
  obtain ⟨c, p, hc, hp, hcase⟩ := exists_edge x.isLt y.isLt hxy'
  refine ⟨⟨c, hc⟩, (mem _ _).2 ⟨⟨p, hp⟩, ?_⟩, fun c' hc' => Fin.ext ?_⟩
  · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · congr 1
      · exact Fin.ext h1.symm
      · rw [Finset.singleton_inj]; exact Fin.ext h2.symm
    · rw [Finset.pair_comm]
      congr 1
      · exact Fin.ext h1.symm
      · rw [Finset.singleton_inj]; exact Fin.ext h2.symm
  · have e1 := uniq c' hc'
    have e2 : c = key r x y := by
      have := uniq ⟨c, hc⟩ ((mem _ _).2 ⟨⟨p, hp⟩, by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · congr 1
          · exact Fin.ext h1.symm
          · rw [Finset.singleton_inj]; exact Fin.ext h2.symm
        · rw [Finset.pair_comm]
          congr 1
          · exact Fin.ext h1.symm
          · rw [Finset.singleton_inj]; exact Fin.ext h2.symm⟩)
      exact this
    simp only
    omega
