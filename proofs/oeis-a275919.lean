import OMAStatements.S_oeis_a275919
import Mathlib

/-! Greedy queens on the square spiral, third ray (A275919): proof following Dekking, Shallit, Sloane,
Queens in exile (2020), Theorem 1, with the complement identities proved by gap enumeration. -/

namespace OMA.S_oeis_a275919

/-! Part 1: the spiral -/

lemma spiral_succ (n : ℕ) :
    spiral (n + 1) = ((spiral n).1 + (spiralStep n).1, (spiral n).2 + (spiralStep n).2) := rfl

lemma step_up (m j : ℕ) (h : j ≤ 2 * m) : spiralStep ((2*m+1)^2 + j) = (0, 1) := by
  have hs : Nat.sqrt (4*((2*m+1)^2+j)+1) = 4*m+2 := by
    rw [show 4*((2*m+1)^2+j)+1 = (4*m+2)*(4*m+2) + (4*j+1) by ring]
    exact Nat.sqrt_add_eq _ (by omega)
  have h4 : (4*m+2) % 4 = 2 := by omega
  simp only [spiralStep, hs, h4]

lemma step_left (m j : ℕ) (h : j ≤ 2 * m + 1) :
    spiralStep ((2*m+1)^2 + (2*m+1) + j) = (-1, 0) := by
  have hs : Nat.sqrt (4*((2*m+1)^2+(2*m+1)+j)+1) = 4*m+3 := by
    rw [show 4*((2*m+1)^2+(2*m+1)+j)+1 = (4*m+3)*(4*m+3) + (4*j) by ring]
    exact Nat.sqrt_add_eq _ (by omega)
  have h4 : (4*m+3) % 4 = 3 := by omega
  simp only [spiralStep, hs, h4]

lemma step_down (m j : ℕ) (h : j ≤ 2 * m + 1) :
    spiralStep ((2*m+1)^2 + (4*m+3) + j) = (0, -1) := by
  have hs : Nat.sqrt (4*((2*m+1)^2+(4*m+3)+j)+1) = 4*m+4 := by
    rw [show 4*((2*m+1)^2+(4*m+3)+j)+1 = (4*m+4)*(4*m+4) + (4*j+1) by ring]
    exact Nat.sqrt_add_eq _ (by omega)
  have h4 : (4*m+4) % 4 = 0 := by omega
  simp only [spiralStep, hs, h4]

lemma step_right (m j : ℕ) (h : j ≤ 2 * m + 2) :
    spiralStep ((2*m+1)^2 + (6*m+5) + j) = (1, 0) := by
  have hs : Nat.sqrt (4*((2*m+1)^2+(6*m+5)+j)+1) = 4*m+5 := by
    rw [show 4*((2*m+1)^2+(6*m+5)+j)+1 = (4*m+5)*(4*m+5) + (4*j) by ring]
    exact Nat.sqrt_add_eq _ (by omega)
  have h4 : (4*m+5) % 4 = 1 := by omega
  simp only [spiralStep, hs, h4]

lemma seg_up (m : ℕ) (h0 : spiral ((2*m+1)^2) = ((m:ℤ)+1, -(m:ℤ))) :
    ∀ j ≤ 2*m+1, spiral ((2*m+1)^2 + j) = ((m:ℤ)+1, -(m:ℤ) + j) := by
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [← add_assoc, spiral_succ, ih (by omega), step_up m j (by omega)]
    ext <;> simp <;> ring

lemma seg_left (m : ℕ) (h0 : spiral ((2*m+1)^2) = ((m:ℤ)+1, -(m:ℤ))) :
    ∀ j ≤ 2*m+2, spiral ((2*m+1)^2 + (2*m+1) + j) = ((m:ℤ)+1 - j, (m:ℤ)+1) := by
  intro j hj
  induction j with
  | zero =>
    rw [add_zero, seg_up m h0 _ le_rfl]; ext <;> simp <;> ring
  | succ j ih =>
    rw [← add_assoc, spiral_succ, ih (by omega), step_left m j (by omega)]
    ext <;> simp <;> ring

lemma seg_down (m : ℕ) (h0 : spiral ((2*m+1)^2) = ((m:ℤ)+1, -(m:ℤ))) :
    ∀ j ≤ 2*m+2, spiral ((2*m+1)^2 + (4*m+3) + j) = (-((m:ℤ)+1), (m:ℤ)+1 - j) := by
  intro j hj
  induction j with
  | zero =>
    have := seg_left m h0 (2*m+2) le_rfl
    rw [show (2*m+1)^2 + (2*m+1) + (2*m+2) = (2*m+1)^2 + (4*m+3) by ring] at this
    rw [add_zero, this]; ext <;> simp <;> ring
  | succ j ih =>
    rw [← add_assoc, spiral_succ, ih (by omega), step_down m j (by omega)]
    ext <;> simp <;> ring

lemma seg_right (m : ℕ) (h0 : spiral ((2*m+1)^2) = ((m:ℤ)+1, -(m:ℤ))) :
    ∀ j ≤ 2*m+3, spiral ((2*m+1)^2 + (6*m+5) + j) = (-((m:ℤ)+1) + j, -((m:ℤ)+1)) := by
  intro j hj
  induction j with
  | zero =>
    have := seg_down m h0 (2*m+2) le_rfl
    rw [show (2*m+1)^2 + (4*m+3) + (2*m+2) = (2*m+1)^2 + (6*m+5) by ring] at this
    rw [add_zero, this]; ext <;> simp <;> ring
  | succ j ih =>
    rw [← add_assoc, spiral_succ, ih (by omega), step_right m j (by omega)]
    ext <;> simp <;> ring

lemma spiral_start (m : ℕ) : spiral ((2*m+1)^2) = ((m:ℤ)+1, -(m:ℤ)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := seg_right m ih (2*m+3) le_rfl
    rw [show (2*m+1)^2 + (6*m+5) + (2*m+3) = (2*(m+1)+1)^2 by ring] at this
    rw [this]; ext <;> simp <;> ring

/-- Explicit cell `i` of shell `m+1`. -/
def segPt (m i : ℕ) : ℤ × ℤ :=
  if i ≤ 2*m+1 then ((m:ℤ)+1, -(m:ℤ) + i)
  else if i ≤ 4*m+3 then ((m:ℤ)+1 - ((i:ℤ) - (2*m+1)), (m:ℤ)+1)
  else if i ≤ 6*m+5 then (-((m:ℤ)+1), (m:ℤ)+1 - ((i:ℤ) - (4*m+3)))
  else (-((m:ℤ)+1) + ((i:ℤ) - (6*m+5)), -((m:ℤ)+1))

lemma spiral_seg (m i : ℕ) (hi : i < 8*m+8) : spiral ((2*m+1)^2 + i) = segPt m i := by
  have h0 := spiral_start m
  unfold segPt
  split_ifs with h1 h2 h3
  · exact seg_up m h0 i h1
  · obtain ⟨j, rfl⟩ : ∃ j, i = (2*m+1) + j := ⟨i - (2*m+1), by omega⟩
    rw [← add_assoc, seg_left m h0 j (by omega)]; ext <;> simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = (4*m+3) + j := ⟨i - (4*m+3), by omega⟩
    rw [← add_assoc, seg_down m h0 j (by omega)]; ext <;> simp
  · obtain ⟨j, rfl⟩ : ∃ j, i = (6*m+5) + j := ⟨i - (6*m+5), by omega⟩
    rw [← add_assoc, seg_right m h0 j (by omega)]; ext <;> simp

/-- Chebyshev norm (shell number) of a lattice point. -/
def sh (p : ℤ × ℤ) : ℕ := max p.1.natAbs p.2.natAbs

lemma sh_segPt (m i : ℕ) (hi : i < 8*m+8) : sh (segPt m i) = m + 1 := by
  unfold segPt sh; split_ifs <;> simp only <;> omega

lemma segPt_inj (m i i' : ℕ) (_hi : i < 8*m+8) (_hi' : i' < 8*m+8)
    (h : segPt m i = segPt m i') : i = i' := by
  unfold segPt at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma decomp (N : ℕ) : N = 0 ∨ ∃ m i, i < 8*m+8 ∧ N = (2*m+1)^2 + i := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact Or.inl h
  right
  have h1 := Nat.sqrt_le' N
  have h2 : N < (Nat.sqrt N + 1)^2 := Nat.lt_succ_sqrt' N
  have hs : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr h
  set s := Nat.sqrt N
  refine ⟨(s-1)/2, N - (2*((s-1)/2)+1)^2, ?_, ?_⟩
  · have ha : 2*((s-1)/2)+1 ≤ s := by omega
    have hb : s + 1 ≤ 2*((s-1)/2)+3 := by omega
    have : (s+1)^2 ≤ (2*((s-1)/2)+3)^2 := Nat.pow_le_pow_left hb 2
    have : (2*((s-1)/2)+1)^2 ≤ s^2 := Nat.pow_le_pow_left ha 2
    have e : (2*((s-1)/2)+3)^2 = (2*((s-1)/2)+1)^2 + (8*((s-1)/2)+8) := by ring
    omega
  · have ha : 2*((s-1)/2)+1 ≤ s := by omega
    have : (2*((s-1)/2)+1)^2 ≤ s^2 := Nat.pow_le_pow_left ha 2
    omega

lemma spiral_zero : spiral 0 = (0, 0) := rfl

lemma sh_spiral_lt (m i : ℕ) (hi : i < 8*m+8) : sh (spiral ((2*m+1)^2 + i)) = m + 1 := by
  rw [spiral_seg m i hi, sh_segPt m i hi]

/-- Shell of a spiral cell grows with the index. -/
lemma sh_mono {N N' : ℕ} (h : N ≤ N') : sh (spiral N) ≤ sh (spiral N') := by
  rcases decomp N with rfl | ⟨m, i, hi, rfl⟩
  · simp [spiral_zero, sh]
  rcases decomp N' with rfl | ⟨m', i', hi', rfl⟩
  · have : 0 < (2*m+1)^2 := by positivity
    omega
  rw [sh_spiral_lt m i hi, sh_spiral_lt m' i' hi']
  by_contra hc
  have : (2*m'+3)^2 ≤ (2*m+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have e : (2*m'+3)^2 = (2*m'+1)^2 + (8*m'+8) := by ring
  omega

lemma spiral_inj {N N' : ℕ} (h : spiral N = spiral N') : N = N' := by
  rcases decomp N with rfl | ⟨m, i, hi, rfl⟩ <;> rcases decomp N' with rfl | ⟨m', i', hi', rfl⟩
  · rfl
  · have := congrArg sh h; rw [sh_spiral_lt m' i' hi', spiral_zero] at this; simp [sh] at this
  · have := congrArg sh h; rw [sh_spiral_lt m i hi, spiral_zero] at this; simp [sh] at this
  · have hm := congrArg sh h
    rw [sh_spiral_lt m i hi, sh_spiral_lt m' i' hi'] at hm
    obtain rfl : m = m' := by omega
    rw [spiral_seg m i hi, spiral_seg m i' hi'] at h
    rw [segPt_inj m i i' hi hi' h]

/-- If a cell has strictly smaller shell than `spiral N`, its index is smaller. -/
lemma lt_of_sh_lt {q N : ℕ} (h : sh (spiral q) < sh (spiral N)) : q < N := by
  by_contra hc; exact absurd (sh_mono (not_lt.mp hc)) (not_le.mpr h)


/-! Part 2: words.  Letters: a = 0, b = 1, c = 2 (every letter `≥ 2` behaves as `c`). -/

/-- Tribonacci morphism `a ↦ ab, b ↦ ac, c ↦ a`. -/
def tau : ℕ → List ℕ
  | 0 => [0, 1]
  | 1 => [0, 2]
  | _ => [0]

/-- Its conjugate `a ↦ ba, b ↦ ca, c ↦ a`. -/
def taup : ℕ → List ℕ
  | 0 => [1, 0]
  | 1 => [2, 0]
  | _ => [0]

/-- `tau^k [a]`. -/
def Tw : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (Tw k).flatMap tau

lemma flatMap_prefix {u v : List ℕ} (f : ℕ → List ℕ) (h : u <+: v) :
    u.flatMap f <+: v.flatMap f := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.flatMap f, by simp⟩

lemma Tw_prefix (k : ℕ) : Tw k <+: Tw (k+1) := by
  induction k with
  | zero => exact ⟨[1], rfl⟩
  | succ k ih => exact flatMap_prefix tau ih

lemma Tw_prefix_le {k k' : ℕ} (h : k ≤ k') : Tw k <+: Tw k' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (Tw_prefix _)

lemma len_flatMap_tau (w : List ℕ) : w.length ≤ (w.flatMap tau).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (tau x).length := by rcases x with _ | _ | x <;> simp [tau]
    omega

lemma Tw_head (k : ℕ) : ∃ r, Tw k = 0 :: r := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨1 :: r.flatMap tau, by simp [Tw, hr, tau]⟩

lemma Tw_len_succ (k : ℕ) : (Tw k).length + 1 ≤ (Tw (k+1)).length := by
  obtain ⟨r, hr⟩ := Tw_head k
  have := len_flatMap_tau r
  simp only [Tw, hr, List.flatMap_cons, tau, List.length_append, List.length_cons]
  omega

lemma Tw_len (k : ℕ) : k < (Tw k).length := by
  induction k with
  | zero => simp [Tw]
  | succ k ih => have := Tw_len_succ k; omega

/-- `u` is a finite prefix of the Tribonacci word. -/
def Pref (u : List ℕ) : Prop := ∃ k, u <+: Tw k

lemma Pref_of_prefix {u v : List ℕ} (hv : Pref v) (h : u <+: v) : Pref u := by
  obtain ⟨k, hk⟩ := hv; exact ⟨k, h.trans hk⟩

lemma Pref_Tw (k : ℕ) : Pref (Tw k) := ⟨k, List.prefix_refl _⟩

lemma Pref_tau {u : List ℕ} (h : Pref u) : Pref (u.flatMap tau) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k+1, flatMap_prefix tau hk⟩

lemma prefix_snoc {u v : List ℕ} (h : u <+: v) (hl : u.length < v.length) :
    ∃ x, u ++ [x] <+: v := by
  obtain ⟨t, rfl⟩ := h
  rcases t with _ | ⟨x, t⟩
  · simp at hl
  · exact ⟨x, ⟨t, by simp⟩⟩

lemma Pref_tau_a {u : List ℕ} (h : Pref u) : Pref (u.flatMap tau ++ [0]) := by
  obtain ⟨k, hk⟩ := h
  have h1 : u <+: Tw (k+1) := hk.trans (Tw_prefix k)
  have h2 : u.length < (Tw (k+1)).length := by
    have := hk.length_le; have := Tw_len_succ k; omega
  obtain ⟨x, hx⟩ := prefix_snoc h1 h2
  refine ⟨k+2, List.IsPrefix.trans ?_ (flatMap_prefix tau hx)⟩
  rw [List.flatMap_append, List.prefix_append_right_inj]
  rcases x with _ | _ | x
  · exact ⟨[1], rfl⟩
  · exact ⟨[2], rfl⟩
  · exact ⟨[], rfl⟩

/-- Letter `i` of the Tribonacci word. -/
def tl (i : ℕ) : ℕ := (Tw i).getD i 0

lemma prefix_getD {u v : List ℕ} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    u.getD i 0 = v.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma Pref_getD {u : List ℕ} (h : Pref u) {i : ℕ} (hi : i < u.length) : u.getD i 0 = tl i := by
  obtain ⟨k, hk⟩ := h
  have h1 : u <+: Tw (max k i) := hk.trans (Tw_prefix_le (le_max_left _ _))
  have h2 : Tw i <+: Tw (max k i) := Tw_prefix_le (le_max_right _ _)
  rw [tl, prefix_getD h1 hi, prefix_getD h2 (Tw_len i)]

/-- The word `Θ = c T`. -/
def Th : ℕ → ℕ
  | 0 => 2
  | i + 1 => tl i

/-- Prefix sums of a weight along `Θ`. -/
def psum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => psum f n + f (Th n)

lemma psum_add (f g : ℕ → ℕ) (n : ℕ) :
    psum (fun x => f x + g x) n = psum f n + psum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum, ih]; ring

lemma psum_one (n : ℕ) : psum (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum, ih]

lemma psum_strictMono (f : ℕ → ℕ) (hf : ∀ x, 1 ≤ f x) : StrictMono (psum f) :=
  strictMono_nat_of_lt_succ fun n => by simp only [psum]; have := hf (Th n); omega

/-- `W` agrees with `Θ` on its whole length. -/
def Ag (W : List ℕ) : Prop := ∀ i < W.length, W.getD i 0 = Th i

lemma Ag_of_Pref {u : List ℕ} (h : Pref u) : Ag (2 :: u) := by
  intro i hi
  rcases i with _ | i
  · rfl
  · simp only [List.getD_cons_succ, Th]
    exact Pref_getD h (by simpa using hi)

lemma psum_eq_list (f : ℕ → ℕ) {W : List ℕ} (hW : Ag W) :
    ∀ m ≤ W.length, psum f m = ((W.take m).map f).sum := by
  intro m hm
  induction m with
  | zero => simp [psum]
  | succ m ih =>
    have hm' : m < W.length := by omega
    rw [psum, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hm']
    have : W[m] = Th m := (List.getD_eq_getElem W 0 hm').symm.trans (hW m hm')
    simp [this]

/-- Gap lemma on finite lists. -/
lemma gap_list (ψ : ℕ → List ℕ) (f : ℕ → ℕ)
    (hψ : ∀ x, (ψ x).map f = List.replicate ((ψ x).length - 1) 1 ++ [2]) :
    ∀ (W p : List ℕ) (n r : ℕ), n < W.length → r < (ψ (W.getD n 0)).length →
      (((p ++ W.flatMap ψ).take (p.length + ((W.take n).flatMap ψ).length + r)).map f).sum
        = (p.map f).sum + ((W.take n).flatMap ψ).length + n + r := by
  intro W
  induction W with
  | nil => intro p n r h; simp at h
  | cons x W ih =>
    intro p n r hn hr
    have hlen : 1 ≤ (ψ x).length := by
      have := congrArg List.length (hψ x); simp at this; omega
    have hsum : ((ψ x).map f).sum = (ψ x).length + 1 := by
      rw [hψ x]; simp; omega
    rcases n with _ | n
    · simp only [List.getD_cons_zero] at hr
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, add_zero, List.flatMap_cons]
      rw [List.take_length_add_append, List.take_append_of_le_length (by omega), List.map_append,
        List.sum_append, List.map_take, hψ x, List.take_append_of_le_length (by simp; omega)]
      simp [Nat.min_eq_left (show r ≤ (ψ x).length - 1 by omega)]
    · simp only [List.getD_cons_succ, List.length_cons] at hr hn
      have := ih (p ++ ψ x) n r (by omega) hr
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, List.map_append,
        List.sum_append, hsum] at this ⊢
      rw [← List.append_assoc, show p.length + ((ψ x).length + ((W.take n).flatMap ψ).length) + r
        = p.length + (ψ x).length + ((W.take n).flatMap ψ).length + r by ring, this]
      ring

/-- Gap identity along `Θ`, for a morphism `ψ` with `Θ = c ψ(Θ)`. -/
lemma gap_Th (ψ : ℕ → List ℕ) (f : ℕ → ℕ)
    (hψ : ∀ x, (ψ x).map f = List.replicate ((ψ x).length - 1) 1 ++ [2]) (hf2 : f 2 = 1)
    (hP : ∀ u, Pref u → Pref ((2 :: u).flatMap ψ)) (n r : ℕ)
    (hr : r < (ψ (Th n)).length) :
    psum f (1 + psum (fun x => (ψ x).length) n + r)
      = 1 + psum (fun x => (ψ x).length) n + n + r := by
  set u := Tw (n+1)
  have hu : Pref u := Pref_Tw _
  have hul : n + 1 < u.length := Tw_len _
  set W := 2 :: u
  have hW : Ag W := Ag_of_Pref hu
  have hWl : n + 1 < W.length := by simp [W]; omega
  have hV : Ag (2 :: W.flatMap ψ) := Ag_of_Pref (hP u hu)
  have hH : ∀ j ≤ W.length, psum (fun x => (ψ x).length) j = ((W.take j).flatMap ψ).length := by
    intro j hj; rw [psum_eq_list _ hW j hj, List.length_flatMap]
  have hWn : W.getD n 0 = Th n := hW n (by omega)
  have key := gap_list ψ f hψ W [2] n r (by omega) (by rw [hWn]; exact hr)
  simp only [List.length_singleton, List.map_singleton, List.sum_singleton, hf2,
    List.singleton_append] at key
  rw [hH n (by omega)]
  rw [← key]
  apply psum_eq_list f hV
  have h1 : psum (fun x => (ψ x).length) (n+1) = psum (fun x => (ψ x).length) n + (ψ (Th n)).length :=
    rfl
  rw [hH (n+1) (by omega), hH n (by omega)] at h1
  have h2 : ((W.take (n+1)).flatMap ψ).length ≤ (W.flatMap ψ).length :=
    (flatMap_prefix ψ (List.take_prefix _ _)).length_le
  simp only [List.length_cons]
  omega


/-! Part 3: the statement's sequences as prefix sums along `Θ` -/

def Rl : ℕ → ℕ
  | 3 => 2
  | 5 => 1
  | _ => 0

def theta : ℕ → List ℕ
  | 0 => [2, 0, 1, 0, 0, 1, 0]
  | 1 => [2, 0, 1, 0, 1, 0]
  | _ => [2, 0, 1, 0]

def tau3 : ℕ → List ℕ
  | 0 => [0, 1, 0, 2, 0, 1, 0]
  | 1 => [0, 1, 0, 2, 0, 1]
  | _ => [0, 1, 0, 2]

def E3 : ℕ → List ℕ
  | 3 => [0, 1, 0, 2]
  | 5 => [0, 1, 0, 1, 0, 2]
  | _ => [0, 1, 0, 0, 1, 0, 2]

def wX : ℕ → ℕ
  | 0 => 2
  | _ => 1

def wY : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | _ => 2

def wM : ℕ → ℕ
  | 1 => 2
  | _ => 1

def wP : ℕ → ℕ
  | 0 => 5
  | 1 => 4
  | _ => 3

lemma sigmaWord_mem (k : ℕ) : ∀ x ∈ sigmaWord k, x = 3 ∨ x = 5 ∨ x = 6 := by
  induction k with
  | zero => intro x hx; simp [sigmaWord] at hx; simp [hx]
  | succ k ih =>
    intro x hx
    simp only [sigmaWord, List.mem_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rcases ih y hy with rfl | rfl | rfl <;> simp [sigma] at hxy <;> omega

lemma tau3_eq (u : List ℕ) : u.flatMap tau3 = ((u.flatMap tau).flatMap tau).flatMap tau := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [List.flatMap_cons, List.flatMap_append, ih]
    congr 1
    rcases x with _ | _ | x <;> rfl

lemma conj_theta (u : List ℕ) : [0, 1, 0] ++ u.flatMap theta = u.flatMap tau3 ++ [0, 1, 0] := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hx : [0, 1, 0] ++ theta x = tau3 x ++ [0, 1, 0] := by rcases x with _ | _ | x <;> rfl
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, hx, List.append_assoc, ih, List.append_assoc]

lemma conj_tau (u : List ℕ) : u.flatMap tau ++ [0] = 0 :: u.flatMap taup := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hx : tau x ++ [0] = [0] ++ taup x := by rcases x with _ | _ | x <;> rfl
    simp only [List.flatMap_cons]
    rw [List.append_assoc, ih,
      show tau x ++ 0 :: u.flatMap taup = (tau x ++ [0]) ++ u.flatMap taup by simp, hx]
    rfl

lemma conj_E3 (s : List ℕ) (hs : ∀ x ∈ s, x = 3 ∨ x = 5 ∨ x = 6) :
    [0, 1, 0, 2] ++ s.flatMap E3 = (s.map Rl).flatMap tau3 ++ [0, 1, 0, 2] := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx : [0, 1, 0, 2] ++ E3 x = tau3 (Rl x) ++ [0, 1, 0, 2] := by
      rcases hs x (by simp) with rfl | rfl | rfl <;> rfl
    simp only [List.flatMap_cons, List.map_cons]
    rw [← List.append_assoc, hx, List.append_assoc, ih (fun y hy => hs y (by simp [hy])),
      List.append_assoc]

lemma sigma_map (s : List ℕ) (hs : ∀ x ∈ s, x = 3 ∨ x = 5 ∨ x = 6) :
    (s.flatMap sigma).map Rl = (s.map Rl).flatMap theta := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx : (sigma x).map Rl = theta (Rl x) := by
      rcases hs x (by simp) with rfl | rfl | rfl <;> rfl
    simp only [List.flatMap_cons, List.map_cons, List.map_append, hx,
      ih (fun y hy => hs y (by simp [hy]))]

lemma diff_map (s : List ℕ) (hs : ∀ x ∈ s, x = 3 ∨ x = 5 ∨ x = 6) :
    s.flatMap diffBlock = (s.flatMap E3).map wY := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx : diffBlock x = (E3 x).map wY := by
      rcases hs x (by simp) with rfl | rfl | rfl <;> rfl
    simp only [List.flatMap_cons, List.map_append, hx, ih (fun y hy => hs y (by simp [hy]))]

lemma Pref_chain {u : List ℕ} (hu : Pref u) : Pref (u.flatMap tau3 ++ [0, 1, 0, 2]) := by
  have h3 := Pref_tau_a (Pref_tau_a (Pref_tau_a hu))
  have e : (((u.flatMap tau ++ [0]).flatMap tau ++ [0]).flatMap tau) ++ [0]
      = ((u.flatMap tau).flatMap tau).flatMap tau ++ [0, 1, 0, 2, 0, 1, 0] := by
    simp [List.flatMap_append, tau]
  rw [e] at h3
  exact Pref_of_prefix h3 ⟨[0, 1, 0], by rw [tau3_eq]; simp⟩

lemma sigma_pref (k : ℕ) : ∃ u, Pref u ∧ (sigmaWord k).map Rl = 2 :: u := by
  induction k with
  | zero => exact ⟨[], ⟨0, List.nil_prefix⟩, rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨u.flatMap tau3 ++ [0, 1, 0], Pref_of_prefix (Pref_chain hu) ⟨[2], by simp⟩, ?_⟩
    show ((sigmaWord k).flatMap sigma).map Rl = _
    rw [sigma_map _ (sigmaWord_mem k), he, List.flatMap_cons, ← conj_theta]
    rfl

/-- The word whose `wY`-image is `yDiffsPrefix k`. -/
def Qw (k : ℕ) : List ℕ := (sigmaWord k).flatMap E3

lemma Qw_pref (k : ℕ) : Pref (Qw k) := by
  obtain ⟨u, hu, he⟩ := sigma_pref k
  have h := conj_E3 _ (sigmaWord_mem k)
  rw [he, List.flatMap_cons] at h
  have h' : Qw k = u.flatMap tau3 ++ [0, 1, 0, 2] := by
    apply List.append_cancel_left (as := [0, 1, 0, 2])
    rw [Qw, h]; simp [tau3]
  rw [h']; exact Pref_chain hu

lemma len_flatMap_ge (s : List ℕ) (f : ℕ → List ℕ) (c : ℕ) (h : ∀ x ∈ s, c ≤ (f x).length) :
    c * s.length ≤ (s.flatMap f).length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    nlinarith

lemma sigmaWord_len (k : ℕ) : k + 1 ≤ (sigmaWord k).length := by
  induction k with
  | zero => simp [sigmaWord]
  | succ k ih =>
    have := len_flatMap_ge (sigmaWord k) sigma 4 (fun x hx => by
      rcases sigmaWord_mem k x hx with rfl | rfl | rfl <;> simp [sigma])
    show k + 2 ≤ ((sigmaWord k).flatMap sigma).length
    omega

lemma Qw_len (k : ℕ) : k < (Qw k).length := by
  have := len_flatMap_ge (sigmaWord k) E3 4 (fun x hx => by
    rcases sigmaWord_mem k x hx with rfl | rfl | rfl <;> simp [E3])
  have := sigmaWord_len k
  unfold Qw; omega

lemma yDiff_eq (n : ℕ) : yDiff n = wY (tl n) := by
  have hl : n < (Qw n).length := Qw_len n
  have e : yDiffsPrefix n = (Qw n).map wY := diff_map _ (sigmaWord_mem n)
  unfold yDiff
  rw [e, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hl, Pref_getD (Qw_pref n) hl]

lemma Y_rec_eq (n : ℕ) : Y_rec n = psum wY n := by
  have : ∀ n, Y_rec n = psum wY n ∧ Y_rec (n+1) = psum wY (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show Y_rec (n+2) = Y_rec (n+1) + yDiff n from rfl, ih.2, yDiff_eq]
      rfl
  exact (this n).1

/-! Complements from gap identities -/

lemma ge_of_strict (L : ℕ → ℕ) (hL : ∀ n, L n < L (n+1)) (n : ℕ) : L 0 + n ≤ L n := by
  induction n with
  | zero => simp
  | succ n ih => have := hL n; omega

lemma compl_of_gap (F L : ℕ → ℕ) (hL0 : L 0 = 0) (hL : ∀ n, L n < L (n+1))
    (hgap : ∀ n r, L n + r < L (n+1) → F (1 + L n + r) = 1 + L n + n + r) :
    (∀ v, 0 < v → (∃ j, 1 ≤ j ∧ L j + j = v) ∨ (∃ i, 1 ≤ i ∧ F i = v)) ∧
    (∀ i j, 1 ≤ i → F i ≠ L j + j) := by
  have hge := ge_of_strict L hL
  have hG : StrictMono (fun j => L j + j) :=
    strictMono_nat_of_lt_succ fun n => by have := hL n; omega
  constructor
  · intro v hv
    have hex : ∃ n, v ≤ L (n+1) + (n+1) := ⟨v, by have := hge (v+1); omega⟩
    set n0 := Nat.find hex with hn0
    have h1 : v ≤ L (n0+1) + (n0+1) := Nat.find_spec hex
    have h2 : L n0 + n0 < v := by
      rcases Nat.eq_zero_or_pos n0 with h | h
      · rw [h, hL0]; omega
      · have := Nat.find_min hex (show n0 - 1 < n0 by omega)
        rw [show n0 - 1 + 1 = n0 by omega] at this; omega
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inl ⟨n0+1, by omega, h.symm⟩
    · right
      have := hgap n0 (v - L n0 - n0 - 1) (by omega)
      exact ⟨1 + L n0 + (v - L n0 - n0 - 1), by omega, by rw [this]; omega⟩
  · intro i j hi
    have hex : ∃ n, i ≤ L (n+1) := ⟨i, by have := hge (i+1); omega⟩
    set n0 := Nat.find hex with hn0
    have h1 : i ≤ L (n0+1) := Nat.find_spec hex
    have h2 : L n0 < i := by
      rcases Nat.eq_zero_or_pos n0 with h | h
      · rw [h, hL0]; omega
      · have := Nat.find_min hex (show n0 - 1 < n0 by omega)
        rw [show n0 - 1 + 1 = n0 by omega] at this; omega
    have hF := hgap n0 (i - 1 - L n0) (by omega)
    rw [show 1 + L n0 + (i - 1 - L n0) = i by omega] at hF
    intro hc
    rcases le_or_gt j n0 with hj | hj
    · have := hG.monotone hj; omega
    · have := hG.monotone (show n0 + 1 ≤ j by omega); omega

/-! The four sequences -/

def Xs (k : ℕ) : ℕ := psum wX k
def Ys (k : ℕ) : ℕ := psum wY k
def Ms (k : ℕ) : ℕ := psum wM k
def Ps (k : ℕ) : ℕ := psum wP k

def L1 (k : ℕ) : ℕ := psum (fun x => (taup x).length) k
def L2 (k : ℕ) : ℕ := psum (fun x => ((taup x).flatMap tau).length) k

lemma Ys_eq (k : ℕ) : Ys k = Xs k + Ms k := by
  have : wY = fun x => wX x + wM x := by funext x; rcases x with _ | _ | x <;> rfl
  rw [Ys, this, psum_add]; rfl

lemma Ps_eq (k : ℕ) : Ps k = Xs k + Ys k := by
  have : wP = fun x => wX x + wY x := by funext x; rcases x with _ | _ | x <;> rfl
  rw [Ps, this, psum_add]; rfl

lemma Ys_L (k : ℕ) : Ys k = L1 k + k := by
  have : wY = fun x => (taup x).length + 1 := by funext x; rcases x with _ | _ | x <;> rfl
  rw [Ys, this, psum_add, psum_one]; rfl

lemma Ps_L (k : ℕ) : Ps k = L2 k + k := by
  have : wP = fun x => ((taup x).flatMap tau).length + 1 := by
    funext x; rcases x with _ | _ | x <;> rfl
  rw [Ps, this, psum_add, psum_one]; rfl

lemma Xs_mono : StrictMono Xs := psum_strictMono _ (fun x => by rcases x with _ | x <;> simp [wX])
lemma Ys_mono : StrictMono Ys :=
  psum_strictMono _ (fun x => by rcases x with _ | _ | x <;> simp [wY])
lemma Ms_mono : StrictMono Ms := psum_strictMono _ (fun x => by rcases x with _ | _ | x <;> simp [wM])
lemma Ps_mono : StrictMono Ps :=
  psum_strictMono _ (fun x => by rcases x with _ | _ | x <;> simp [wP])

lemma Xs_zero : Xs 0 = 0 := rfl
lemma Ys_zero : Ys 0 = 0 := rfl
lemma Ms_zero : Ms 0 = 0 := rfl
lemma Ps_zero : Ps 0 = 0 := rfl

lemma compl_XY :
    (∀ v, 0 < v → (∃ j, 1 ≤ j ∧ Ys j = v) ∨ (∃ i, 1 ≤ i ∧ Xs i = v)) ∧
    (∀ i j, 1 ≤ i → Xs i ≠ Ys j) := by
  have hψ : ∀ x, (taup x).map wX = List.replicate ((taup x).length - 1) 1 ++ [2] := by
    intro x; rcases x with _ | _ | x <;> rfl
  have hP : ∀ u, Pref u → Pref ((2 :: u).flatMap taup) := by
    intro u hu
    have := Pref_tau_a hu
    rw [conj_tau] at this
    rw [List.flatMap_cons]; exact this
  have hL : ∀ n, L1 n < L1 (n+1) := fun n => by
    show L1 n < L1 n + (taup (Th n)).length
    have : 1 ≤ (taup (Th n)).length := by rcases (Th n) with _ | _ | x <;> simp [taup]
    omega
  have h := compl_of_gap Xs L1 rfl hL (fun n r hr => by
    have := gap_Th taup wX hψ rfl hP n r (by
      have : L1 (n+1) = L1 n + (taup (Th n)).length := rfl
      omega)
    exact this)
  simp only [← Ys_L] at h
  exact h

lemma compl_MP :
    (∀ v, 0 < v → (∃ j, 1 ≤ j ∧ Ps j = v) ∨ (∃ i, 1 ≤ i ∧ Ms i = v)) ∧
    (∀ i j, 1 ≤ i → Ms i ≠ Ps j) := by
  have hψ : ∀ x, ((taup x).flatMap tau).map wM
      = List.replicate (((taup x).flatMap tau).length - 1) 1 ++ [2] := by
    intro x; rcases x with _ | _ | x <;> rfl
  have hP : ∀ u, Pref u → Pref ((2 :: u).flatMap (fun x => (taup x).flatMap tau)) := by
    intro u hu
    have := Pref_tau_a hu
    rw [conj_tau] at this
    rw [← List.flatMap_assoc, List.flatMap_cons]; exact Pref_tau this
  have hL : ∀ n, L2 n < L2 (n+1) := fun n => by
    show L2 n < L2 n + ((taup (Th n)).flatMap tau).length
    have : 1 ≤ ((taup (Th n)).flatMap tau).length := by
      rcases (Th n) with _ | _ | x <;> simp [taup, tau]
    omega
  have h := compl_of_gap Ms L2 rfl hL (fun n r hr => by
    have := gap_Th (fun x => (taup x).flatMap tau) wM hψ rfl hP n r (by
      have : L2 (n+1) = L2 n + ((taup (Th n)).flatMap tau).length := rfl
      omega)
    exact this)
  simp only [← Ps_L] at h
  exact h

/-- `Nat.nth` of a predicate enumerated by a strictly increasing function. -/
lemma nth_eq_of_enum (p : ℕ → Prop) (f : ℕ → ℕ) (hf : StrictMono f)
    (hp : ∀ v, p v ↔ ∃ n, f n = v) (n : ℕ) : Nat.nth p n = f n := by
  have hset : setOf p = Set.range f := by ext v; exact hp v
  have hinf : (setOf p).Infinite := by rw [hset]; exact Set.infinite_range_of_injective hf.injective
  have h := Nat.nth_comp_of_strictMono (p := p) (n := n) hf
    (fun k hk => by obtain ⟨m, hm⟩ := (hp k).1 hk; exact ⟨m, hm⟩)
    (fun hfi => absurd hfi hinf)
  have e : (fun i => p (f i)) = fun _ => True := by
    funext i; exact propext ⟨fun _ => trivial, fun _ => (hp _).2 ⟨i, rfl⟩⟩
  rw [e, Nat.nth_true] at h
  exact h.symm

lemma X_rec_eq (k : ℕ) : X_rec k = Xs k := by
  rcases k with _ | n
  · rfl
  · show Nat.nth (fun m => 0 < m ∧ ∀ k : ℕ, 1 ≤ k → Y_rec k ≠ m) n = Xs (n+1)
    refine nth_eq_of_enum _ (fun n => Xs (n+1)) (fun a b h => Xs_mono (by omega)) ?_ n
    intro v
    constructor
    · rintro ⟨hv, hY⟩
      rcases compl_XY.1 v hv with ⟨j, hj, hjv⟩ | ⟨i, hi, hiv⟩
      · exact absurd (by rw [Y_rec_eq]; exact hjv) (hY j hj)
      · exact ⟨i - 1, by rw [show i - 1 + 1 = i by omega]; exact hiv⟩
    · rintro ⟨m, rfl⟩
      refine ⟨?_, ?_⟩
      · have := Xs_mono (show 0 < m + 1 by omega); rw [Xs_zero] at this; exact this
      · intro k hk hc
        rw [Y_rec_eq] at hc
        exact compl_XY.2 (m+1) k (by omega) hc.symm


/-! Part 4: mex properties, queen points, greedy induction -/

lemma Xs_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Xs k := by
  have := Xs_mono (show 0 < k by omega); rwa [Xs_zero] at this

lemma Ms_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Ms k := by
  have := Ms_mono (show 0 < k by omega); rwa [Ms_zero] at this

lemma Xs_lt_Ys {k : ℕ} (hk : 1 ≤ k) : Xs k < Ys k := by
  rw [Ys_eq]; have := Ms_pos hk; omega

lemma mexX (K v : ℕ) (hv : v < Xs K) : ∃ i < K, v = Xs i ∨ v = Ys i := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; rw [Xs_zero] at hv; omega
    · exact h
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · exact ⟨0, hK, Or.inl Xs_zero.symm⟩
  rcases compl_XY.1 v hv0 with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
  · refine ⟨j, ?_, Or.inr rfl⟩
    by_contra h; rw [not_lt] at h
    have := Ys_mono.monotone h; have := Xs_lt_Ys (show 1 ≤ K by omega); omega
  · exact ⟨i, Xs_mono.lt_iff_lt.mp hv, Or.inl rfl⟩

lemma mexM (K v : ℕ) (hv : v < Ms K) : ∃ i < K, v = Ms i ∨ v = Ps i := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; rw [Ms_zero] at hv; omega
    · exact h
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · exact ⟨0, hK, Or.inl Ms_zero.symm⟩
  rcases compl_MP.1 v hv0 with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
  · refine ⟨j, ?_, Or.inr rfl⟩
    by_contra h; rw [not_lt] at h
    have := Ps_mono.monotone h; have := Ps_eq K; have := Ys_eq K; omega
  · exact ⟨i, Ms_mono.lt_iff_lt.mp hv, Or.inl rfl⟩

/-- The four queens of shell `Ys k`, in spiral order. -/
def qpt (k : ℕ) : ℕ → ℤ × ℤ
  | 0 => ((Ys k : ℤ), -(Xs k : ℤ))
  | 1 => ((Xs k : ℤ), (Ys k : ℤ))
  | 2 => (-(Ys k : ℤ), (Xs k : ℤ))
  | _ => (-(Xs k : ℤ), -(Ys k : ℤ))

/-- The partner cells of the same shell, attacked by the queen just before them. -/
def qptN (k : ℕ) : ℕ → ℤ × ℤ
  | 0 => ((Ys k : ℤ), (Xs k : ℤ))
  | 1 => (-(Xs k : ℤ), (Ys k : ℤ))
  | 2 => (-(Ys k : ℤ), -(Xs k : ℤ))
  | _ => ((Xs k : ℤ), -(Ys k : ℤ))

def isQP (p : ℤ × ℤ) : Prop := ∃ k r, r < 4 ∧ p = qpt k r

lemma attacks_iff (p q : ℤ × ℤ) : attacks p q = true ↔
    p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2 := by
  simp [attacks, or_assoc]

lemma qpt_zero (r : ℕ) : qpt 0 r = (0, 0) := by
  rcases r with _ | _ | _ | r <;> simp [qpt, Xs_zero, Ys_zero]

lemma sh_qpt (k r : ℕ) (hr : r < 4) : sh (qpt k r) = Ys k := by
  have := Ys_eq k
  interval_cases r <;> simp only [qpt, sh] <;> omega

def offQ (m X : ℕ) : ℕ → ℕ
  | 0 => m - X
  | 1 => 3*m + 2 - X
  | 2 => 5*m + 4 - X
  | _ => 7*m + 6 - X

def offN (m X : ℕ) : ℕ → ℕ
  | 0 => m + X
  | 1 => 3*m + 2 + X
  | 2 => 5*m + 4 + X
  | _ => 7*m + 6 + X

def idxQ (k r : ℕ) : ℕ := (2*(Ys k - 1)+1)^2 + offQ (Ys k - 1) (Xs k) r
def idxN (k r : ℕ) : ℕ := (2*(Ys k - 1)+1)^2 + offN (Ys k - 1) (Xs k) r

lemma spiral_idxQ {k r : ℕ} (hk : 1 ≤ k) (hr : r < 4) : spiral (idxQ k r) = qpt k r := by
  have hX := Xs_pos hk; have hXY := Xs_lt_Ys hk
  unfold idxQ
  rw [spiral_seg _ _ (by interval_cases r <;> simp only [offQ] <;> omega)]
  interval_cases r <;> simp only [segPt, offQ, qpt] <;> split_ifs <;> simp only [Prod.mk.injEq] <;>
    omega

lemma spiral_idxN {k r : ℕ} (hk : 1 ≤ k) (hr : r < 4) : spiral (idxN k r) = qptN k r := by
  have hX := Xs_pos hk; have hXY := Xs_lt_Ys hk
  unfold idxN
  rw [spiral_seg _ _ (by interval_cases r <;> simp only [offN] <;> omega)]
  interval_cases r <;> simp only [segPt, offN, qptN] <;> split_ifs <;> simp only [Prod.mk.injEq] <;>
    omega

lemma idxQ_lt_idxN {k r : ℕ} (hk : 1 ≤ k) (hr : r < 4) : idxQ k r < idxN k r := by
  have hX := Xs_pos hk; have hXY := Xs_lt_Ys hk
  unfold idxQ idxN
  interval_cases r <;> simp only [offQ, offN] <;> omega

lemma idxQ_lt_r {k r : ℕ} (hk : 1 ≤ k) (hr : r < 3) : idxQ k r < idxQ k (r+1) := by
  have hX := Xs_pos hk; have hXY := Xs_lt_Ys hk
  unfold idxQ
  interval_cases r <;> simp only [offQ] <;> omega

lemma idxQ_lt_next {k : ℕ} (hk : 1 ≤ k) : idxQ k 3 < idxQ (k+1) 0 := by
  apply lt_of_sh_lt
  rw [spiral_idxQ hk (by norm_num), spiral_idxQ (by omega) (by norm_num), sh_qpt _ _ (by norm_num),
    sh_qpt _ _ (by norm_num)]
  exact Ys_mono (by omega)

lemma exists_idx (k r : ℕ) (hr : r < 4) : ∃ q, spiral q = qpt k r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, by rw [qpt_zero]; rfl⟩
  · exact ⟨idxQ k r, spiral_idxQ hk hr⟩

/-- Queens of an older shell do not attack the queens of a newer one. -/
lemma noattack_old {k k' r r' : ℕ} (hk : k' < k) (hr : r < 4) (hr' : r' < 4) :
    attacks (qpt k' r') (qpt k r) = false := by
  have e1 := Ys_eq k; have e2 := Ys_eq k'; have e3 := Ps_eq k; have e4 := Ps_eq k'
  have h1 := Xs_mono hk; have h2 := Ys_mono hk; have h3 := Ms_mono hk; have h4 := Ps_mono hk
  have hX := Xs_pos (show 1 ≤ k by omega); have hM := Ms_pos (show 1 ≤ k by omega)
  have h5 : Xs k ≠ Ys k' := by
    rcases Nat.eq_zero_or_pos k' with h | h
    · subst h; rw [Ys_zero]; omega
    · exact compl_XY.2 k k' (by omega)
  have h6 : Ms k ≠ Ps k' := by
    rcases Nat.eq_zero_or_pos k' with h | h
    · subst h; rw [Ps_zero]; omega
    · exact compl_MP.2 k k' (by omega)
  rw [Bool.eq_false_iff]; intro h; rw [attacks_iff] at h
  interval_cases r <;> interval_cases r' <;> simp only [qpt] at h <;> omega

/-- The four queens of one shell do not attack each other. -/
lemma noattack_same {k r r' : ℕ} (hk : 1 ≤ k) (hr : r < 4) (hr' : r' < 4) (hne : r ≠ r') :
    attacks (qpt k r') (qpt k r) = false := by
  have hX := Xs_pos hk; have hXY := Xs_lt_Ys hk
  rw [Bool.eq_false_iff]; intro h; rw [attacks_iff] at h
  interval_cases r <;> interval_cases r' <;> simp only [qpt] at h <;> omega

lemma attack_rowcol (x y : ℤ) (i : ℕ)
    (h : x.natAbs = Xs i ∨ x.natAbs = Ys i ∨ y.natAbs = Xs i ∨ y.natAbs = Ys i) :
    ∃ r < 4, attacks (qpt i r) (x, y) = true := by
  have hc : x = Xs i ∨ x = -(Xs i : ℤ) ∨ x = Ys i ∨ x = -(Ys i : ℤ) ∨
      y = Xs i ∨ y = -(Xs i : ℤ) ∨ y = Ys i ∨ y = -(Ys i : ℤ) := by omega
  rcases hc with h | h | h | h | h | h | h | h <;>
  first
  | exact ⟨0, by norm_num, by rw [attacks_iff]; simp only [qpt]; omega⟩
  | exact ⟨1, by norm_num, by rw [attacks_iff]; simp only [qpt]; omega⟩
  | exact ⟨2, by norm_num, by rw [attacks_iff]; simp only [qpt]; omega⟩
  | exact ⟨3, by norm_num, by rw [attacks_iff]; simp only [qpt]; omega⟩

lemma attack_diag (x y : ℤ) (i : ℕ)
    (h : (x+y).natAbs = Ms i ∨ (x+y).natAbs = Ps i ∨ (x-y).natAbs = Ms i ∨ (x-y).natAbs = Ps i) :
    ∃ r < 4, attacks (qpt i r) (x, y) = true := by
  have e1 := Ys_eq i; have e2 := Ps_eq i
  have hc : x + y = Ms i ∨ x + y = -(Ms i : ℤ) ∨ x + y = Ps i ∨ x + y = -(Ps i : ℤ) ∨
      x - y = Ms i ∨ x - y = -(Ms i : ℤ) ∨ x - y = Ps i ∨ x - y = -(Ps i : ℤ) := by omega
  rcases hc with h | h | h | h | h | h | h | h <;>
  first
  | exact ⟨0, by norm_num, by rw [attacks_iff]; simp only [qpt]; omega⟩
  | exact ⟨1, by norm_num, by rw [attacks_iff]; simp only [qpt]; omega⟩
  | exact ⟨2, by norm_num, by rw [attacks_iff]; simp only [qpt]; omega⟩
  | exact ⟨3, by norm_num, by rw [attacks_iff]; simp only [qpt]; omega⟩

lemma sh_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ sh (spiral N) := by
  rcases decomp N with h | ⟨m, i, hi, rfl⟩
  · omega
  · rw [sh_spiral_lt m i hi]; omega

/-- The eight cells of shell `Ys k` with coordinate magnitudes `{Xs k, Ys k}`. -/
lemma eight_cells {N k : ℕ} (hk : 1 ≤ k) {x y : ℤ} (hp : spiral N = (x, y))
    (hmin : min x.natAbs y.natAbs = Xs k) (hmax : max x.natAbs y.natAbs = Ys k)
    (hQ : ¬ isQP (spiral N)) :
    ∃ q < N, isQP (spiral q) ∧ attacks (spiral q) (spiral N) = true := by
  have hX := Xs_pos hk; have hXY := Xs_lt_Ys hk
  have h2 : (x.natAbs = Xs k ∧ y.natAbs = Ys k) ∨ (x.natAbs = Ys k ∧ y.natAbs = Xs k) := by
    omega
  have hq : ∀ r < 4, (x, y) = qpt k r → False := fun r hr h => hQ ⟨k, r, hr, hp.trans h⟩
  have hn : ∀ r < 4, (x, y) = qptN k r →
      ∃ q < N, isQP (spiral q) ∧ attacks (spiral q) (spiral N) = true := by
    intro r hr h
    have hN : N = idxN k r := spiral_inj (by rw [hp, spiral_idxN hk hr, h])
    refine ⟨idxQ k r, hN ▸ idxQ_lt_idxN hk hr, ⟨k, r, hr, spiral_idxQ hk hr⟩, ?_⟩
    rw [spiral_idxQ hk hr, hp, h, attacks_iff]
    interval_cases r <;> simp [qpt, qptN]
  rcases h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
  rcases Int.natAbs_eq x with ex | ex <;> rcases Int.natAbs_eq y with ey | ey <;>
  rw [hx] at ex <;> rw [hy] at ey <;> subst ex ey <;>
  first
  | exact (hq 0 (by norm_num) rfl).elim
  | exact (hq 1 (by norm_num) rfl).elim
  | exact (hq 2 (by norm_num) rfl).elim
  | exact (hq 3 (by norm_num) rfl).elim
  | exact hn 0 (by norm_num) rfl
  | exact hn 1 (by norm_num) rfl
  | exact hn 2 (by norm_num) rfl
  | exact hn 3 (by norm_num) rfl

/-- Greedy step, negative half: a non-queen cell is attacked by an earlier queen. -/
lemma attacked_of_not {N : ℕ} (hN : 1 ≤ N) (hQ : ¬ isQP (spiral N)) :
    ∃ q < N, isQP (spiral q) ∧ attacks (spiral q) (spiral N) = true := by
  have hm1 := sh_pos hN
  rcases hp : spiral N with ⟨x, y⟩
  have hsh : sh (spiral N) = max x.natAbs y.natAbs := by rw [hp]; rfl
  rw [hp] at hQ
  rw [← hp]
  have old : ∀ i, Ys i < sh (spiral N) → (∃ r < 4, attacks (qpt i r) (x, y) = true) →
      ∃ q < N, isQP (spiral q) ∧ attacks (spiral q) (spiral N) = true := by
    rintro i hi ⟨r, hr, ha⟩
    obtain ⟨q, hq⟩ := exists_idx i r hr
    refine ⟨q, lt_of_sh_lt ?_, ⟨i, r, hr, hq⟩, by rw [hq, hp]; exact ha⟩
    rw [hq, sh_qpt i r hr]; exact hi
  have mexcase : ∀ K, (∀ i < K, Ys i < sh (spiral N)) →
      (min x.natAbs y.natAbs < Xs K ∨
        max x.natAbs y.natAbs - min x.natAbs y.natAbs < Ms K) →
      ∃ q < N, isQP (spiral q) ∧ attacks (spiral q) (spiral N) = true := by
    intro K hK h
    rcases h with h | h
    · obtain ⟨i, hi, hv⟩ := mexX K _ h
      exact old i (hK i hi) (attack_rowcol x y i (by omega))
    · obtain ⟨i, hi, hv⟩ := mexM K _ h
      exact old i (hK i hi) (attack_diag x y i (by omega))
  have hge : ∀ n, n ≤ Ys n := fun n => Ys_mono.id_le n
  have hex : ∃ k, sh (spiral N) < Ys (k+1) := ⟨sh (spiral N), by have := hge (sh (spiral N) + 1); omega⟩
  set k := Nat.find hex with hkdef
  have hk1 : sh (spiral N) < Ys (k+1) := Nat.find_spec hex
  have hk0 : Ys k ≤ sh (spiral N) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Ys_zero]; omega
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [show k - 1 + 1 = k by omega] at this; omega
  rcases lt_or_eq_of_le hk0 with hlt | heq
  · apply mexcase (k+1) (fun i hi => lt_of_le_of_lt (Ys_mono.monotone (by omega)) hlt)
    have := Ys_eq (k+1); omega
  · by_cases h : min x.natAbs y.natAbs < Xs k ∨
        max x.natAbs y.natAbs - min x.natAbs y.natAbs < Ms k
    · exact mexcase k (fun i hi => heq ▸ Ys_mono hi) h
    · simp only [not_or, not_lt] at h
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, Ys_zero] at heq; omega
        · exact h0
      have := Ys_eq k
      exact eight_cells hk hp (by omega) (by omega) (by rw [hp]; exact hQ)

/-- Greedy step, positive half: no earlier queen attacks a queen cell. -/
lemma noattack_of_QP {N q : ℕ} (hN : 1 ≤ N) (hQ : isQP (spiral N)) (hq : q < N)
    (hqQ : isQP (spiral q)) : attacks (spiral q) (spiral N) = false := by
  obtain ⟨k, r, hr, hk⟩ := hQ
  obtain ⟨k', r', hr', hk'⟩ := hqQ
  have hsh := sh_mono hq.le
  rw [hk, hk', sh_qpt _ _ hr, sh_qpt _ _ hr'] at hsh
  have hkk : k' ≤ k := Ys_mono.le_iff_le.mp hsh
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, qpt_zero] at hk
      have := spiral_inj (hk.trans spiral_zero.symm); omega
    · exact h
  rw [hk, hk']
  rcases lt_or_eq_of_le hkk with hlt | rfl
  · exact noattack_old hlt hr hr'
  · by_cases hrr : r = r'
    · subst hrr; have := spiral_inj (hk.trans hk'.symm); omega
    · exact noattack_same hk1 hr hr' hrr

lemma queens_mem (N : ℕ) : ∀ k, k ∈ queensUpTo N ↔ k ≤ N ∧ isQP (spiral k) := by
  induction N with
  | zero =>
    intro k; simp only [queensUpTo, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨le_rfl, 0, 0, by norm_num, by rw [qpt_zero]; rfl⟩
    · rintro ⟨h, _⟩; omega
  | succ N ih =>
    intro k
    have hall : (queensUpTo N).all (fun k => !attacks (spiral k) (spiral (N + 1))) = true ↔
        isQP (spiral (N+1)) := by
      rw [List.all_eq_true]
      constructor
      · intro h
        by_contra hQ
        obtain ⟨q, hq, hqQ, ha⟩ := attacked_of_not (by omega) hQ
        have := h q ((ih q).2 ⟨by omega, hqQ⟩)
        simp [ha] at this
      · intro hQ q hq
        obtain ⟨hqN, hqQ⟩ := (ih q).1 hq
        simp [noattack_of_QP (by omega) hQ (by omega) hqQ]
    simp only [queensUpTo]
    split_ifs with h
    · rw [List.mem_append, ih, List.mem_singleton]
      have := hall.1 h
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨le_rfl, this⟩
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h1 with h1 | rfl
        · exact Or.inl ⟨by omega, h2⟩
        · exact Or.inr rfl
    · rw [ih]
      have := mt hall.2 h
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h1 with h1 | rfl
        · exact ⟨by omega, h2⟩
        · exact absurd h2 this

lemma isQueen_iff (N : ℕ) : isQueen N = true ↔ isQP (spiral N) := by
  simp [isQueen, queens_mem]

/-! Part 5: enumeration and the final identity -/

def enumQ (j : ℕ) : ℕ := if j = 0 then 0 else idxQ ((j-1)/4 + 1) ((j-1) % 4)

lemma enumQ_spec (k r : ℕ) (hr : r < 4) : enumQ (4*k + r + 1) = idxQ (k+1) r := by
  unfold enumQ; rw [if_neg (by omega)]; congr 1 <;> omega

lemma enumQ_mono : StrictMono enumQ := by
  apply strictMono_nat_of_lt_succ
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [show (0:ℕ) + 1 = 4*0 + 0 + 1 by rfl, enumQ_spec 0 0 (by norm_num)]
    simp only [enumQ, if_pos, idxQ]; positivity
  · obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ j = 4*k + r + 1 :=
      ⟨(j-1)/4, (j-1)%4, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [enumQ_spec k r hr]
    rcases (by omega : r < 3 ∨ r = 3) with h | rfl
    · rw [show 4*k + r + 1 + 1 = 4*k + (r+1) + 1 by ring, enumQ_spec k (r+1) (by omega)]
      exact idxQ_lt_r (by omega) h
    · rw [show 4*k + 3 + 1 + 1 = 4*(k+1) + 0 + 1 by ring, enumQ_spec (k+1) 0 (by norm_num)]
      exact idxQ_lt_next (by omega)

lemma range_enumQ (v : ℕ) : isQP (spiral v) ↔ ∃ j, enumQ j = v := by
  constructor
  · rintro ⟨k, r, hr, hk⟩
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; rw [qpt_zero] at hk
      exact ⟨0, by rw [spiral_inj (hk.trans spiral_zero.symm)]; rfl⟩
    · refine ⟨4*(k-1) + r + 1, ?_⟩
      rw [enumQ_spec _ _ hr, show k - 1 + 1 = k by omega]
      exact spiral_inj ((spiral_idxQ h hr).trans hk.symm)
  · rintro ⟨j, rfl⟩
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; exact ⟨0, 0, by norm_num, by rw [qpt_zero]; rfl⟩
    · obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ j = 4*k + r + 1 :=
        ⟨(j-1)/4, (j-1)%4, Nat.mod_lt _ (by norm_num), by omega⟩
      rw [enumQ_spec k r hr]
      exact ⟨k+1, r, hr, spiral_idxQ (by omega) hr⟩

theorem main_proof :
    ∀ n : ℕ, A275919 n + X_rec (n + 1) = 4 * Y_rec (n + 1) ^ 2 + Y_rec (n + 1) := by
  intro n
  have h1 : A275919 n = idxQ (n+1) 2 := by
    unfold A275919 A273059
    rw [nth_eq_of_enum (fun k => isQueen k = true) enumQ enumQ_mono
      (fun v => by rw [isQueen_iff]; exact range_enumQ v) (4*n+3),
      show 4*n+3 = 4*n+2+1 by ring, enumQ_spec n 2 (by norm_num)]
  rw [h1, X_rec_eq, Y_rec_eq]
  have hX := Xs_lt_Ys (show 1 ≤ n+1 by omega)
  change idxQ (n+1) 2 + Xs (n+1) = 4 * Ys (n+1) ^ 2 + Ys (n+1)
  simp only [idxQ, offQ]
  obtain ⟨m, hm⟩ : ∃ m, Ys (n+1) = m+1 := ⟨Ys (n+1) - 1, by omega⟩
  rw [hm] at hX ⊢
  rw [show m + 1 - 1 = m by omega, add_assoc, Nat.sub_add_cancel (by omega)]
  ring

end OMA.S_oeis_a275919

theorem OMA.solution : type_of% @OMA.S_oeis_a275919.main := OMA.S_oeis_a275919.main_proof
