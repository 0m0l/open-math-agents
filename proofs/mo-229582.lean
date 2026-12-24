import OMAStatements.S_mo_229582
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229582.main := by
  intro H _ _ _ N₁ N₂ K h1 h2 p1 p2 k1 k2 N
  have hNs : N.IsSymmetric := h1.add h2
  have hNp : ∀ x : H, 0 ≤ @inner ℝ H _ x (N x) := by
    intro x
    simp only [N, LinearMap.add_apply, inner_add_right]
    exact add_nonneg (p1 x) (p2 x)
  have m1 : ∀ x, x ∈ K → N₁ x = 0 := by
    intro x hx; rw [← k1] at hx; exact hx
  have m2 : ∀ x, x ∈ K → N₂ x = 0 := by
    intro x hx; rw [← k2] at hx; exact hx
  have zero : ∀ (T : H →ₗ[ℝ] H), T.IsSymmetric → (∀ x : H, 0 ≤ @inner ℝ H _ x (T x)) →
      ∀ x, @inner ℝ H _ x (T x) = 0 → T x = 0 := by
    intro T hs hp x hx
    have key : ∀ t : ℝ, 0 ≤ (@inner ℝ H _ (T x) (T (T x))) * (t * t) + (2 * @inner ℝ H _ (T x) (T x)) * t + 0 := by
      intro t
      have := hp (x + t • T x)
      have e : @inner ℝ H _ x (T (T x)) = @inner ℝ H _ (T x) (T x) := (hs x (T x)).symm
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hx, e] at this
      nlinarith
    have d := discrim_le_zero key
    simp only [discrim, mul_zero, sub_zero] at d
    have : @inner ℝ H _ (T x) (T x) = 0 := by
      have := sq_nonneg (2 * @inner ℝ H _ (T x) (T x))
      have h0 : (2 * @inner ℝ H _ (T x) (T x))^2 = 0 := le_antisymm d this
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      linarith
    exact inner_self_eq_zero.1 this
  have hker : LinearMap.ker N = K := by
    ext x
    constructor
    · intro hx
      have hx' : N x = 0 := hx
      have : @inner ℝ H _ x (N₁ x) + @inner ℝ H _ x (N₂ x) = 0 := by
        rw [← inner_add_right, ← LinearMap.add_apply]
        change @inner ℝ H _ x (N x) = 0
        rw [hx', inner_zero_right]
      have h0 : @inner ℝ H _ x (N₁ x) = 0 := by linarith [p1 x, p2 x]
      rw [← k1]; exact zero N₁ h1 p1 x h0
    · intro hx
      change N₁ x + N₂ x = 0
      rw [m1 x hx, m2 x hx, add_zero]
  have hrange : LinearMap.range N = Kᗮ := by
    have : (LinearMap.range N)ᗮ = K := by
      rw [hNs.orthogonal_range, hker]
    rw [← this, Submodule.orthogonal_orthogonal]
  have h1K : ∀ g, -N₁ g ∈ Kᗮ := by
    intro g
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [inner_neg_right, ← h1 u g, m1 u hu, inner_zero_left, neg_zero]
  refine ⟨hNs, hNp, hker, fun f => by rw [hrange], fun g => ⟨h1K g, ?_, ?_, ?_⟩⟩
  · have := h1K g
    rw [← hrange] at this
    obtain ⟨g₂, hg⟩ := this
    refine ⟨g₂ + g, g₂, by abel, ?_, hg⟩
    have : N₁ g₂ + N₂ g₂ = -N₁ g := hg
    rw [map_add, add_right_comm, this, neg_add_cancel]
  · intro a b c d e1 s1 e2 s2
    have ha : a = b + g := by rw [← e1]; abel
    have hc : c = d + g := by rw [← e2]; abel
    have hd : d - b = c - a := by rw [ha, hc]; abel
    refine ⟨?_, hd⟩
    rw [← hker]
    change N (c - a) = 0
    have : N (d - b) = 0 := by
      have t1 : N b = -N₁ g := by
        rw [ha, map_add] at s1
        change N₁ b + N₂ b = -N₁ g
        rw [eq_neg_iff_add_eq_zero, add_right_comm]; exact s1
      have t2 : N d = -N₁ g := by
        rw [hc, map_add] at s2
        change N₁ d + N₂ d = -N₁ g
        rw [eq_neg_iff_add_eq_zero, add_right_comm]; exact s2
      rw [map_sub, t1, t2, sub_self]
    rw [← hd]; exact this
  · intro a b e
    have expand : ∀ (T : H →ₗ[ℝ] H), T.IsSymmetric → ∀ x h : H,
        @inner ℝ H _ (x+h) (T (x+h)) = @inner ℝ H _ x (T x) + 2 * @inner ℝ H _ h (T x) + @inner ℝ H _ h (T h) := by
      intro T hs x h
      have e : @inner ℝ H _ x (T h) = @inner ℝ H _ h (T x) := by
        rw [← hs x h, real_inner_comm]
      simp only [map_add, inner_add_left, inner_add_right, e]; ring
    have diff : ∀ u₁ u₂ : H, u₁ - u₂ = g →
        @inner ℝ H _ u₁ (N₁ u₁) + @inner ℝ H _ u₂ (N₂ u₂) =
        @inner ℝ H _ a (N₁ a) + @inner ℝ H _ b (N₂ b) + 2 * @inner ℝ H _ (u₁ - a) (N₁ a + N₂ b)
          + @inner ℝ H _ (u₁ - a) (N (u₁ - a)) := by
      intro u v huv
      have hv : v = b + (u - a) := by
        have : v = u - g := by rw [← huv]; abel
        rw [this, ← e]; abel
      have hu : u = a + (u - a) := by abel
      conv_lhs => rw [hv]; arg 1; rw [hu]
      rw [← hu, show u = a + (u - a) from hu, add_sub_cancel_left, expand N₁ h1, expand N₂ h2]
      simp only [N, LinearMap.add_apply, inner_add_right]; ring
    constructor
    · intro s u v huv
      rw [diff u v huv, s, inner_zero_right]
      linarith [hNp (u - a)]
    · intro hmin
      set w := N₁ a + N₂ b with hw
      have key : ∀ t : ℝ, 0 ≤ (@inner ℝ H _ w (N w)) * (t * t) + (2 * @inner ℝ H _ w w) * t + 0 := by
        intro t
        have huv : (a + t • w) - (b + t • w) = g := by rw [← e]; abel
        have := hmin _ _ huv
        rw [diff _ _ huv] at this
        simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right] at this
        nlinarith
      have d := discrim_le_zero key
      simp only [discrim, mul_zero, sub_zero] at d
      have h0 : (2 * @inner ℝ H _ w w)^2 = 0 := le_antisymm d (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      exact inner_self_eq_zero.1 (by linarith : @inner ℝ H _ w w = 0)
