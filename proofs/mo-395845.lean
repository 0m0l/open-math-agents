import OMAStatements.S_mo_395845

/-!
# Every hyperbolic group has property RD (mo-395845)

Proof (after Haagerup and de la Harpe). For nonnegative `f, g, h` on `G` and `x = y z`, let
`p = ⌊(|y| + |x| - |z|) / 2⌋`, `a` a point at distance `p` on a geodesic from `1` to `y`,
`b = a⁻¹ y`, `c = a⁻¹ x`. Then `|a| + |b| = |y|`, and by the four-point condition
`|a| + |c| ≤ |x| + D` and `|b| + |c| ≤ |z| + D`. The map `(y, z) ↦ (a, b, c)` is injective, so
`Σ f(y) g(z) h(yz) ≤ Σ F(a,b) G(b,c) H(a,c) ≤ ‖F‖ ‖G‖ ‖H‖` (Cauchy-Schwarz twice), with
`F = f(ab)(1+|a|)(1+|b|)`, `G = g(b⁻¹c)/(1+|b|)`, `H = h(ac)/(1+|a|)`. The fibres are counted
with the four-point condition (points at a given distance in an almost geodesic set lie in a
ball of bounded radius) and `Σ 1/(1+q)² ≤ 2`. This gives RD with `s = 5/2` for the word length
of the generating set in which `G` is hyperbolic, and then for any other finite generating set.
-/

namespace MO395845

open OMA.S_mo_395845

section Word

variable {G : Type*} [Group G] (S : Set G)

def IsW (w : List G) : Prop := ∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S

lemma isW_append {w₁ w₂ : List G} (h₁ : IsW S w₁) (h₂ : IsW S w₂) : IsW S (w₁ ++ w₂) := by
  intro s hs
  rcases List.mem_append.1 hs with h | h
  · exact h₁ s h
  · exact h₂ s h

lemma isW_inv {w : List G} (h : IsW S w) : IsW S (w.map (fun x => x⁻¹)).reverse := by
  intro s hs
  rw [List.mem_reverse, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rcases h t ht with h1 | h1
  · right; simpa using h1
  · left; exact h1

lemma exists_word (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, IsW S w ∧ w.prod = g := by
  have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨[x], ?_, by simp⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs; left; exact hx
  | one => exact ⟨[], by intro s hs; simp at hs, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w₁, h₁, rfl⟩ := hx
    obtain ⟨w₂, h₂, rfl⟩ := hy
    exact ⟨w₁ ++ w₂, isW_append S h₁ h₂, by simp⟩
  | inv x _ hx =>
    obtain ⟨w, h, rfl⟩ := hx
    exact ⟨_, isW_inv S h, (List.prod_inv_reverse w).symm⟩

lemma wl_spec (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, w.length = wordLength S g ∧ IsW S w ∧ w.prod = g := by
  obtain ⟨w, hw, hp⟩ := exists_word S hS g
  have hne : {n : ℕ | ∃ w : List G, w.length = n ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧
      w.prod = g}.Nonempty := ⟨_, w, rfl, hw, hp⟩
  exact Nat.sInf_mem hne

lemma wl_le {w : List G} (hw : IsW S w) : wordLength S w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw, rfl⟩

lemma wl_mul (hS : Subgroup.closure S = ⊤) (x y : G) :
    wordLength S (x * y) ≤ wordLength S x + wordLength S y := by
  obtain ⟨w₁, l₁, h₁, rfl⟩ := wl_spec S hS x
  obtain ⟨w₂, l₂, h₂, rfl⟩ := wl_spec S hS y
  have := wl_le S (isW_append S h₁ h₂)
  simp only [List.prod_append, List.length_append] at this
  omega

lemma wl_inv_le (hS : Subgroup.closure S = ⊤) (x : G) :
    wordLength S x⁻¹ ≤ wordLength S x := by
  obtain ⟨w, l, h, rfl⟩ := wl_spec S hS x
  have := wl_le S (isW_inv S h)
  rw [← List.prod_inv_reverse] at this
  simpa [l] using this

lemma wl_inv (hS : Subgroup.closure S = ⊤) (x : G) :
    wordLength S x⁻¹ = wordLength S x :=
  le_antisymm (wl_inv_le S hS x) (by simpa using wl_inv_le S hS x⁻¹)

lemma wl_one : wordLength S (1 : G) = 0 := by
  have := wl_le S (w := []) (by intro s hs; simp at hs)
  simpa using this

lemma wl_prefix (hS : Subgroup.closure S = ⊤) (y : G) (p : ℕ) : ∃ a : G, p ≤ wordLength S y →
    wordLength S a = p ∧ wordLength S (a⁻¹ * y) = wordLength S y - p := by
  obtain ⟨w, l, h, hy⟩ := wl_spec S hS y
  refine ⟨(w.take p).prod, fun hp => ?_⟩
  have h1 : IsW S (w.take p) := fun s hs => h s (List.mem_of_mem_take hs)
  have h2 : IsW S (w.drop p) := fun s hs => h s (List.mem_of_mem_drop hs)
  have e : ((w.take p).prod)⁻¹ * y = (w.drop p).prod := by
    rw [← hy, ← List.prod_take_mul_prod_drop w p, inv_mul_cancel_left]
  have l1 := wl_le S h1
  have l2 := wl_le S h2
  rw [List.length_take, min_eq_left (by omega)] at l1
  rw [List.length_drop] at l2
  have tri := wl_mul S hS ((w.take p).prod) (((w.take p).prod)⁻¹ * y)
  rw [mul_inv_cancel_left] at tri
  rw [e] at tri ⊢
  constructor <;> omega

lemma ball_finite (hS : Subgroup.closure S = ⊤) (hSf : S.Finite) (r : ℕ) :
    {x : G | wordLength S x ≤ r}.Finite := by
  induction r with
  | zero =>
    apply Set.Finite.subset (Set.finite_singleton (1 : G))
    intro x hx
    obtain ⟨w, l, h, rfl⟩ := wl_spec S hS x
    simp only [Set.mem_ofPred_eq, nonpos_iff_eq_zero] at hx
    rw [hx, List.length_eq_zero_iff] at l
    simp [l]
  | succ r ih =>
    have hT : (S ∪ S⁻¹).Finite := hSf.union hSf.inv
    apply Set.Finite.subset (ih.union (hT.mul ih))
    intro x hx
    obtain ⟨w, l, h, rfl⟩ := wl_spec S hS x
    cases w with
    | nil => left; simp [wl_one]
    | cons s w' =>
      right
      rw [List.prod_cons]
      refine Set.mul_mem_mul ?_ ?_
      · rcases h s (by simp) with h1 | h1
        · left; exact h1
        · right; exact h1
      · have := wl_le S (fun t ht => h t (List.mem_cons_of_mem s ht))
        simp only [List.length_cons, Set.mem_ofPred_eq] at l hx
        show wordLength S w'.prod ≤ r
        omega

lemma uniform_bound (hS : Subgroup.closure S = ⊤) (hSf : S.Finite) (R : ℕ) :
    ∃ N : ℕ, ∀ (V : Finset G) (v₀ : G), (∀ v ∈ V, wordLength S (v₀⁻¹ * v) ≤ R) →
      V.card ≤ N := by
  refine ⟨(ball_finite S hS hSf R).toFinset.card, fun V v₀ hV => ?_⟩
  apply Finset.card_le_card_of_injOn (fun v => v₀⁻¹ * v)
  · intro v hv
    simpa using hV v hv
  · intro a _ b _ hab
    simpa using hab

lemma wl_le_mul_of_gen (T : Set G) (hT : Subgroup.closure T = ⊤) (M : ℕ)
    (hM : ∀ t ∈ T, wordLength S t ≤ M) (hS : Subgroup.closure S = ⊤) (x : G) :
    wordLength S x ≤ M * wordLength T x := by
  obtain ⟨w, l, h, rfl⟩ := wl_spec T hT x
  rw [← l]
  clear l
  induction w with
  | nil => simp [wl_one]
  | cons t w ih =>
    have h1 : wordLength S t ≤ M := by
      rcases h t (by simp) with h2 | h2
      · exact hM t h2
      · rw [← wl_inv S hS t]; exact hM _ h2
    have h3 := ih (fun s hs => h s (List.mem_cons_of_mem t hs))
    rw [List.prod_cons, List.length_cons]
    have := wl_mul S hS t w.prod
    rw [Nat.mul_succ]
    omega

end Word

end MO395845

namespace MO395845

section Geo

variable {G : Type*} [Group G] (L : G → ℕ) (D₀ : ℕ)

/-- integer form of the 4-point condition at the base point 1 -/
def Hyp : Prop := ∀ x y z : G,
  ((L x : ℤ) + L z - L (x⁻¹ * z) ≤ (L x : ℤ) + L y - L (x⁻¹ * y) + D₀) ∨
  ((L y : ℤ) + L z - L (y⁻¹ * z) ≤ (L x : ℤ) + L y - L (x⁻¹ * y) + D₀)

variable {L D₀}

lemma diam (hyp : Hyp L D₀) (x a a' : G) (p E : ℕ) (ha : L a = p) (ha' : L a' = p)
    (h1 : L a + L (a⁻¹ * x) ≤ L x + E) (h2 : L a' + L (a'⁻¹ * x) ≤ L x + E) :
    L (a⁻¹ * a') ≤ E + D₀ := by
  have := hyp a a' x
  omega

lemma tripod (hyp : Hyp L D₀) (y x a : G) (p : ℕ) (ha : L a = p)
    (hb : L (a⁻¹ * y) = L y - p) (hp : p ≤ L y)
    (hsym : L (x⁻¹ * y) = L (y⁻¹ * x)) (htri : L (y⁻¹ * x) ≤ L y + L x)
    (h2p : 2 * p ≤ L y + L x - L (y⁻¹ * x)) :
    L a + L (a⁻¹ * x) ≤ L x + D₀ := by
  have := hyp a x y
  omega

lemma card_le_of_diam (R N : ℕ)
    (hN : ∀ (V : Finset G) (v₀ : G), (∀ v ∈ V, L (v₀⁻¹ * v) ≤ R) → V.card ≤ N)
    (V : Finset G) (hd : ∀ v ∈ V, ∀ v' ∈ V, L (v⁻¹ * v') ≤ R) : V.card ≤ N := by
  rcases V.eq_empty_or_nonempty with h | ⟨v₀, hv₀⟩
  · simp [h]
  · exact hN V v₀ (fun v hv => hd v₀ hv₀ v hv)

lemma fib_count (hyp : Hyp L D₀) (N₀ : ℕ)
    (hN : ∀ (V : Finset G) (v₀ : G), (∀ v ∈ V, L (v₀⁻¹ * v) ≤ 0 + D₀) → V.card ≤ N₀)
    (y : G) (V : Finset G) (hV : ∀ a ∈ V, L a + L (a⁻¹ * y) = L y) :
    V.card ≤ (L y + 1) * N₀ := by
  classical
  have hmaps : (V : Set G).MapsTo L (Finset.range (L y + 1)) := by
    intro a ha
    have := hV a ha
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ q ∈ Finset.range (L y + 1), (V.filter (fun a => L a = q)).card
      ≤ ∑ q ∈ Finset.range (L y + 1), N₀ := by
        apply Finset.sum_le_sum
        intro q _
        apply card_le_of_diam (0 + D₀) N₀ hN
        intro v hv v' hv'
        simp only [Finset.mem_filter] at hv hv'
        exact diam hyp y v v' q 0 hv.2 hv'.2 (by have := hV v hv.1; omega)
          (by have := hV v' hv'.1; omega)
    _ = (L y + 1) * N₀ := by simp

lemma inv_sq_sum (M : ℕ) :
    ∑ q ∈ Finset.range M, (1 / (1 + (q : ℝ))) ^ 2 ≤ 2 - 2 / ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have key : (1 / (1 + (M : ℝ))) ^ 2 ≤ 2 / ((M : ℝ) + 1) - 2 / (((M + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      rw [div_pow, one_pow, div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma fib_weight (hyp : Hyp L D₀) (x : G) (E N : ℕ)
    (hN : ∀ (V : Finset G) (v₀ : G), (∀ v ∈ V, L (v₀⁻¹ * v) ≤ E + D₀) → V.card ≤ N)
    (V : Finset G) (hV : ∀ a ∈ V, L a + L (a⁻¹ * x) ≤ L x + E) :
    ∑ a ∈ V, (1 / (1 + (L a : ℝ))) ^ 2 ≤ 2 * (N : ℝ) := by
  classical
  have hmaps : (V : Set G).MapsTo L (Finset.range (L x + E + 1)) := by
    intro a ha
    have := hV a ha
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ q ∈ Finset.range (L x + E + 1), ∑ a ∈ V with L a = q, (1 / (1 + (L a : ℝ))) ^ 2
      = ∑ q ∈ Finset.range (L x + E + 1),
          ((V.filter (fun a => L a = q)).card : ℝ) * (1 / (1 + (q : ℝ))) ^ 2 := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_congr rfl (g := fun _ => (1 / (1 + (q : ℝ))) ^ 2)]
        · simp
        · intro a ha
          simp only [Finset.mem_filter] at ha
          rw [ha.2]
    _ ≤ ∑ q ∈ Finset.range (L x + E + 1), (N : ℝ) * (1 / (1 + (q : ℝ))) ^ 2 := by
        apply Finset.sum_le_sum
        intro q _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_le_of_diam (E + D₀) N hN _ (by
          intro v hv v' hv'
          simp only [Finset.mem_filter] at hv hv'
          exact diam hyp x v v' q E hv.2 hv'.2 (hV v hv.1) (hV v' hv'.1))
    _ = (N : ℝ) * ∑ q ∈ Finset.range (L x + E + 1), (1 / (1 + (q : ℝ))) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := inv_sq_sum (L x + E + 1)
        have h2 : (0 : ℝ) ≤ 2 / (((L x + E + 1 : ℕ) : ℝ) + 1) := by positivity
        linarith
    _ = 2 * (N : ℝ) := by ring

end Geo

section LW

lemma loomis_whitney {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (F : α → β → ℝ) (Gf : β → γ → ℝ) (H : α → γ → ℝ)
    (_hF : ∀ a b, 0 ≤ F a b) (_hG : ∀ b c, 0 ≤ Gf b c) (hH : ∀ a c, 0 ≤ H a c) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b * Gf b c * H a c ≤
      Real.sqrt (∑ a ∈ A, ∑ b ∈ B, F a b ^ 2) * Real.sqrt (∑ b ∈ B, ∑ c ∈ C, Gf b c ^ 2) *
        Real.sqrt (∑ a ∈ A, ∑ c ∈ C, H a c ^ 2) := by
  set u : α → ℝ := fun a => Real.sqrt (∑ b ∈ B, F a b ^ 2) with hu
  set v : γ → ℝ := fun c => Real.sqrt (∑ b ∈ B, Gf b c ^ 2) with hv
  have hu0 : ∀ a, 0 ≤ u a := fun a => Real.sqrt_nonneg _
  have hv0 : ∀ c, 0 ≤ v c := fun c => Real.sqrt_nonneg _
  have step1 : ∀ a c, ∑ b ∈ B, F a b * Gf b c ≤ u a * v c := fun a c =>
    Real.sum_mul_le_sqrt_mul_sqrt B (fun b => F a b) (fun b => Gf b c)
  have e1 : ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b * Gf b c * H a c =
      ∑ a ∈ A, ∑ c ∈ C, H a c * ∑ b ∈ B, F a b * Gf b c := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [e1]
  have hU : ∑ a ∈ A, u a ^ 2 = ∑ a ∈ A, ∑ b ∈ B, F a b ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hu, Real.sq_sqrt (Finset.sum_nonneg (fun b _ => sq_nonneg _))]
  have hV : ∑ c ∈ C, v c ^ 2 = ∑ b ∈ B, ∑ c ∈ C, Gf b c ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [hv, Real.sq_sqrt (Finset.sum_nonneg (fun b _ => sq_nonneg _))]
  set w : α → ℝ := fun a => Real.sqrt (∑ c ∈ C, H a c ^ 2) with hw
  have hW : ∑ a ∈ A, w a ^ 2 = ∑ a ∈ A, ∑ c ∈ C, H a c ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hw, Real.sq_sqrt (Finset.sum_nonneg (fun b _ => sq_nonneg _))]
  calc ∑ a ∈ A, ∑ c ∈ C, H a c * ∑ b ∈ B, F a b * Gf b c
      ≤ ∑ a ∈ A, ∑ c ∈ C, H a c * (u a * v c) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro c _
        exact mul_le_mul_of_nonneg_left (step1 a c) (hH a c)
    _ = ∑ a ∈ A, u a * ∑ c ∈ C, H a c * v c := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        ring
    _ ≤ ∑ a ∈ A, u a * (w a * Real.sqrt (∑ c ∈ C, v c ^ 2)) := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (hu0 a)
        exact Real.sum_mul_le_sqrt_mul_sqrt C (fun c => H a c) v
    _ = (∑ a ∈ A, u a * w a) * Real.sqrt (∑ c ∈ C, v c ^ 2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        ring
    _ ≤ (Real.sqrt (∑ a ∈ A, u a ^ 2) * Real.sqrt (∑ a ∈ A, w a ^ 2)) *
          Real.sqrt (∑ c ∈ C, v c ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact Real.sum_mul_le_sqrt_mul_sqrt A u w
    _ = _ := by
        rw [hU, hV, hW]
        ring

/-- change of variables `c ↦ a * c` in a sum of a nonnegative function supported in `X` -/
lemma sum_mul_left_le {G : Type*} [Group G] (a : G) (C X : Finset G) (φ : G → ℝ)
    (h0 : ∀ x, 0 ≤ φ x) (hX : ∀ x ∉ X, φ x = 0) :
    ∑ c ∈ C, φ (a * c) ≤ ∑ x ∈ X, φ x := by
  classical
  have e : ∑ c ∈ C, φ (a * c) = ∑ x ∈ C.image (fun c => a * c), φ x := by
    rw [Finset.sum_image]
    intro c _ c' _ h
    simpa using h
  rw [e]
  calc ∑ x ∈ C.image (fun c => a * c), φ x ≤ ∑ x ∈ C.image (fun c => a * c) ∪ X, φ x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => h0 x)
    _ = ∑ x ∈ X, φ x := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        exact hX x hx

end LW

end MO395845

namespace MO395845

section Core

variable {G : Type*} [Group G]

/-- the decomposition `(y, z) ↦ (a, b, c)` with `y = a b`, `z = b⁻¹ c`, `y z = a c` -/
def sig (L : G → ℕ) (pre : G → ℕ → G) (q : G × G) : G × G × G :=
  (pre q.1 ((L q.1 + L (q.1 * q.2) - L q.2) / 2),
   (pre q.1 ((L q.1 + L (q.1 * q.2) - L q.2) / 2))⁻¹ * q.1,
   (pre q.1 ((L q.1 + L (q.1 * q.2) - L q.2) / 2))⁻¹ * (q.1 * q.2))

theorem core (L : G → ℕ) (D₀ N₀ N₁ : ℕ) (hyp : Hyp L D₀)
    (hmul : ∀ x y, L (x * y) ≤ L x + L y) (hinv : ∀ x, L x⁻¹ = L x)
    (hpre : ∀ (y : G) (p : ℕ), ∃ a : G, p ≤ L y → L a = p ∧ L (a⁻¹ * y) = L y - p)
    (hN₀ : ∀ (V : Finset G) (v₀ : G), (∀ v ∈ V, L (v₀⁻¹ * v) ≤ 0 + D₀) → V.card ≤ N₀)
    (hN₁ : ∀ (V : Finset G) (v₀ : G), (∀ v ∈ V, L (v₀⁻¹ * v) ≤ (D₀ + 1) + D₀) → V.card ≤ N₁)
    (f g h : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (Y Z X : Finset G) (hfY : ∀ y ∉ Y, f y = 0) (hgZ : ∀ z ∉ Z, g z = 0)
    (hhX : ∀ x ∉ X, h x = 0) :
    ∑ y ∈ Y, ∑ z ∈ Z, f y * g z * h (y * z) ≤
      Real.sqrt (N₀ * ∑ y ∈ Y, f y ^ 2 * (1 + (L y : ℝ)) ^ 5) *
      Real.sqrt (2 * N₁ * ∑ z ∈ Z, g z ^ 2) * Real.sqrt (2 * N₁ * ∑ x ∈ X, h x ^ 2) := by
  classical
  choose pre hpre' using hpre
  let F : G → G → ℝ := fun a b =>
    if L a + L b = L (a * b) then f (a * b) * ((1 + (L a : ℝ)) * (1 + (L b : ℝ))) else 0
  let Gf : G → G → ℝ := fun b c =>
    if L b + L c ≤ L (b⁻¹ * c) + (D₀ + 1) then g (b⁻¹ * c) / (1 + (L b : ℝ)) else 0
  let H : G → G → ℝ := fun a c =>
    if L a + L c ≤ L (a * c) + (D₀ + 1) then h (a * c) / (1 + (L a : ℝ)) else 0
  have hF0 : ∀ a b, 0 ≤ F a b := by
    intro a b; simp only [F]; split_ifs
    · exact mul_nonneg (hf _) (by positivity)
    · exact le_refl 0
  have hG0 : ∀ b c, 0 ≤ Gf b c := by
    intro b c; simp only [Gf]; split_ifs
    · exact div_nonneg (hg _) (by positivity)
    · exact le_refl 0
  have hH0 : ∀ a c, 0 ≤ H a c := by
    intro a c; simp only [H]; split_ifs
    · exact div_nonneg (hh _) (by positivity)
    · exact le_refl 0
  let Φ : G × G × G → ℝ := fun t => F t.1 t.2.1 * Gf t.2.1 t.2.2 * H t.1 t.2.2
  have hΦ0 : ∀ t, 0 ≤ Φ t := fun t => mul_nonneg (mul_nonneg (hF0 _ _) (hG0 _ _)) (hH0 _ _)
  -- termwise identity
  have hterm : ∀ y z : G, f y * g z * h (y * z) = Φ (sig L pre (y, z)) := by
    intro y z
    set p := (L y + L (y * z) - L z) / 2 with hp
    set a := pre y p with ha
    have hz : L z ≤ L y + L (y * z) := by
      have := hmul y⁻¹ (y * z)
      rw [inv_mul_cancel_left, hinv] at this
      exact this
    have hx : L (y * z) ≤ L y + L z := hmul y z
    have hpk : p ≤ L y := by omega
    obtain ⟨hLa, hLb⟩ := hpre' y p hpk
    rw [← ha] at hLa hLb
    have hyz : y⁻¹ * (y * z) = z := by group
    have hsym : L ((y * z)⁻¹ * y) = L (y⁻¹ * (y * z)) := by
      rw [← hinv (y⁻¹ * (y * z))]; congr 1; group
    have htri : L (y⁻¹ * (y * z)) ≤ L y + L (y * z) := by rw [hyz]; exact hz
    have h2p : 2 * p ≤ L y + L (y * z) - L (y⁻¹ * (y * z)) := by rw [hyz]; omega
    have hc := tripod hyp y (y * z) a p hLa hLb hpk hsym htri h2p
    have e1 : a * (a⁻¹ * y) = y := mul_inv_cancel_left a y
    have e2 : (a⁻¹ * y)⁻¹ * (a⁻¹ * (y * z)) = z := by group
    have e3 : a * (a⁻¹ * (y * z)) = y * z := mul_inv_cancel_left a (y * z)
    have c1 : L a + L (a⁻¹ * y) = L (a * (a⁻¹ * y)) := by rw [e1]; omega
    have c2 : L (a⁻¹ * y) + L (a⁻¹ * (y * z)) ≤
        L ((a⁻¹ * y)⁻¹ * (a⁻¹ * (y * z))) + (D₀ + 1) := by
      rw [e2]; omega
    have c3 : L a + L (a⁻¹ * (y * z)) ≤ L (a * (a⁻¹ * (y * z))) + (D₀ + 1) := by
      rw [e3]; omega
    have hσyz : sig L pre (y, z) = (a, a⁻¹ * y, a⁻¹ * (y * z)) := rfl
    rw [hσyz]
    have c1' : L a + L (a⁻¹ * y) = L y := by rw [e1] at c1; exact c1
    have c2' : L (a⁻¹ * y) + L (a⁻¹ * (y * z)) ≤ L z + (D₀ + 1) := by rw [e2] at c2; exact c2
    have c3' : L a + L (a⁻¹ * (y * z)) ≤ L (y * z) + (D₀ + 1) := by rw [e3] at c3; exact c3
    simp only [Φ, F, Gf, H, e1, e2, e3]
    rw [if_pos c1', if_pos c2', if_pos c3']
    have h1 : (0 : ℝ) < 1 + (L a : ℝ) := by positivity
    have h2 : (0 : ℝ) < 1 + (L (a⁻¹ * y) : ℝ) := by positivity
    field_simp
  have step1 : ∑ y ∈ Y, ∑ z ∈ Z, f y * g z * h (y * z) = ∑ q ∈ Y ×ˢ Z, Φ (sig L pre q) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro z _
    exact hterm y z
  have hinj : Set.InjOn (sig L pre) ↑(Y ×ˢ Z) := by
    rintro ⟨y, z⟩ _ ⟨y', z'⟩ _ hq
    simp only [sig, Prod.mk.injEq] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    rw [h1] at h2 h3
    have hy : y = y' := mul_left_cancel h2
    subst hy
    have h4 : y * z = y * z' := mul_left_cancel h3
    rw [mul_left_cancel h4]
  let W : Finset G := (Y ×ˢ Z).image (fun q => (sig L pre q).1) ∪
    (Y ×ˢ Z).image (fun q => (sig L pre q).2.1) ∪ (Y ×ˢ Z).image (fun q => (sig L pre q).2.2)
  have hsub : (Y ×ˢ Z).image (sig L pre) ⊆ W ×ˢ W ×ˢ W := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
    simp only [Finset.mem_product, W, Finset.mem_union, Finset.mem_image]
    have hq' := Finset.mem_product.1 hq
    exact ⟨Or.inl (Or.inl ⟨q, hq', rfl⟩), Or.inl (Or.inr ⟨q, hq', rfl⟩), Or.inr ⟨q, hq', rfl⟩⟩
  have step23 : ∑ q ∈ Y ×ˢ Z, Φ (sig L pre q) ≤
      ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, F a b * Gf b c * H a c := by
    rw [← Finset.sum_image hinj]
    calc ∑ t ∈ (Y ×ˢ Z).image (sig L pre), Φ t ≤ ∑ t ∈ W ×ˢ W ×ˢ W, Φ t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hΦ0 t)
      _ = ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, F a b * Gf b c * H a c := by
          rw [Finset.sum_product]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_product]
  have step5 := loomis_whitney W W W F Gf H hF0 hG0 hH0
  -- bound for F
  have bF : ∑ a ∈ W, ∑ b ∈ W, F a b ^ 2 ≤ N₀ * ∑ y ∈ Y, f y ^ 2 * (1 + (L y : ℝ)) ^ 5 := by
    let φ : G → G → ℝ := fun a y => if L a + L (a⁻¹ * y) = L y then
      (f y * ((1 + (L a : ℝ)) * (1 + (L (a⁻¹ * y) : ℝ)))) ^ 2 else 0
    have hφ0 : ∀ a y, 0 ≤ φ a y := by
      intro a y; simp only [φ]; split_ifs
      · positivity
      · exact le_refl 0
    have hφY : ∀ a, ∀ y ∉ Y, φ a y = 0 := by
      intro a y hy; simp only [φ, hfY y hy]; split_ifs <;> simp
    have eF : ∀ a b, F a b ^ 2 = φ a (a * b) := by
      intro a b
      simp only [F, φ, inv_mul_cancel_left]
      split_ifs <;> simp
    calc ∑ a ∈ W, ∑ b ∈ W, F a b ^ 2 ≤ ∑ a ∈ W, ∑ y ∈ Y, φ a y := by
          apply Finset.sum_le_sum; intro a _
          rw [Finset.sum_congr rfl (fun b _ => eF a b)]
          exact sum_mul_left_le a W Y (φ a) (hφ0 a) (hφY a)
      _ = ∑ y ∈ Y, ∑ a ∈ W, φ a y := Finset.sum_comm
      _ ≤ ∑ y ∈ Y, (N₀ : ℝ) * (f y ^ 2 * (1 + (L y : ℝ)) ^ 5) := by
          apply Finset.sum_le_sum; intro y _
          set V := W.filter (fun a => L a + L (a⁻¹ * y) = L y) with hV
          have hcard : V.card ≤ (L y + 1) * N₀ :=
            fib_count hyp N₀ hN₀ y V (fun a ha => (Finset.mem_filter.1 ha).2)
          have e : ∑ a ∈ W, φ a y = ∑ a ∈ V,
              (f y * ((1 + (L a : ℝ)) * (1 + (L (a⁻¹ * y) : ℝ)))) ^ 2 := by
            rw [hV, Finset.sum_filter]
          rw [e]
          calc ∑ a ∈ V, (f y * ((1 + (L a : ℝ)) * (1 + (L (a⁻¹ * y) : ℝ)))) ^ 2
              ≤ ∑ a ∈ V, f y ^ 2 * (1 + (L y : ℝ)) ^ 4 := by
                apply Finset.sum_le_sum; intro a ha
                have hP := (Finset.mem_filter.1 ha).2
                have k1 : (1 + (L a : ℝ)) ≤ 1 + (L y : ℝ) := by
                  have : L a ≤ L y := by omega
                  have : (L a : ℝ) ≤ L y := by exact_mod_cast this
                  linarith
                have k2 : (1 + (L (a⁻¹ * y) : ℝ)) ≤ 1 + (L y : ℝ) := by
                  have : L (a⁻¹ * y) ≤ L y := by omega
                  have : (L (a⁻¹ * y) : ℝ) ≤ L y := by exact_mod_cast this
                  linarith
                have k3 : (1 + (L a : ℝ)) * (1 + (L (a⁻¹ * y) : ℝ)) ≤ (1 + (L y : ℝ)) ^ 2 := by
                  rw [sq]; exact mul_le_mul k1 k2 (by positivity) (by positivity)
                have k4 : ((1 + (L a : ℝ)) * (1 + (L (a⁻¹ * y) : ℝ))) ^ 2 ≤
                    ((1 + (L y : ℝ)) ^ 2) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) k3 2
                rw [mul_pow]
                calc f y ^ 2 * ((1 + (L a : ℝ)) * (1 + (L (a⁻¹ * y) : ℝ))) ^ 2
                    ≤ f y ^ 2 * ((1 + (L y : ℝ)) ^ 2) ^ 2 :=
                      mul_le_mul_of_nonneg_left k4 (sq_nonneg _)
                  _ = f y ^ 2 * (1 + (L y : ℝ)) ^ 4 := by ring
            _ = (V.card : ℝ) * (f y ^ 2 * (1 + (L y : ℝ)) ^ 4) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((L y + 1) * N₀ : ℕ) : ℝ) * (f y ^ 2 * (1 + (L y : ℝ)) ^ 4) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact_mod_cast hcard
            _ = (N₀ : ℝ) * (f y ^ 2 * (1 + (L y : ℝ)) ^ 5) := by
                push_cast; ring
      _ = N₀ * ∑ y ∈ Y, f y ^ 2 * (1 + (L y : ℝ)) ^ 5 := by rw [Finset.mul_sum]
  -- bound for Gf
  have bG : ∑ b ∈ W, ∑ c ∈ W, Gf b c ^ 2 ≤ 2 * N₁ * ∑ z ∈ Z, g z ^ 2 := by
    let ψ : G → G → ℝ := fun b z => if L b + L (b * z) ≤ L z + (D₀ + 1) then
      (g z / (1 + (L b : ℝ))) ^ 2 else 0
    have hψ0 : ∀ b z, 0 ≤ ψ b z := by
      intro b z; simp only [ψ]; split_ifs
      · positivity
      · exact le_refl 0
    have hψZ : ∀ b, ∀ z ∉ Z, ψ b z = 0 := by
      intro b z hz; simp only [ψ, hgZ z hz]; split_ifs <;> simp
    have eG : ∀ b c, Gf b c ^ 2 = ψ b (b⁻¹ * c) := by
      intro b c
      simp only [Gf, ψ, mul_inv_cancel_left]
      split_ifs <;> simp
    calc ∑ b ∈ W, ∑ c ∈ W, Gf b c ^ 2 ≤ ∑ b ∈ W, ∑ z ∈ Z, ψ b z := by
          apply Finset.sum_le_sum; intro b _
          rw [Finset.sum_congr rfl (fun c _ => eG b c)]
          exact sum_mul_left_le b⁻¹ W Z (ψ b) (hψ0 b) (hψZ b)
      _ = ∑ z ∈ Z, ∑ b ∈ W, ψ b z := Finset.sum_comm
      _ ≤ ∑ z ∈ Z, 2 * (N₁ : ℝ) * g z ^ 2 := by
          apply Finset.sum_le_sum; intro z _
          set V := W.filter (fun b => L b + L (b * z) ≤ L z + (D₀ + 1)) with hV
          have e : ∑ b ∈ W, ψ b z = g z ^ 2 * ∑ b ∈ V, (1 / (1 + (L b : ℝ))) ^ 2 := by
            rw [hV, Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            simp only [ψ]
            split_ifs
            · ring
            · ring
          have e2 : ∑ b ∈ V, (1 / (1 + (L b : ℝ))) ^ 2 =
              ∑ u ∈ V.image (fun b => b⁻¹), (1 / (1 + (L u : ℝ))) ^ 2 := by
            rw [Finset.sum_image (fun b _ b' _ hb => inv_injective hb)]
            apply Finset.sum_congr rfl; intro b _
            rw [hinv]
          have hw := fib_weight hyp z (D₀ + 1) N₁ hN₁ (V.image (fun b => b⁻¹)) (by
            intro u hu
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hu
            have := (Finset.mem_filter.1 hb).2
            rw [hinv, inv_inv]
            exact this)
          rw [e, e2]
          calc g z ^ 2 * ∑ u ∈ V.image (fun b => b⁻¹), (1 / (1 + (L u : ℝ))) ^ 2
              ≤ g z ^ 2 * (2 * N₁) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
            _ = 2 * (N₁ : ℝ) * g z ^ 2 := by ring
      _ = 2 * N₁ * ∑ z ∈ Z, g z ^ 2 := by rw [Finset.mul_sum]
  -- bound for H
  have bH : ∑ a ∈ W, ∑ c ∈ W, H a c ^ 2 ≤ 2 * N₁ * ∑ x ∈ X, h x ^ 2 := by
    let χ : G → G → ℝ := fun a x => if L a + L (a⁻¹ * x) ≤ L x + (D₀ + 1) then
      (h x / (1 + (L a : ℝ))) ^ 2 else 0
    have hχ0 : ∀ a x, 0 ≤ χ a x := by
      intro a x; simp only [χ]; split_ifs
      · positivity
      · exact le_refl 0
    have hχX : ∀ a, ∀ x ∉ X, χ a x = 0 := by
      intro a x hx; simp only [χ, hhX x hx]; split_ifs <;> simp
    have eH : ∀ a c, H a c ^ 2 = χ a (a * c) := by
      intro a c
      simp only [H, χ, inv_mul_cancel_left]
      split_ifs <;> simp
    calc ∑ a ∈ W, ∑ c ∈ W, H a c ^ 2 ≤ ∑ a ∈ W, ∑ x ∈ X, χ a x := by
          apply Finset.sum_le_sum; intro a _
          rw [Finset.sum_congr rfl (fun c _ => eH a c)]
          exact sum_mul_left_le a W X (χ a) (hχ0 a) (hχX a)
      _ = ∑ x ∈ X, ∑ a ∈ W, χ a x := Finset.sum_comm
      _ ≤ ∑ x ∈ X, 2 * (N₁ : ℝ) * h x ^ 2 := by
          apply Finset.sum_le_sum; intro x _
          set V := W.filter (fun a => L a + L (a⁻¹ * x) ≤ L x + (D₀ + 1)) with hV
          have e : ∑ a ∈ W, χ a x = h x ^ 2 * ∑ a ∈ V, (1 / (1 + (L a : ℝ))) ^ 2 := by
            rw [hV, Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            simp only [χ]
            split_ifs
            · ring
            · ring
          have hw := fib_weight hyp x (D₀ + 1) N₁ hN₁ V (fun a ha => (Finset.mem_filter.1 ha).2)
          rw [e]
          calc h x ^ 2 * ∑ a ∈ V, (1 / (1 + (L a : ℝ))) ^ 2
              ≤ h x ^ 2 * (2 * N₁) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
            _ = 2 * (N₁ : ℝ) * h x ^ 2 := by ring
      _ = 2 * N₁ * ∑ x ∈ X, h x ^ 2 := by rw [Finset.mul_sum]
  calc ∑ y ∈ Y, ∑ z ∈ Z, f y * g z * h (y * z)
      = ∑ q ∈ Y ×ˢ Z, Φ (sig L pre q) := step1
    _ ≤ ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, F a b * Gf b c * H a c := step23
    _ ≤ _ := step5
    _ ≤ _ := by
        apply mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt bF) (Real.sqrt_le_sqrt bG)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt bH)
          (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Core

end MO395845

namespace MO395845

open OMA.S_mo_395845

section Final

variable {G : Type*} [Group G]

lemma conv_bound (L : G → ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hcore : ∀ (f g h : G → ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) →
      ∀ (Y Z X : Finset G), (∀ y ∉ Y, f y = 0) → (∀ z ∉ Z, g z = 0) → (∀ x ∉ X, h x = 0) →
      ∑ y ∈ Y, ∑ z ∈ Z, f y * g z * h (y * z) ≤
        K * Real.sqrt (∑ y ∈ Y, f y ^ 2 * (1 + (L y : ℝ)) ^ 5) *
          Real.sqrt (∑ z ∈ Z, g z ^ 2) * Real.sqrt (∑ x ∈ X, h x ^ 2))
    (f ξ : MonoidAlgebra ℂ G) :
    l2Norm (f * ξ) ≤
      K * Real.sqrt (∑ y ∈ f.coeff.support, ‖f.coeff y‖ ^ 2 * (1 + (L y : ℝ)) ^ 5) *
        l2Norm ξ := by
  classical
  set X := (f * ξ).coeff.support with hX
  set Y := f.coeff.support with hY
  set Z := ξ.coeff.support with hZ
  let φ : G → ℝ := fun y => ‖f.coeff y‖
  let ψ : G → ℝ := fun z => ‖ξ.coeff z‖
  let χ : G → ℝ := fun x => ‖(f * ξ).coeff x‖
  have hφY : ∀ y ∉ Y, φ y = 0 := by
    intro y hy; simp only [φ]; rw [Finsupp.notMem_support_iff.1 hy, norm_zero]
  have hψZ : ∀ z ∉ Z, ψ z = 0 := by
    intro z hz; simp only [ψ]; rw [Finsupp.notMem_support_iff.1 hz, norm_zero]
  have hχX : ∀ x ∉ X, χ x = 0 := by
    intro x hx; simp only [χ]; rw [Finsupp.notMem_support_iff.1 hx, norm_zero]
  have hpt : ∀ x, χ x ≤ ∑ y ∈ Y, φ y * ψ (y⁻¹ * x) := by
    intro x
    simp only [χ, φ, ψ]
    rw [MonoidAlgebra.coeff_mul_apply_left]
    unfold Finsupp.sum
    calc ‖∑ a ∈ f.coeff.support, f.coeff a * ξ.coeff (a⁻¹ * x)‖
        ≤ ∑ a ∈ f.coeff.support, ‖f.coeff a * ξ.coeff (a⁻¹ * x)‖ := norm_sum_le _ _
      _ = ∑ a ∈ f.coeff.support, ‖f.coeff a‖ * ‖ξ.coeff (a⁻¹ * x)‖ := by
          apply Finset.sum_congr rfl; intro a _; rw [norm_mul]
  have hQ : ∑ x ∈ X, χ x ^ 2 ≤ ∑ y ∈ Y, ∑ z ∈ Z, φ y * ψ z * χ (y * z) := by
    calc ∑ x ∈ X, χ x ^ 2 = ∑ x ∈ X, χ x * χ x := by
          apply Finset.sum_congr rfl; intro x _; ring
      _ ≤ ∑ x ∈ X, χ x * ∑ y ∈ Y, φ y * ψ (y⁻¹ * x) := by
          apply Finset.sum_le_sum; intro x _
          exact mul_le_mul_of_nonneg_left (hpt x) (norm_nonneg _)
      _ = ∑ y ∈ Y, ∑ x ∈ X, φ y * ψ (y⁻¹ * x) * χ x := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          ring
      _ ≤ ∑ y ∈ Y, ∑ z ∈ Z, φ y * ψ z * χ (y * z) := by
          apply Finset.sum_le_sum; intro y _
          let θ : G → ℝ := fun z => φ y * ψ z * χ (y * z)
          have e : ∀ x, φ y * ψ (y⁻¹ * x) * χ x = θ (y⁻¹ * x) := by
            intro x; simp only [θ, mul_inv_cancel_left]
          rw [Finset.sum_congr rfl (fun x _ => e x)]
          apply sum_mul_left_le y⁻¹ X Z θ
          · intro z; simp only [θ, φ, ψ, χ]; positivity
          · intro z hz; simp only [θ]; rw [hψZ z hz]; ring
  have hc := hcore φ ψ χ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) Y Z X hφY hψZ hχX
  have hA : 0 ≤ K * Real.sqrt (∑ y ∈ Y, φ y ^ 2 * (1 + (L y : ℝ)) ^ 5) *
      Real.sqrt (∑ z ∈ Z, ψ z ^ 2) := by positivity
  set q := Real.sqrt (∑ x ∈ X, χ x ^ 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = ∑ x ∈ X, χ x ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun x _ => sq_nonneg _))
  have key : q ^ 2 ≤ (K * Real.sqrt (∑ y ∈ Y, φ y ^ 2 * (1 + (L y : ℝ)) ^ 5) *
      Real.sqrt (∑ z ∈ Z, ψ z ^ 2)) * q := by
    rw [hqq]; exact hQ.trans hc
  have final : q ≤ K * Real.sqrt (∑ y ∈ Y, φ y ^ 2 * (1 + (L y : ℝ)) ^ 5) *
      Real.sqrt (∑ z ∈ Z, ψ z ^ 2) := by
    rcases hq0.lt_or_eq with hpos | hzero
    · have := key
      rw [sq] at this
      exact le_of_mul_le_mul_right this hpos
    · rw [← hzero]; exact hA
  exact final

end Final

end MO395845

open OMA.S_mo_395845 MO395845

theorem OMA.solution : type_of% @OMA.S_mo_395845.main := by
  intro G _ hG T hT
  obtain ⟨S, hS, δ, hδ⟩ := hG
  have hSf : (S : Set G).Finite := S.finite_toSet
  have hmul := wl_mul (S : Set G) hS
  have hinv := wl_inv (S : Set G) hS
  have hpre := wl_prefix (S : Set G) hS
  have hyp : Hyp (wordLength (S : Set G)) ⌈2 * δ⌉₊ := by
    intro x y z
    have h1 := hδ x y z 1
    simp only [gromovProduct, wordDist, mul_one, hinv] at h1
    have hD : 2 * δ ≤ (⌈2 * δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := min_le_iff.1 (show min
      (((wordLength (S : Set G) x : ℝ) + wordLength (S : Set G) z -
          wordLength (S : Set G) (x⁻¹ * z)) / 2)
      (((wordLength (S : Set G) y : ℝ) + wordLength (S : Set G) z -
          wordLength (S : Set G) (y⁻¹ * z)) / 2) ≤
      ((wordLength (S : Set G) x : ℝ) + wordLength (S : Set G) y -
          wordLength (S : Set G) (x⁻¹ * y)) / 2 + δ by linarith)
    rcases h2 with h3 | h3
    · left
      have h4 : (((wordLength (S : Set G) x : ℤ) + wordLength (S : Set G) z -
          wordLength (S : Set G) (x⁻¹ * z) : ℤ) : ℝ) ≤
          (((wordLength (S : Set G) x : ℤ) + wordLength (S : Set G) y -
          wordLength (S : Set G) (x⁻¹ * y) + (⌈2 * δ⌉₊ : ℕ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h4
    · right
      have h4 : (((wordLength (S : Set G) y : ℤ) + wordLength (S : Set G) z -
          wordLength (S : Set G) (y⁻¹ * z) : ℤ) : ℝ) ≤
          (((wordLength (S : Set G) x : ℤ) + wordLength (S : Set G) y -
          wordLength (S : Set G) (x⁻¹ * y) + (⌈2 * δ⌉₊ : ℕ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h4
  obtain ⟨N₀, hN₀⟩ := uniform_bound (S : Set G) hS hSf (0 + ⌈2 * δ⌉₊)
  obtain ⟨N₁, hN₁⟩ := uniform_bound (S : Set G) hS hSf (⌈2 * δ⌉₊ + 1 + ⌈2 * δ⌉₊)
  have hcore := core (wordLength (S : Set G)) ⌈2 * δ⌉₊ N₀ N₁ hyp hmul hinv hpre hN₀ hN₁
  set K : ℝ := Real.sqrt N₀ * Real.sqrt (2 * N₁) * Real.sqrt (2 * N₁) with hKdef
  have hK : 0 ≤ K := by positivity
  have hcore' : ∀ (f g h : G → ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) →
      ∀ (Y Z X : Finset G), (∀ y ∉ Y, f y = 0) → (∀ z ∉ Z, g z = 0) → (∀ x ∉ X, h x = 0) →
      ∑ y ∈ Y, ∑ z ∈ Z, f y * g z * h (y * z) ≤
        K * Real.sqrt (∑ y ∈ Y, f y ^ 2 * (1 + (wordLength (S : Set G) y : ℝ)) ^ 5) *
          Real.sqrt (∑ z ∈ Z, g z ^ 2) * Real.sqrt (∑ x ∈ X, h x ^ 2) := by
    intro f g h hf hg hh Y Z X hfY hgZ hhX
    have := hcore f g h hf hg hh Y Z X hfY hgZ hhX
    rw [Real.sqrt_mul (Nat.cast_nonneg N₀),
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 * N₁ by positivity) (∑ z ∈ Z, g z ^ 2),
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 * N₁ by positivity) (∑ x ∈ X, h x ^ 2)] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hKdef]; ring
  -- comparison of the word lengths of S and T
  set M : ℕ := ∑ t ∈ T, wordLength (S : Set G) t with hM
  have hMt : ∀ t ∈ (T : Set G), wordLength (S : Set G) t ≤ M := by
    intro t ht
    exact Finset.single_le_sum (f := fun t => wordLength (S : Set G) t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_coe.1 ht)
  have hcmp : ∀ x : G, wordLength (S : Set G) x ≤ M * wordLength (T : Set G) x :=
    wl_le_mul_of_gen (S : Set G) (T : Set G) hT M hMt hS
  refine ⟨K * Real.sqrt ((1 + (M : ℝ)) ^ 5), 5 / 2, fun f ξ => ?_⟩
  have h1 := conv_bound (wordLength (S : Set G)) K hK hcore' f ξ
  have h2 : Real.sqrt (∑ y ∈ f.coeff.support,
      ‖f.coeff y‖ ^ 2 * (1 + (wordLength (S : Set G) y : ℝ)) ^ 5) ≤
      Real.sqrt ((1 + (M : ℝ)) ^ 5) *
        sobolevNorm (fun g => (wordLength (T : Set G) g : ℝ)) (5 / 2) f := by
    simp only [sobolevNorm]
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [show (2 : ℝ) * (5 / 2) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (1 + (wordLength (S : Set G) y : ℝ)) ≤
        (1 + (M : ℝ)) * (1 + (wordLength (T : Set G) y : ℝ)) := by
      have h3 : (wordLength (S : Set G) y : ℝ) ≤ (M : ℝ) * wordLength (T : Set G) y := by
        exact_mod_cast hcmp y
      have h4 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have h5 : (0 : ℝ) ≤ wordLength (T : Set G) y := Nat.cast_nonneg _
      nlinarith
    calc ‖f.coeff y‖ ^ 2 * (1 + (wordLength (S : Set G) y : ℝ)) ^ 5
        ≤ ‖f.coeff y‖ ^ 2 * ((1 + (M : ℝ)) * (1 + (wordLength (T : Set G) y : ℝ))) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 5) (sq_nonneg _)
      _ = (1 + (M : ℝ)) ^ 5 * (‖f.coeff y‖ ^ 2 * (1 + (wordLength (T : Set G) y : ℝ)) ^ 5) := by
          ring
  have hl : 0 ≤ l2Norm ξ := Real.sqrt_nonneg _
  calc l2Norm (f * ξ)
      ≤ K * Real.sqrt (∑ y ∈ f.coeff.support,
          ‖f.coeff y‖ ^ 2 * (1 + (wordLength (S : Set G) y : ℝ)) ^ 5) * l2Norm ξ := h1
    _ ≤ K * (Real.sqrt ((1 + (M : ℝ)) ^ 5) *
          sobolevNorm (fun g => (wordLength (T : Set G) g : ℝ)) (5 / 2) f) * l2Norm ξ := by
        apply mul_le_mul_of_nonneg_right _ hl
        exact mul_le_mul_of_nonneg_left h2 hK
    _ = K * Real.sqrt ((1 + (M : ℝ)) ^ 5) *
          sobolevNorm (fun g => (wordLength (T : Set G) g : ℝ)) (5 / 2) f * l2Norm ξ := by
        ring
