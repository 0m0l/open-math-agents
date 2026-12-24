import OMAStatements.S_mo_212276_linear_bound
import Mathlib

-- Problem: mo-212276-linear-bound
-- Upstream: https://mathoverflow.net/questions/212276-linear-bound
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.LB

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- degree of `x` in colour `a` -/
def d (f : V → V → ℕ) (x : V) (a : ℕ) : ℕ := (univ.filter fun y => y ≠ x ∧ f x y = a).card

/-- light edges -/
def L (f : V → V → ℕ) (x y : V) : Prop := x ≠ y ∧ d f x (f x y) ≤ 9 ∧ d f y (f x y) ≤ 9

instance (f : V → V → ℕ) (x y : V) : Decidable (L f x y) := by unfold L; infer_instance

lemma L_symm {f : V → V → ℕ} (hf : ∀ x y, f x y = f y x) {x y : V} (h : L f x y) : L f y x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, ?_, ?_⟩
  · rw [hf y x]; exact h3
  · rw [hf y x]; exact h2

def N (f : V → V → ℕ) (a : ℕ) (x : V) : Finset V := univ.filter fun y => L f x y ∧ f x y = a

lemma N_card (f : V → V → ℕ) (a : ℕ) (x : V) : (N f a x).card ≤ 9 := by
  rcases (N f a x).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h]; simp
  · simp only [N, mem_filter, mem_univ, true_and] at hy
    have h2 := hy.1.2.1
    rw [hy.2] at h2
    refine le_trans (card_le_card ?_) h2
    intro z hz
    simp only [N, mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.1.symm, hz.2⟩

lemma heavy (f : V → V → ℕ)
    (h4 : ∀ x x' y z : V, x ≠ x' → y ≠ z → x ≠ y → x ≠ z → x' ≠ y → x' ≠ z →
      f x y = f x z → f x' y = f x' z → False) :
    9 * (univ.filter fun p : V × V => p.1 ≠ p.2 ∧ 9 < d f p.1 (f p.1 p.2)).card
      ≤ Fintype.card V * Fintype.card V := by
  set H := univ.filter fun p : V × V => p.1 ≠ p.2 ∧ 9 < d f p.1 (f p.1 p.2) with hH
  let G : V × V → Finset V := fun p =>
    (univ.filter fun y => y ≠ p.1 ∧ f p.1 y = f p.1 p.2).erase p.2
  have h1 : 9 * H.card ≤ (H.sigma G).card := by
    rw [card_sigma, mul_comm, ← smul_eq_mul]
    apply card_nsmul_le_sum
    intro p hp
    simp only [hH, mem_filter, mem_univ, true_and] at hp
    have h2 := hp.2
    unfold d at h2
    have h3 := pred_card_le_card_erase
      (s := univ.filter fun y => y ≠ p.1 ∧ f p.1 y = f p.1 p.2) (a := p.2)
    show 9 ≤ ((univ.filter fun y => y ≠ p.1 ∧ f p.1 y = f p.1 p.2).erase p.2).card
    omega
  refine h1.trans ?_
  rw [← Fintype.card_prod, ← card_univ]
  apply card_le_card_of_injOn (fun q => (q.1.2, q.2)) (fun _ _ => by simp)
  rintro ⟨⟨x, y⟩, z⟩ hq ⟨⟨x', y'⟩, z'⟩ hq' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [G, hH, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and,
    mem_erase] at hq hq'
  by_cases hx : x = x'
  · subst hx; rfl
  · exact (h4 x x' y z hx hq.2.1.symm hq.1.1 hq.2.2.1.symm hq'.1.1 hq'.2.2.1.symm
      hq.2.2.2.symm hq'.2.2.2.symm).elim

lemma light (f : V → V → ℕ) (hf : ∀ x y, f x y = f y x)
    (h4 : ∀ x x' y z : V, x ≠ x' → y ≠ z → x ≠ y → x ≠ z → x' ≠ y → x' ≠ z →
      f x y = f x z → f x' y = f x' z → False) :
    7 * (Fintype.card V * Fintype.card V) ≤
      9 * (∑ x : V, (univ.filter fun y => L f x y).card) + 9 * Fintype.card V := by
  have h1 := heavy f h4
  set H := univ.filter fun p : V × V => p.1 ≠ p.2 ∧ 9 < d f p.1 (f p.1 p.2) with hH
  have h2 : (univ : Finset (V × V)) ⊆
      ((univ.filter fun p : V × V => L f p.1 p.2) ∪ (H ∪ H.image Prod.swap)) ∪
        univ.image (fun x : V => (x, x)) := by
    rintro ⟨x, y⟩ -
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_image, hH, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    by_cases hxy : x = y
    · right; exact ⟨x, rfl, hxy⟩
    left
    by_cases ha : 9 < d f x (f x y)
    · right; left; exact ⟨hxy, ha⟩
    by_cases hb : 9 < d f y (f x y)
    · right; right; exact ⟨y, x, ⟨Ne.symm hxy, by rw [hf y x]; exact hb⟩, rfl, rfl⟩
    left; exact ⟨hxy, by omega, by omega⟩
  have h3 := card_le_card h2
  have h5 := card_union_le ((univ.filter fun p : V × V => L f p.1 p.2) ∪ (H ∪ H.image Prod.swap))
        (univ.image (fun x : V => (x, x)))
  have h6 := card_union_le (univ.filter fun p : V × V => L f p.1 p.2) (H ∪ H.image Prod.swap)
  have h7 := card_union_le H (H.image Prod.swap)
  have h8 : (H.image Prod.swap).card ≤ H.card := card_image_le
  have h9 : (univ.image (fun x : V => (x, x))).card ≤ Fintype.card V := card_image_le
  have h10 : (univ.filter fun p : V × V => L f p.1 p.2).card
      = ∑ x : V, (univ.filter fun y => L f x y).card := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type]
  rw [card_univ, Fintype.card_prod] at h3
  omega

/-- light cherries -/
def S (f : V → V → ℕ) : Finset (Σ _ : V, V × V) :=
  univ.sigma fun v => (univ.filter fun y => L f v y).offDiag

lemma S_card (f : V → V → ℕ) (hf : ∀ x y, f x y = f y x)
    (h4 : ∀ x x' y z : V, x ≠ x' → y ≠ z → x ≠ y → x ≠ z → x' ≠ y → x' ≠ z →
      f x y = f x z → f x' y = f x' z → False) (hn : 4 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) ^ 3 / 4 - (Fintype.card V : ℝ) ^ 2 ≤ ((S f).card : ℝ) := by
  have h1 := light f hf h4
  set l : V → ℕ := fun x => (univ.filter fun y => L f x y).card with hl
  have h2 : (S f).card + ∑ x, l x = ∑ x, l x ^ 2 := by
    unfold S
    rw [card_sigma, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [offDiag_card, sq]
    exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have h3 : (∑ x, l x) ^ 2 ≤ Fintype.card V * ∑ x, l x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := l)
    simpa using this
  have h5 : ∑ x, l x ≤ Fintype.card V * Fintype.card V := by
    have : ∑ x, l x ≤ ∑ _x : V, Fintype.card V := sum_le_sum fun x _ => card_le_univ _
    simpa using this
  change 7 * _ ≤ 9 * (∑ x, l x) + _ at h1
  generalize (∑ x, l x) = A at *
  generalize (∑ x, l x ^ 2) = B at *
  generalize (S f).card = s at *
  generalize Fintype.card V = n at *
  have r1 : (7 : ℝ) * (n * n) ≤ 9 * A + 9 * n := by exact_mod_cast h1
  have r2 : (s : ℝ) + A = B := by exact_mod_cast h2
  have r3 : (A : ℝ) ^ 2 ≤ n * B := by exact_mod_cast h3
  have r5 : (A : ℝ) ≤ n * n := by exact_mod_cast h5
  have r6 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have r7 : (n : ℝ) ^ 2 / 2 ≤ A := by nlinarith
  have r8 : ((n : ℝ) ^ 2 / 2) ^ 2 ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) r7 2
  have r9 : (n : ℝ) * (n ^ 3 / 4) ≤ n * B := by nlinarith
  have r10 := le_of_mul_le_mul_left r9 (by linarith)
  nlinarith

lemma avoid (f : V → V → ℕ) (hf : ∀ x y, f x y = f y x) (a b : ℕ)
    (hP : 2187 < ((S f).filter fun p => (f p.1 p.2.1, f p.1 p.2.2) = (a, b)).card)
    (F : Finset V) (hF : F.card ≤ 9) :
    ∃ u v w : V, u ∉ F ∧ v ∉ F ∧ w ∉ F ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ f u v = a ∧ f v w = b := by
  by_contra hcon
  let Q : V → Finset (Σ _ : V, V × V) := fun x =>
    ((N f a x ×ˢ N f b x).image fun q => ⟨x, q⟩) ∪
    (((N f a x).biUnion fun v => (N f b v).image fun w => ⟨v, (x, w)⟩) ∪
     ((N f b x).biUnion fun v => (N f a v).image fun u => ⟨v, (u, x)⟩))
  have hQ : ∀ x, (Q x).card ≤ 243 := by
    intro x
    have e1 : ((N f a x ×ˢ N f b x).image
        fun q => (⟨x, q⟩ : Σ _ : V, V × V)).card ≤ 9 * 9 :=
      card_image_le.trans (by
        rw [card_product]; exact Nat.mul_le_mul (N_card f a x) (N_card f b x))
    have e2 : ((N f a x).biUnion fun v => (N f b v).image
        fun w => (⟨v, (x, w)⟩ : Σ _ : V, V × V)).card ≤ 9 * 9 :=
      (card_biUnion_le_card_mul _ _ 9 fun v _ => card_image_le.trans (N_card f b v)).trans
        (Nat.mul_le_mul_right 9 (N_card f a x))
    have e3 : ((N f b x).biUnion fun v => (N f a v).image
        fun u => (⟨v, (u, x)⟩ : Σ _ : V, V × V)).card ≤ 9 * 9 :=
      (card_biUnion_le_card_mul _ _ 9 fun v _ => card_image_le.trans (N_card f a v)).trans
        (Nat.mul_le_mul_right 9 (N_card f b x))
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add e1 ((card_union_le _ _).trans (Nat.add_le_add e2 e3))).trans ?_
    norm_num
  have hsub : ((S f).filter fun p => (f p.1 p.2.1, f p.1 p.2.2) = (a, b)) ⊆ F.biUnion Q := by
    rintro ⟨v, u, w⟩ hp
    simp only [S, mem_filter, mem_sigma, mem_univ, true_and, mem_offDiag, Prod.mk.injEq] at hp
    obtain ⟨⟨h1, h2, h3⟩, h5, h6⟩ := hp
    have hmem : u ∈ F ∨ v ∈ F ∨ w ∈ F := by
      by_contra hno
      simp only [not_or] at hno
      exact hcon ⟨u, v, w, hno.1, hno.2.1, hno.2.2, h1.1.symm, h2.1, h3, by rw [hf]; exact h5, h6⟩
    rw [mem_biUnion]
    have n1 : u ∈ N f a v := by simp [N, h1, h5]
    have n2 : w ∈ N f b v := by simp [N, h2, h6]
    have n3 : v ∈ N f a u := by simp [N, L_symm hf h1, hf u v, h5]
    have n4 : v ∈ N f b w := by simp [N, L_symm hf h2, hf w v, h6]
    rcases hmem with h | h | h
    · refine ⟨u, h, mem_union_right _ (mem_union_left _ ?_)⟩
      exact mem_biUnion.2 ⟨v, n3, mem_image.2 ⟨w, n2, rfl⟩⟩
    · refine ⟨v, h, mem_union_left _ ?_⟩
      exact mem_image.2 ⟨(u, w), mem_product.2 ⟨n1, n2⟩, rfl⟩
    · refine ⟨w, h, mem_union_right _ (mem_union_right _ ?_)⟩
      exact mem_biUnion.2 ⟨v, n4, mem_image.2 ⟨u, n1, rfl⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le_card_mul F Q 243 fun x _ => hQ x
  have h3 := Nat.mul_le_mul_right 243 hF
  omega

omit [Fintype V] [DecidableEq V] in
lemma inj4 (x x' y z : V) (h1 : x ≠ x') (h2 : y ≠ z) (h3 : x ≠ y) (h5 : x ≠ z)
    (h6 : x' ≠ y) (h7 : x' ≠ z) :
    Function.Injective (![x, y, x', z] : Fin (2 * 2) → V) := by
  have hnd : [x, y, x', z].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h3, h1, h5⟩, ⟨h6.symm, h2⟩, h7⟩
  have he : List.ofFn (![x, y, x', z] : Fin (2 * 2) → V) = [x, y, x', z] := rfl
  exact List.nodup_ofFn.1 (he ▸ hnd)

end OMA.LB

open Finset OMA.LB OMA.S_mo_212276_linear_bound in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212276_linear_bound.main) := by
  rintro ⟨β, hβ, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (2187 * β ^ 2 + 1))
  obtain ⟨c, hc, hcyc⟩ := h (m + 4) (by omega)
  let f : Fin (m + 4) → Fin (m + 4) → ℕ := fun x y => c s(x, y)
  have hf : ∀ x y, f x y = f y x := fun x y => by simp only [f, Sym2.eq_swap]
  have h4 : ∀ x x' y z : Fin (m + 4), x ≠ x' → y ≠ z → x ≠ y → x ≠ z → x' ≠ y → x' ≠ z →
      f x y = f x z → f x' y = f x' z → False := by
    intro x x' y z h1 h2 h3 h5 h6 h7 e1 e2
    have hv : Function.Injective (![x, y, x', z] : Fin (2 * 2) → Fin (m + 4)) :=
      inj4 x x' y z h1 h2 h3 h5 h6 h7
    have := hcyc 2 le_rfl _ hv
    have hs : cycleColours (t := 2) c (![x, y, x', z] : Fin (2 * 2) → Fin (m + 4))
        ≤ ({f x y, f x' y} : Finset ℕ).card := by
      apply card_le_card
      intro k hk
      obtain ⟨i, -, rfl⟩ := mem_image.1 hk
      have e3 := hf y x'
      have e4 := hf z x
      fin_cases i
      · exact mem_insert.2 (Or.inl rfl)
      · exact mem_insert.2 (Or.inr (mem_singleton.2 e3))
      · exact mem_insert.2 (Or.inr (mem_singleton.2 e2.symm))
      · exact mem_insert.2 (Or.inl (e4.trans e1.symm))
    have := hs.trans card_le_two
    omega
  have hS := S_card f hf h4 (by simp)
  set C := (univ.filter fun e : Sym2 (Fin (m + 4)) => ¬ e.IsDiag).image c with hC
  have hCc : (C.card : ℝ) ≤ β * ((m + 4 : ℕ) : ℝ) := hc
  have hfC : ∀ x y, x ≠ y → f x y ∈ C := fun x y hxy =>
    mem_image.2 ⟨s(x, y), by simp [hxy], rfl⟩
  have hlt : (C ×ˢ C).card * 2187 < (S f).card := by
    rw [card_product]
    rw [Fintype.card_fin] at hS
    have hn : (m : ℝ) < ((m + 4 : ℕ) : ℝ) := by push_cast; linarith
    generalize ((m + 4 : ℕ) : ℝ) = n at *
    have hn0 : 0 < n := by nlinarith [sq_nonneg β]
    have q1 : (C.card : ℝ) * C.card ≤ (β * n) * (β * n) :=
      mul_le_mul hCc hCc (by positivity) (by positivity)
    have q2 : n ^ 2 * (4 * (2187 * β ^ 2 + 1)) < n ^ 2 * n :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have : (C.card : ℝ) * C.card * 2187 < (S f).card := by nlinarith
    exact_mod_cast this
  obtain ⟨⟨a, b⟩, -, hP⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun p : (Σ _ : Fin (m + 4), Fin (m + 4) × Fin (m + 4)) => (f p.1 p.2.1, f p.1 p.2.2))
    (t := C ×ˢ C) (by
      rintro ⟨v, u, w⟩ hp
      simp only [S, mem_sigma, mem_univ, true_and, mem_offDiag, mem_filter] at hp
      exact mem_product.2 ⟨hfC _ _ hp.1.1, hfC _ _ hp.2.1.1⟩) hlt
  have key := avoid f hf a b hP
  obtain ⟨u1, v1, w1, -, -, -, a1, a2, a3, a4, a5⟩ := key ∅ (by simp)
  obtain ⟨u2, v2, w2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := key {u1, v1, w1}
    (card_le_three.trans (by norm_num))
  obtain ⟨u3, v3, w3, c1, c2, c3, c4, c5, c6, c7, c8⟩ := key {u1, v1, w1, u2, v2, w2}
    (card_le_six.trans (by norm_num))
  obtain ⟨u4, v4, w4, d1, d2, d3, d4, d5, d6, d7, d8⟩ :=
    key ([u1, v1, w1, u2, v2, w2, u3, v3, w3].toFinset) (List.toFinset_card_le _)
  simp only [mem_insert, mem_singleton, not_or, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, not_false_eq_true, and_true] at b1 b2 b3 c1 c2 c3 d1 d2 d3
  let v : Fin (2 * 6) → Fin (m + 4) := ![u1, v1, w1, u2, v2, w2, u3, v3, w3, u4, v4, w4]
  have hv : Function.Injective v := by
    have hnd : [u1, v1, w1, u2, v2, w2, u3, v3, w3, u4, v4, w4].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
        not_false_eq_true, List.nodup_nil, and_true]
      grind
    have he : List.ofFn v = [u1, v1, w1, u2, v2, w2, u3, v3, w3, u4, v4, w4] := rfl
    exact List.nodup_ofFn.1 (he ▸ hnd)
  have h7 := hcyc 6 (by norm_num) v hv
  have hs : cycleColours c v ≤ ({a, b, f w1 u2, f w2 u3, f w3 u4, f w4 u1} : Finset ℕ).card := by
    apply card_le_card
    intro k hk
    obtain ⟨i, -, rfl⟩ := mem_image.1 hk
    simp only [mem_insert, mem_singleton]
    fin_cases i
    · exact Or.inl a4
    · exact Or.inr (Or.inl a5)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl b7
    · exact Or.inr (Or.inl b8)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl c7
    · exact Or.inr (Or.inl c8)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl d7
    · exact Or.inr (Or.inl d8)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have := hs.trans card_le_six
  omega
