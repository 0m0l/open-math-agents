import OMAStatements.S_arxiv_2005_07581
import Mathlib

theorem OMA.nr_2005 (x : ℝ) (hx : 0 ≤ x) (z : ℂ) : ‖(x : ℂ) * z‖ = x * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]

theorem OMA.up_2005 (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ)
    (hb : ∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k ∈ Finset.Icc m n, b k‖ ≤ C)
    (hmono : ∀ k, L ≤ k → k + 1 ≤ R → a (k + 1) ≤ a k) (K1 : ℤ) (hK1 : L ≤ K1) (m : ℕ) :
    K1 + m ≤ R →
    ‖∑ k ∈ Finset.Icc K1 (K1 + m), (a k : ℂ) * b k - (a (K1 + m) : ℂ) * ∑ k ∈ Finset.Icc K1 (K1 + m), b k‖
      ≤ C * (a K1 - a (K1 + m)) := by
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hR
    have ih' := ih (by omega)
    set n := K1 + (m : ℤ) with hn
    have e1 : K1 + ((m + 1 : ℕ) : ℤ) = n + 1 := by push_cast; ring
    rw [e1, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have e : (a (n + 1) : ℂ) * b (n + 1) + ∑ k ∈ Finset.Icc K1 n, (a k : ℂ) * b k -
        (a (n + 1) : ℂ) * (b (n + 1) + ∑ k ∈ Finset.Icc K1 n, b k) =
        (∑ k ∈ Finset.Icc K1 n, (a k : ℂ) * b k - (a n : ℂ) * ∑ k ∈ Finset.Icc K1 n, b k) +
        ((a n - a (n + 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc K1 n, b k := by push_cast; ring
    rw [e]
    have hd : 0 ≤ a n - a (n + 1) := by have := hmono n (by omega) (by omega); linarith
    have hB := hb K1 n hK1 (by omega) (by omega)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * (a K1 - a n) + (a n - a (n + 1)) * C := by
          rw [OMA.nr_2005 _ hd]
          exact add_le_add ih' (mul_le_mul_of_nonneg_left hB hd)
      _ = C * (a K1 - a (n + 1)) := by ring

theorem OMA.down_2005 (a : ℤ → ℝ) (b : ℤ → ℂ) (C : ℝ) (L R : ℤ)
    (hb : ∀ m n, L ≤ m → m ≤ n → n ≤ R → ‖∑ k ∈ Finset.Icc m n, b k‖ ≤ C)
    (hmono : ∀ k, L ≤ k → k + 1 ≤ R → a k ≤ a (k + 1)) (K2 : ℤ) (hK2 : K2 ≤ R) (m : ℕ) :
    L ≤ K2 - m →
    ‖∑ k ∈ Finset.Icc (K2 - m) K2, (a k : ℂ) * b k - (a (K2 - m) : ℂ) * ∑ k ∈ Finset.Icc (K2 - m) K2, b k‖
      ≤ C * (a K2 - a (K2 - m)) := by
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hL
    have ih' := ih (by omega)
    set n := K2 - (m : ℤ) with hn
    have e1 : K2 - ((m + 1 : ℕ) : ℤ) = (n - 1) := by push_cast; ring
    have e2 : Finset.Icc (n - 1) K2 = insert (n - 1) (Finset.Icc n K2) := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), sub_add_cancel]
    rw [e1, e2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have e : (a (n - 1) : ℂ) * b (n - 1) + ∑ k ∈ Finset.Icc n K2, (a k : ℂ) * b k -
        (a (n - 1) : ℂ) * (b (n - 1) + ∑ k ∈ Finset.Icc n K2, b k) =
        (∑ k ∈ Finset.Icc n K2, (a k : ℂ) * b k - (a n : ℂ) * ∑ k ∈ Finset.Icc n K2, b k) +
        ((a n - a (n - 1) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc n K2, b k := by push_cast; ring
    rw [e]
    have hd : 0 ≤ a n - a (n - 1) := by
      have := hmono (n - 1) (by omega) (by omega); rw [sub_add_cancel] at this; linarith
    have hB := hb n K2 (by omega) (by omega) hK2
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * (a K2 - a n) + (a n - a (n - 1)) * C := by
          rw [OMA.nr_2005 _ hd]
          exact add_le_add ih' (mul_le_mul_of_nonneg_left hB hd)
      _ = C * (a K2 - a (n - 1)) := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main := by
  intro a b C L R ha hb
  constructor
  · intro hmono K1 K2 h1 h2 h3
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, K2 = K1 + m := ⟨(K2 - K1).toNat, by omega⟩
    have key := OMA.up_2005 a b C L R hb hmono K1 h1 m h3
    have hB := hb K1 (K1 + m) h1 h2 h3
    have ha2 := ha (K1 + m) (by omega) h3
    set S := ∑ k ∈ Finset.Icc K1 (K1 + (m : ℤ)), (a k : ℂ) * b k
    set B := ∑ k ∈ Finset.Icc K1 (K1 + (m : ℤ)), b k
    calc ‖S‖ = ‖(S - (a (K1 + m) : ℂ) * B) + (a (K1 + m) : ℂ) * B‖ := by ring_nf
      _ ≤ ‖S - (a (K1 + m) : ℂ) * B‖ + ‖(a (K1 + m) : ℂ) * B‖ := norm_add_le _ _
      _ ≤ C * (a K1 - a (K1 + m)) + a (K1 + m) * C := by
          rw [OMA.nr_2005 _ ha2]; exact add_le_add key (mul_le_mul_of_nonneg_left hB ha2)
      _ = C * a K1 := by ring
  · intro hmono K1 K2 h1 h2 h3
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, K1 = K2 - m := ⟨(K2 - K1).toNat, by omega⟩
    have key := OMA.down_2005 a b C L R hb hmono K2 h3 m h1
    have hB := hb (K2 - m) K2 h1 h2 h3
    have ha2 := ha (K2 - m) h1 (by omega)
    set S := ∑ k ∈ Finset.Icc (K2 - (m : ℤ)) K2, (a k : ℂ) * b k
    set B := ∑ k ∈ Finset.Icc (K2 - (m : ℤ)) K2, b k
    calc ‖S‖ = ‖(S - (a (K2 - m) : ℂ) * B) + (a (K2 - m) : ℂ) * B‖ := by ring_nf
      _ ≤ ‖S - (a (K2 - m) : ℂ) * B‖ + ‖(a (K2 - m) : ℂ) * B‖ := norm_add_le _ _
      _ ≤ C * (a K2 - a (K2 - m)) + a (K2 - m) * C := by
          rw [OMA.nr_2005 _ ha2]; exact add_le_add key (mul_le_mul_of_nonneg_left hB ha2)
      _ = C * a K2 := by ring
