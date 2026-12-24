import OMAStatements.S_mo_464215
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_464215

theorem finSumInt_eq' : ∀ (n : Nat) (f : Fin n → Int), finSumInt n f = ∑ i, f i
  | 0, f => by simp [finSumInt]
  | n + 1, f => by rw [finSumInt, finSumInt_eq' n, Fin.sum_univ_castSucc]; rfl

theorem finSumNat_eq' : ∀ (n : Nat) (f : Fin n → Nat), finSumNat n f = ∑ i, f i
  | 0, f => by simp [finSumNat]
  | n + 1, f => by rw [finSumNat, finSumNat_eq' n, Fin.sum_univ_castSucc]; rfl

theorem twoTits_eq' {n : Nat} (adj : Fin n → Fin n → Nat) (x : Fin n → Int) :
    twoTits adj x = ∑ i, x i * (2 * x i - ∑ j, (adj i j : ℤ) * x j) := by
  unfold twoTits
  simp only [finSumInt_eq', mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; ring
  · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem reach_trans {n : Nat} {adj : Fin n → Fin n → Nat} {i j k : Fin n}
    (h1 : Reachable adj i j) (h2 : Reachable adj j k) : Reachable adj i k := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact Reachable.step h (ih h2)

theorem reach_symm {n : Nat} {adj : Fin n → Fin n → Nat} (hs : ∀ i j, adj i j = adj j i)
    {i j : Fin n} (h : Reachable adj i j) : Reachable adj j i := by
  induction h with
  | refl _ => exact Reachable.refl _
  | step h _ ih => exact reach_trans ih (Reachable.step (by rw [hs]; exact h) (Reachable.refl _))

theorem reach_inv {n : Nat} {adj : Fin n → Fin n → Nat} {α : Type} (y : Fin n → α)
    (hy : ∀ i j, 0 < adj i j → y i = y j) {i j : Fin n} (h : Reachable adj i j) : y i = y j := by
  induction h with
  | refl _ => rfl
  | step h _ ih => exact (hy _ _ h).trans ih

theorem eigen' {r : Nat} (M : McKayDatum r) (i : Fin (r + 1)) :
    ∑ j, ((M.adj i j : ℤ) * (M.dim j : ℤ)) = 2 * (M.dim i : ℤ) := by
  have := M.dim_eigen i
  rw [finSumNat_eq'] at this
  exact_mod_cast this

theorem real_id {r : Nat} (M : McKayDatum r) (x : Fin (r + 1) → Int) :
    2 * ((twoTits M.adj x : ℤ) : ℝ) = ∑ i, ∑ j, (M.adj i j : ℝ) * (M.dim i : ℝ) * (M.dim j : ℝ) *
      ((x i : ℝ) / (M.dim i : ℝ) - (x j : ℝ) / (M.dim j : ℝ)) ^ 2 := by
  have hD : ∀ i, (M.dim i : ℝ) ≠ 0 := fun i => by have := M.dim_pos i; positivity
  have hE : ∀ i, ∑ j, (M.adj i j : ℝ) * (M.dim j : ℝ) = 2 * (M.dim i : ℝ) := by
    intro i; have := eigen' M i; exact_mod_cast this
  have h1 : ∀ i j, (M.adj i j : ℝ) * (M.dim i : ℝ) * (M.dim j : ℝ) *
      ((x i : ℝ) / (M.dim i : ℝ) - (x j : ℝ) / (M.dim j : ℝ)) ^ 2 =
      (M.adj i j : ℝ) * (M.dim j : ℝ) * ((x i : ℝ) ^ 2 / (M.dim i : ℝ)) +
      (M.adj j i : ℝ) * (M.dim i : ℝ) * ((x j : ℝ) ^ 2 / (M.dim j : ℝ)) -
      2 * ((M.adj i j : ℝ) * (x i : ℝ) * (x j : ℝ)) := by
    intro i j; rw [M.adj_symm j i]; field_simp [hD i, hD j]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (M.adj j i : ℝ) * (M.dim i : ℝ) * ((x j : ℝ) ^ 2 / (M.dim j : ℝ)))]
  have h2 : ∀ i, ∑ j, (M.adj i j : ℝ) * (M.dim j : ℝ) * ((x i : ℝ) ^ 2 / (M.dim i : ℝ)) =
      2 * (x i : ℝ) ^ 2 := by
    intro i; rw [← Finset.sum_mul, hE i]; field_simp [hD i]
  simp only [h2, twoTits_eq']
  push_cast
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  have e1 : ∀ i j, (2:ℝ) * ((x i:ℝ) * ((M.adj i j:ℝ) * x j)) = 2 * ((M.adj i j : ℝ) * x i * x j) :=
    fun i j => by ring
  have e2 : ∀ i, (x i:ℝ) * (2 * x i) = 2 * (x i : ℝ) ^ 2 := fun i => by ring
  simp only [e1, e2, ← Finset.mul_sum]
  ring

theorem term_nonneg {r : Nat} (M : McKayDatum r) (x : Fin (r + 1) → Int) (i j : Fin (r + 1)) :
    0 ≤ (M.adj i j : ℝ) * (M.dim i : ℝ) * (M.dim j : ℝ) *
      ((x i : ℝ) / (M.dim i : ℝ) - (x j : ℝ) / (M.dim j : ℝ)) ^ 2 := by positivity

theorem tits_nonneg {r : Nat} (M : McKayDatum r) (x : Fin (r + 1) → Int) :
    0 ≤ twoTits M.adj x := by
  have h := real_id M x
  have : (0:ℝ) ≤ ∑ i, ∑ j, (M.adj i j : ℝ) * (M.dim i : ℝ) * (M.dim j : ℝ) *
      ((x i : ℝ) / (M.dim i : ℝ) - (x j : ℝ) / (M.dim j : ℝ)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => term_nonneg M x i j))
  have : (0:ℝ) ≤ ((twoTits M.adj x : ℤ) : ℝ) := by linarith
  exact_mod_cast this

theorem tits_zero {r : Nat} (M : McKayDatum r) (x : Fin (r + 1) → Int) :
    twoTits M.adj x = 0 ↔ ∀ i j, x i * (M.dim j : Int) = x j * (M.dim i : Int) := by
  have hD : ∀ i, (M.dim i : ℝ) ≠ 0 := fun i => by have := M.dim_pos i; positivity
  constructor
  · intro h0
    have h := real_id M x
    rw [h0] at h
    simp only [Int.cast_zero, mul_zero] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => term_nonneg M x i j))).1 h.symm
    have hy : ∀ i j, 0 < M.adj i j → (x i : ℝ) / (M.dim i : ℝ) = (x j : ℝ) / (M.dim j : ℝ) := by
      intro i j hij
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => term_nonneg M x i j)).1
        (hz i (Finset.mem_univ _)) j (Finset.mem_univ _)
      have hp : (0:ℝ) < (M.adj i j : ℝ) * (M.dim i : ℝ) * (M.dim j : ℝ) := by
        have := M.dim_pos i; have := M.dim_pos j; positivity
      have h2 := (mul_eq_zero.1 this).resolve_left hp.ne'
      have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      linarith
    intro i j
    have := reach_inv (fun i => (x i : ℝ) / (M.dim i : ℝ)) hy (M.connected i j)
    field_simp [hD i, hD j] at this
    exact_mod_cast (by linarith : (x i : ℝ) * (M.dim j : ℝ) = (x j : ℝ) * (M.dim i : ℝ))
  · intro hx
    have hx' : ∀ i, x i = x ⟨0, Nat.zero_lt_succ r⟩ * (M.dim i : ℤ) := by
      intro i; have := hx i ⟨0, Nat.zero_lt_succ r⟩; rw [M.dim_zero] at this; simpa using this
    rw [twoTits_eq']
    apply Finset.sum_eq_zero
    intro i _
    have : ∑ j, (M.adj i j : ℤ) * x j = x ⟨0, Nat.zero_lt_succ r⟩ * (2 * (M.dim i : ℤ)) := by
      rw [← eigen' M i, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; rw [hx' j]; ring
    rw [this, hx' i]; ring

theorem posdef_contra {n : Nat} {A : Fin n → Fin n → Nat} (hp : IsPosDef A) (x : Fin n → Int)
    (hx : ∃ i, x i ≠ 0) (hl : ∀ i, x i * (2 * x i - ∑ j, (A i j : ℤ) * x j) ≤ 0) : False := by
  have h1 := hp x hx
  rw [twoTits_eq'] at h1
  have : ∑ i, x i * (2 * x i - ∑ j, (A i j : ℤ) * x j) ≤ 0 := Finset.sum_nonpos (fun i _ => hl i)
  omega

theorem sum_ge_finset {n : Nat} (f : Fin n → ℤ) (hf : ∀ j, 0 ≤ f j) (s : Finset (Fin n)) :
    ∑ j ∈ s, f j ≤ ∑ j, f j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hf j)

theorem sum_ge_one {n : Nat} (f : Fin n → ℤ) (hf : ∀ j, 0 ≤ f j) (j : Fin n) :
    f j ≤ ∑ j, f j := by
  simpa using sum_ge_finset f hf {j}

theorem sum_ge_two {n : Nat} (f : Fin n → ℤ) (hf : ∀ j, 0 ≤ f j) (j k : Fin n) (h : j ≠ k) :
    f j + f k ≤ ∑ j, f j := by
  have := sum_ge_finset f hf {j, k}
  rwa [Finset.sum_pair h] at this

theorem sum_ge_three {n : Nat} (f : Fin n → ℤ) (hf : ∀ j, 0 ≤ f j) (j k l : Fin n) (h1 : j ≠ k)
    (h2 : j ≠ l) (h3 : k ≠ l) : f j + f k + f l ≤ ∑ j, f j := by
  have := sum_ge_finset f hf {j, k, l}
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3] at this
  linarith

theorem simply_laced_gen {n : Nat} {A : Fin n → Fin n → Nat} (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (hp : IsPosDef A) : IsSimplyLaced A := by
  refine ⟨hd, fun i j => ?_⟩
  by_contra hc
  push Not at hc
  have hij : i ≠ j := by rintro rfl; rw [hd] at hc; omega
  let x : Fin n → ℤ := fun k => if k = i ∨ k = j then 1 else 0
  have hx0 : ∀ k, 0 ≤ x k := fun k => by simp only [x]; split_ifs <;> norm_num
  apply posdef_contra hp x ⟨i, by simp [x]⟩
  intro k
  by_cases hk : k = i ∨ k = j
  · have hxk : x k = 1 := by simp [x, hk]
    rw [hxk]
    have hb : 2 ≤ ∑ l, (A k l : ℤ) * x l := by
      rcases hk with rfl | rfl
      · have := sum_ge_one (fun l => (A k l : ℤ) * x l) (fun l => mul_nonneg (by positivity) (hx0 l)) j
        simp only [x, or_true, if_true, mul_one] at this
        have : (2:ℤ) ≤ A k j := by exact_mod_cast hc
        linarith
      · have := sum_ge_one (fun l => (A k l : ℤ) * x l) (fun l => mul_nonneg (by positivity) (hx0 l)) i
        simp only [x, true_or, if_true, mul_one] at this
        have : (2:ℤ) ≤ A k i := by rw [hs]; exact_mod_cast hc
        linarith
    linarith
  · have hxk : x k = 0 := by simp [x, hk]
    rw [hxk]; simp

theorem deg4_gen {n : Nat} {A : Fin n → Fin n → Nat} (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (hp : IsPosDef A) : ¬ HasDegreeGeFour A := by
  rintro ⟨u, nb, hinj, hadj⟩
  have hne : ∀ a, nb a ≠ u := by
    intro a h; have := hadj a; rw [h, hd] at this; omega
  let x : Fin n → ℤ := fun k => if k = u then 2 else if ∃ a, nb a = k then 1 else 0
  have hx0 : ∀ k, 0 ≤ x k := fun k => by simp only [x]; split_ifs <;> norm_num
  have hxnb : ∀ a, x (nb a) = 1 := fun a => by simp [x, hne a]
  apply posdef_contra hp x ⟨u, by simp [x]⟩
  intro k
  have hf : ∀ k, ∀ l, 0 ≤ (A k l : ℤ) * x l := fun k l => mul_nonneg (by positivity) (hx0 l)
  by_cases hku : k = u
  · subst hku
    have hxk : x k = 2 := by simp [x]
    rw [hxk]
    have := sum_ge_finset (fun l => (A k l : ℤ) * x l) (hf k) (Finset.univ.image nb)
    rw [Finset.sum_image (fun a _ b _ h => hinj a b h)] at this
    simp only [hxnb, mul_one, Fin.sum_univ_four] at this
    have h0 := hadj 0; have h1 := hadj 1; have h2 := hadj 2; have h3 := hadj 3
    have : (1:ℤ) ≤ A k (nb 0) := by exact_mod_cast h0
    have : (1:ℤ) ≤ A k (nb 1) := by exact_mod_cast h1
    have : (1:ℤ) ≤ A k (nb 2) := by exact_mod_cast h2
    have : (1:ℤ) ≤ A k (nb 3) := by exact_mod_cast h3
    nlinarith
  · by_cases hk : ∃ a, nb a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [hxnb]
      have := sum_ge_one (fun l => (A (nb a) l : ℤ) * x l) (hf _) u
      simp only [x, if_true] at this
      have : (1:ℤ) ≤ A (nb a) u := by rw [hs]; exact_mod_cast hadj a
      linarith
    · have hxk : x k = 0 := by simp [x, hku, hk]
      rw [hxk]; simp

theorem cycle_gen {n : Nat} {A : Fin n → Fin n → Nat} (hs : ∀ i j, A i j = A j i)
    (hp : IsPosDef A) (k : Nat) (hk3 : 3 ≤ k) : ¬ HasSimpleCycle A k := by
  rintro ⟨hk, v, hinj, hadj⟩
  let x : Fin n → ℤ := fun l => if ∃ m, v m = l then 1 else 0
  have hx0 : ∀ l, 0 ≤ x l := fun l => by simp only [x]; split_ifs <;> norm_num
  have hxv : ∀ m, x (v m) = 1 := fun m => by simp [x]
  have hf : ∀ k, ∀ l, 0 ≤ (A k l : ℤ) * x l := fun k l => mul_nonneg (by positivity) (hx0 l)
  apply posdef_contra hp x ⟨v ⟨0, by omega⟩, by simp [hxv]⟩
  intro l
  by_cases hl : ∃ m, v m = l
  · obtain ⟨m, rfl⟩ := hl
    rw [hxv]
    have hm := m.isLt
    let mn : Fin k := ⟨(m.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let mp : Fin k := ⟨(m.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hmp : (mp.val + 1) % k = m.val := by
      simp only [mp]
      rw [Nat.mod_add_mod, show m.val + k - 1 + 1 = m.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm]
    have hne : mn ≠ mp := by
      intro h
      have h' := congrArg Fin.val h
      simp only [mn, mp] at h'
      rcases Nat.lt_or_ge (m.val + 1) k with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at h'
        rcases Nat.eq_zero_or_pos m.val with h2 | h2
        · rw [h2, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)] at h'; omega
        · rw [show m.val + k - 1 = (m.val - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h'; omega
      · rw [show m.val + 1 = k by omega, Nat.mod_self] at h'
        rw [show m.val + k - 1 = (m.val - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h'; omega
    have h1 := hadj m
    have h2 := hadj mp
    have e2 : v ⟨(mp.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = v m := by
      congr 1; exact Fin.ext hmp
    rw [e2, hs] at h2
    have := sum_ge_two (fun l => (A (v m) l : ℤ) * x l) (hf _) (v mn) (v mp)
      (fun h => hne (hinj _ _ h))
    simp only [hxv, mul_one] at this
    have : (1:ℤ) ≤ A (v m) (v mn) := by exact_mod_cast h1
    have : (1:ℤ) ≤ A (v m) (v mp) := by exact_mod_cast h2
    linarith
  · have hxk : x l = 0 := by simp [x, hl]
    rw [hxk]; simp

theorem branch_gen {n : Nat} {A : Fin n → Fin n → Nat} (hs : ∀ i j, A i j = A j i)
    (hp : IsPosDef A) (k : Nat) (hk2 : 2 ≤ k) : ¬ HasTwoBranchPath A k := by
  rintro ⟨hk, p, a, b, c, d, hinj, hedge, hout, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd⟩
  let x : Fin n → ℤ := fun l => if ∃ i, p i = l then 2 else
    if l = a ∨ l = b ∨ l = c ∨ l = d then 1 else 0
  have hx0 : ∀ l, 0 ≤ x l := fun l => by simp only [x]; split_ifs <;> norm_num
  have hxp : ∀ m, x (p m) = 2 := fun m => by simp [x]
  have hnr : ∀ l, (l = a ∨ l = b ∨ l = c ∨ l = d) → ¬ ∃ i, p i = l := by
    rintro l hl ⟨i, rfl⟩
    have := hout i
    rcases hl with h | h | h | h <;> tauto
  have hxl : ∀ l, (l = a ∨ l = b ∨ l = c ∨ l = d) → x l = 1 := by
    intro l hl; simp only [x, if_neg (hnr l hl), if_pos hl]
  have hf : ∀ k, ∀ l, 0 ≤ (A k l : ℤ) * x l := fun k l => mul_nonneg (by positivity) (hx0 l)
  have hA : ∀ i j, 0 < A i j → (1:ℤ) ≤ A i j := fun i j h => by exact_mod_cast h
  apply posdef_contra hp x ⟨p ⟨0, by omega⟩, by simp [hxp]⟩
  intro l
  by_cases hl : ∃ i, p i = l
  · obtain ⟨m, rfl⟩ := hl
    rw [hxp]
    have hm := m.isLt
    suffices h4 : 4 ≤ ∑ j, (A (p m) j : ℤ) * x j by linarith
    by_cases hm0 : m.val = 0
    · have e : p m = p ⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩ := by congr 1; exact Fin.ext hm0
      have h1 : 0 < A (p ⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩) (p ⟨1, by omega⟩) := hedge 0 (by omega)
      have hp1a : p ⟨1, by omega⟩ ≠ a := (hout _).1
      have hp1b : p ⟨1, by omega⟩ ≠ b := (hout _).2.1
      have := sum_ge_three (fun l => (A (p m) l : ℤ) * x l) (hf _) (p ⟨1, by omega⟩) a b hp1a hp1b hab
      simp only [hxp, hxl a (Or.inl rfl), hxl b (Or.inr (Or.inl rfl)), mul_one] at this
      rw [e] at this ⊢
      have := hA _ _ h1; have := hA _ _ ha; have := hA _ _ hb
      linarith
    by_cases hml : m.val = k - 1
    · have e : p m = p ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk) (by decide)⟩ := by
        congr 1; exact Fin.ext hml
      have h1 := hedge (k - 2) (by omega)
      have e2 : p ⟨k - 2 + 1, by omega⟩ = p m := by congr 1; apply Fin.ext; simp; omega
      rw [e2, hs] at h1
      have hp1a : p ⟨k - 2, by omega⟩ ≠ c := (hout _).2.2.1
      have hp1b : p ⟨k - 2, by omega⟩ ≠ d := (hout _).2.2.2
      have := sum_ge_three (fun l => (A (p m) l : ℤ) * x l) (hf _) (p ⟨k - 2, by omega⟩) c d hp1a hp1b hcd
      simp only [hxp, hxl c (Or.inr (Or.inr (Or.inl rfl))), hxl d (Or.inr (Or.inr (Or.inr rfl))),
        mul_one] at this
      rw [← e] at hc hd
      have := hA _ _ h1
      have := hA _ _ hc; have := hA _ _ hd
      linarith
    · have h1 := hedge m.val (by omega)
      have e1 : p ⟨m.val, by omega⟩ = p m := rfl
      rw [e1] at h1
      have h2 := hedge (m.val - 1) (by omega)
      have e2 : p ⟨m.val - 1 + 1, by omega⟩ = p m := by congr 1; apply Fin.ext; simp; omega
      rw [e2, hs] at h2
      have hne : p ⟨m.val + 1, by omega⟩ ≠ p ⟨m.val - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val (hinj _ _ h); simp at this; omega
      have := sum_ge_two (fun l => (A (p m) l : ℤ) * x l) (hf _) _ _ hne
      simp only [hxp, mul_one] at this
      have := hA _ _ h1; have := hA _ _ h2
      linarith
  · by_cases hl' : l = a ∨ l = b ∨ l = c ∨ l = d
    · rw [hxl l hl']
      suffices h2 : 2 ≤ ∑ j, (A l j : ℤ) * x j by linarith
      have key : ∃ q, 0 < A l (p q) := by
        rcases hl' with rfl | rfl | rfl | rfl
        · exact ⟨_, by rw [hs]; exact ha⟩
        · exact ⟨_, by rw [hs]; exact hb⟩
        · exact ⟨_, by rw [hs]; exact hc⟩
        · exact ⟨_, by rw [hs]; exact hd⟩
      obtain ⟨q, hq⟩ := key
      have := sum_ge_one (fun j => (A l j : ℤ) * x j) (hf _) (p q)
      simp only [hxp] at this
      have := hA _ _ hq
      linarith
    · have hxk : x l = 0 := by simp only [x, if_neg hl, if_neg hl']
      rw [hxk]; simp

theorem tits_restr {r : Nat} (adj : Fin (r + 1) → Fin (r + 1) → Nat) (x : Fin r → Int) :
    twoTits (restrAdj adj) x = twoTits adj (Fin.cons 0 x) := by
  rw [twoTits_eq', twoTits_eq', Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, restrAdj]

theorem tits_even {n : Nat} (A : Fin n → Fin n → Nat) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (x : Fin n → Int) : (2:ℤ) ∣ twoTits A x := by
  have key : (2:ℤ) ∣ ∑ i, ∑ j, (A i j : ℤ) * x i * x j := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, ∑ j, (A i j : ℤ) * x i * x j) 2).1
    push_cast at h
    apply h
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
    · intro q _
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc ((A q.1 q.2 : ℕ) : ZMod 2) * (x q.1 : ZMod 2) * (x q.2 : ZMod 2) +
            ((A q.2 q.1 : ℕ) : ZMod 2) * (x q.2 : ZMod 2) * (x q.1 : ZMod 2)
          = 2 * (((A q.1 q.2 : ℕ) : ZMod 2) * (x q.1 : ZMod 2) * (x q.2 : ZMod 2)) := by
            rw [hs q.2 q.1]; ring
        _ = 0 := by rw [h2, zero_mul]
    · intro q _ hq heq
      apply hq
      have : q.1 = q.2 := by rw [Prod.ext_iff] at heq; exact heq.2
      rw [this, hd]; simp
    · intro q _; simp
    · intro q _; rfl
  rw [twoTits_eq']
  have : ∑ i, x i * (2 * x i - ∑ j, (A i j : ℤ) * x j) =
      2 * ∑ i, x i * x i - ∑ i, ∑ j, (A i j : ℤ) * x i * x j := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; ring
    · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [this]
  exact dvd_sub (dvd_mul_right _ _) key

theorem tits_comp {r : Nat} (M : McKayDatum r) (P : Fin r → Prop) [DecidablePred P]
    (hP : ∀ l m, P l → 0 < restrAdj M.adj l m → P m) :
    twoTits M.adj (Fin.cons 0 (fun l => if P l then (M.dim l.succ : ℤ) else 0)) =
      ∑ l, if P l then (M.dim l.succ : ℤ) * (M.adj l.succ 0 : ℤ) else 0 := by
  rw [twoTits_eq', Fin.sum_univ_succ]
  simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : P l
  · simp only [if_pos hl]
    have he := eigen' M l.succ
    rw [Fin.sum_univ_succ] at he ⊢
    simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
    have hdz : (M.dim 0 : ℤ) = 1 := by
      have := M.dim_zero; exact_mod_cast this
    have hs : ∑ m : Fin r, (M.adj l.succ m.succ : ℤ) * (if P m then (M.dim m.succ : ℤ) else 0) =
        ∑ m : Fin r, (M.adj l.succ m.succ : ℤ) * (M.dim m.succ : ℤ) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : P m
      · rw [if_pos hm]
      · rw [if_neg hm]
        have : M.adj l.succ m.succ = 0 := by
          by_contra h0
          exact hm (hP l m hl (Nat.pos_of_ne_zero h0))
        rw [this]; simp
    rw [hs]
    rw [hdz] at he
    linear_combination (-(M.dim l.succ : ℤ)) * he
  · simp [if_neg hl]

theorem restr_conn {r : Nat} (M : McKayDatum r) : IsConnected (restrAdj M.adj) := by
  classical
  intro i j
  by_contra hij
  have hs' : ∀ a b, restrAdj M.adj a b = restrAdj M.adj b a := fun a b => M.adj_symm _ _
  let C : Fin r → Prop := fun l => Reachable (restrAdj M.adj) i l
  have hC : ∀ l m, C l → 0 < restrAdj M.adj l m → C m := fun l m hl h =>
    reach_trans hl (Reachable.step h (Reachable.refl m))
  have hC' : ∀ l m, ¬ C l → 0 < restrAdj M.adj l m → ¬ C m := fun l m hl h hm =>
    hl (reach_trans hm (Reachable.step (by rw [hs']; exact h) (Reachable.refl l)))
  have h1 := tits_comp M C hC
  have h2 := tits_comp M (fun l => ¬ C l) hC'
  have hsum : (∑ l, if C l then (M.dim l.succ : ℤ) * (M.adj l.succ 0 : ℤ) else 0) +
      (∑ l, if ¬ C l then (M.dim l.succ : ℤ) * (M.adj l.succ 0 : ℤ) else 0) = 2 := by
    rw [← Finset.sum_add_distrib]
    have he := eigen' M 0
    rw [Fin.sum_univ_succ, M.adj_diag] at he
    have hdz : (M.dim 0 : ℤ) = 1 := by
      have := M.dim_zero; exact_mod_cast this
    rw [hdz] at he
    simp only [Nat.cast_zero, zero_mul, zero_add, mul_one] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro l _
    rw [M.adj_symm l.succ 0]
    split_ifs <;> simp_all [mul_comm]
  have e1 := tits_even M.adj M.adj_symm M.adj_diag
    (Fin.cons 0 (fun l => if C l then (M.dim l.succ : ℤ) else 0))
  have e2 := tits_even M.adj M.adj_symm M.adj_diag
    (Fin.cons 0 (fun l => if ¬ C l then (M.dim l.succ : ℤ) else 0))
  have n1 := tits_nonneg M (Fin.cons 0 (fun l => if C l then (M.dim l.succ : ℤ) else 0))
  have n2 := tits_nonneg M (Fin.cons 0 (fun l => if ¬ C l then (M.dim l.succ : ℤ) else 0))
  rw [h1] at e1 n1
  rw [h2] at e2 n2
  have hz : twoTits M.adj (Fin.cons 0 (fun l => if C l then (M.dim l.succ : ℤ) else 0)) = 0 ∨
      twoTits M.adj (Fin.cons 0 (fun l => if ¬ C l then (M.dim l.succ : ℤ) else 0)) = 0 := by
    rw [h1, h2]; omega
  rcases hz with hz | hz
  · have := (tits_zero M _).1 hz i.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, zero_mul] at this
    have hci : C i := Reachable.refl i
    rw [if_pos hci] at this
    have := M.dim_pos i.succ; have := M.dim_pos 0
    have : (M.dim i.succ : ℤ) * (M.dim 0 : ℤ) > 0 := by positivity
    linarith
  · have := (tits_zero M _).1 hz j.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, zero_mul] at this
    rw [if_pos hij] at this
    have := M.dim_pos j.succ; have := M.dim_pos 0
    have : (M.dim j.succ : ℤ) * (M.dim 0 : ℤ) > 0 := by positivity
    linarith

theorem part_one {r : Nat} (M : McKayDatum r) :
      (∀ x : Fin (r + 1) → Int, 0 ≤ twoTits M.adj x) ∧
      (∀ x : Fin (r + 1) → Int,
        twoTits M.adj x = 0 ↔ ∀ i j, x i * (M.dim j : Int) = x j * (M.dim i : Int)) ∧
      ¬ IsPosDef M.adj ∧
      IsPosDef (restrAdj M.adj) ∧
      IsConnected (restrAdj M.adj) ∧
      IsSimplyLaced (restrAdj M.adj) ∧
      (∀ k, 3 ≤ k → ¬ HasSimpleCycle (restrAdj M.adj) k) ∧
      ¬ HasDegreeGeFour (restrAdj M.adj) ∧
      (∀ k, 2 ≤ k → ¬ HasTwoBranchPath (restrAdj M.adj) k) := by
  have hs' : ∀ a b, restrAdj M.adj a b = restrAdj M.adj b a := fun a b => M.adj_symm _ _
  have hd' : ∀ a, restrAdj M.adj a a = 0 := fun a => M.adj_diag _
  have hdz : (M.dim 0 : ℤ) = 1 := by
    have := M.dim_zero; exact_mod_cast this
  have hpd : IsPosDef (restrAdj M.adj) := by
    rintro x ⟨i, hi⟩
    rw [tits_restr]
    refine lt_of_le_of_ne (tits_nonneg M _) (fun h => hi ?_)
    have := (tits_zero M _).1 h.symm i.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, zero_mul, hdz, mul_one] at this
    exact this
  refine ⟨tits_nonneg M, tits_zero M, ?_, hpd, restr_conn M, simply_laced_gen hs' hd' hpd,
    fun k hk => cycle_gen hs' hpd k hk, deg4_gen hs' hd' hpd, fun k hk => branch_gen hs' hpd k hk⟩
  intro h
  have h1 := h (fun i => (M.dim i : ℤ)) ⟨0, by rw [hdz]; norm_num⟩
  rw [(tits_zero M _).2 (fun i j => mul_comm _ _)] at h1
  exact lt_irrefl _ h1

theorem conn_hub {n : Nat} {adj : Fin n → Fin n → Nat} (hs : ∀ i j, adj i j = adj j i) (c : Fin n)
    (h : ∀ i, Reachable adj i c) : IsConnected adj := fun i j =>
  reach_trans (h i) (reach_symm hs (h j))

def adjA2 : Fin 3 → Fin 3 → Nat := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
def adjD4 : Fin 5 → Fin 5 → Nat :=
  ![![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![1, 1, 1, 1, 0]]
def adjE6 : Fin 7 → Fin 7 → Nat :=
  ![![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
    ![1, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 1, 1, 1, 0]]

def datA2 : McKayDatum 2 where
  dim := fun _ => 1
  adj := adjA2
  dim_zero := rfl
  dim_pos := fun _ => Nat.one_pos
  adj_symm := by decide
  adj_diag := by decide
  dim_eigen := by decide
  connected := conn_hub (by decide) 0 (fun i => by
    fin_cases i
    · exact Reachable.refl _
    · exact Reachable.step (j := 0) (by decide) (Reachable.refl _)
    · exact Reachable.step (j := 0) (by decide) (Reachable.refl _))

def datD4 : McKayDatum 4 where
  dim := ![1, 1, 1, 1, 2]
  adj := adjD4
  dim_zero := rfl
  dim_pos := by decide
  adj_symm := by decide
  adj_diag := by decide
  dim_eigen := by decide
  connected := conn_hub (by decide) 4 (fun i => by
    fin_cases i
    · exact Reachable.step (j := 4) (by decide) (Reachable.refl _)
    · exact Reachable.step (j := 4) (by decide) (Reachable.refl _)
    · exact Reachable.step (j := 4) (by decide) (Reachable.refl _)
    · exact Reachable.step (j := 4) (by decide) (Reachable.refl _)
    · exact Reachable.refl _)

def datE6 : McKayDatum 6 where
  dim := ![1, 1, 1, 2, 2, 2, 3]
  adj := adjE6
  dim_zero := rfl
  dim_pos := by decide
  adj_symm := by decide
  adj_diag := by decide
  dim_eigen := by decide
  connected := conn_hub (by decide) 6 (fun i => by
    fin_cases i
    · exact Reachable.step (j := 3) (by decide) (Reachable.step (j := 6) (by decide) (Reachable.refl _))
    · exact Reachable.step (j := 4) (by decide) (Reachable.step (j := 6) (by decide) (Reachable.refl _))
    · exact Reachable.step (j := 5) (by decide) (Reachable.step (j := 6) (by decide) (Reachable.refl _))
    · exact Reachable.step (j := 6) (by decide) (Reachable.refl _)
    · exact Reachable.step (j := 6) (by decide) (Reachable.refl _)
    · exact Reachable.step (j := 6) (by decide) (Reachable.refl _)
    · exact Reachable.refl _)

end OMA.S_mo_464215

theorem OMA.solution : type_of% @OMA.S_mo_464215.main := by
  refine ⟨fun r M => OMA.S_mo_464215.part_one M, ⟨OMA.S_mo_464215.datA2, fun _ => rfl, rfl⟩,
    ⟨OMA.S_mo_464215.datD4, rfl, 3, ![0, 1, 2], by decide, by decide⟩,
    ⟨OMA.S_mo_464215.datE6, rfl, by decide⟩⟩
