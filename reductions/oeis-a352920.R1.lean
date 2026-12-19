import OMAStatements.S_oeis_a352920

/-!
A352920. H1 gives an unconditional initial segment of multiples
visited strictly before the predecessor of the all-ones mask.
H2 asks only about the remaining band, when the predecessor is
small. The threshold is linear on taking logs.

Greedy sequence lemmas adapted from @eoin-or's A352923.R1
(blob d081d2ffca8aa9a018797f1e4170bef00b555337).
-/
namespace OMA.R_oeis_a352920_R1
open OMA.S_oeis_a352920

def H1 : Prop :=
  ∀ i n : ℕ, 4 < i → 1 ≤ n → b n = 2^i-1 →
    ∀ q : ℕ, 0 < q → 3*4^(q+1)*11^i < 2*16^i →
      ∃ j : ℕ, j+1 < n ∧ b j = q*2^i

def H2 : Prop :=
  ∀ i n : ℕ, 4 < i → 1 ≤ n → b n = 2^i-1 →
    b (n-1) / 2^i ≤ i →
    ∀ q : ℕ, 0 < q → q ≤ i → 2*16^i ≤ 3*4^(q+1)*11^i →
      ∃ j : ℕ, j < n ∧ b j = q*2^i

theorem length_f (k : ℕ) : (f k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [f,ih]

theorem last (s : ℕ) : b (s+1) = (f s).getLastD 0 := by
  simp [b, List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?,
    List.getLast?_eq_getElem?, length_f]

lemma two_pow_and_eq_zero_of_lt {k a : ℕ} (ha : a < 2 ^ k) : 2 ^ k &&& a = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : k = i
  · subst h
    rw [Nat.testBit_lt_two_pow ha, Bool.and_false]
  · rw [Nat.testBit_two_pow, decide_eq_false h, Bool.false_and]

lemma and_two_pow_eq_zero_of_lt {k a : ℕ} (ha : a < 2 ^ k) : a &&& 2 ^ k = 0 := by
  rw [Nat.and_comm]
  exact two_pow_and_eq_zero_of_lt ha

lemma and_mersenne_eq_self_of_lt {n x : ℕ} (hx : x < 2 ^ n) : x &&& (2 ^ n - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

lemma and_mersenne_eq_zero_iff_dvd {n x : ℕ} : x &&& (2 ^ n - 1) = 0 ↔ 2 ^ n ∣ x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.dvd_iff_mod_eq_zero]

-- 2. Well-definedness, positivity, disjointness, injectivity, and greedy minimality of A109812

lemma mem_le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 1 := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

lemma getLastD_le_foldr_max (l : List ℕ) : l.getLastD 0 ≤ l.foldr max 1 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    cases tl with
    | nil => exact le_max_left _ _
    | cons h2 t2 => exact le_trans ih (le_max_right _ _)

lemma getLastD_concat (l : List ℕ) (x d : ℕ) : (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => exact ih

lemma step_set_nonempty (k : ℕ) :
    ({m : ℕ | 0 < m ∧ m ∉ f k ∧ m &&& (f k).getLastD 0 = 0}).Nonempty := by
  let B : ℕ := (f k).foldr max 1
  refine ⟨2 ^ B, by positivity, ?_, ?_⟩
  · intro hmem
    have hle : 2 ^ B ≤ B := mem_le_foldr_max hmem
    exact Nat.not_lt_of_ge hle B.lt_two_pow_self
  · apply two_pow_and_eq_zero_of_lt
    exact lt_of_le_of_lt (getLastD_le_foldr_max (f k)) B.lt_two_pow_self

lemma step_sInf_mem (k : ℕ) :
    let m := sInf {m : ℕ | 0 < m ∧ m ∉ f k ∧ m &&& (f k).getLastD 0 = 0}
    0 < m ∧ m ∉ f k ∧ m &&& (f k).getLastD 0 = 0 :=
  Nat.sInf_mem (step_set_nonempty k)

lemma mem_build_iff_exists_c (k x : ℕ) :
    x ∈ f k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ b i = x := by
  induction k with
  | zero =>
    simp only [f, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, rfl⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have hi : i = 1 := by omega
      subst hi
      rfl
  | succ k ih =>
    have hlast : b (k + 2) =
        sInf {m : ℕ | 0 < m ∧ m ∉ f k ∧ m &&& (f k).getLastD 0 = 0} := by
      simp [last, f]
    simp only [f, List.mem_append, List.mem_singleton, ih, ← hlast]
    constructor
    · rintro (⟨i, hi1, hik, rfl⟩ | rfl)
      · exact ⟨i, hi1, by omega, rfl⟩
      · exact ⟨k + 2, by omega, le_rfl, rfl⟩
    · rintro ⟨i, hi1, hik2, rfl⟩
      by_cases hik : i ≤ k + 1
      · exact Or.inl ⟨i, hi1, hik, rfl⟩
      · have hi_eq : i = k + 2 := by omega
        subst hi_eq
        exact Or.inr rfl

lemma c_pos {s : ℕ} (hs : 1 ≤ s) : 0 < b s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  cases d with
  | zero => decide
  | succ k =>
    have h := step_sInf_mem k
    have heq : b (1 + (k + 1)) =
        sInf {m : ℕ | 0 < m ∧ m ∉ f k ∧ m &&& (f k).getLastD 0 = 0} := by
      have : 1 + (k + 1) = k + 2 := by omega
      rw [this]
      simp [last, f]
    rw [heq]
    exact h.1

lemma c_disjoint_succ {s : ℕ} (hs : 1 ≤ s) : b s &&& b (s + 1) = 0 := by
  have h := step_sInf_mem (s - 1)
  have hs1 : b s = (f (s - 1)).getLastD 0 := by
    exact (congrArg b (Nat.sub_add_cancel hs)).symm.trans (last _)
  have hs2 : b (s + 1) =
      sInf {m : ℕ | 0 < m ∧ m ∉ f (s - 1) ∧ m &&& (f (s - 1)).getLastD 0 = 0} := by
    have hsub : s = (s - 1) + 1 := by omega
    rw [last, hsub]; simp [f, Nat.sub_add_cancel hs]
  rw [hs1, hs2, Nat.and_comm]
  exact h.2.2

lemma c_not_mem_prefix {s i : ℕ} (hi : 1 ≤ i) (his : i ≤ s) : b (s + 1) ≠ b i := by
  have hs : 1 ≤ s := le_trans hi his
  have h := (step_sInf_mem (s - 1)).2.1
  have hs2 : b (s + 1) =
      sInf {m : ℕ | 0 < m ∧ m ∉ f (s - 1) ∧ m &&& (f (s - 1)).getLastD 0 = 0} := by
    have hsub : s = (s - 1) + 1 := by omega
    rw [last, hsub]; simp [f, Nat.sub_add_cancel hs]
  rw [← hs2] at h
  intro heq
  apply h
  rw [mem_build_iff_exists_c]
  exact ⟨i, hi, by omega, heq.symm⟩

theorem c_injOn : Set.InjOn b (Set.Ici 1) := by
  intro u hu v hv huv
  simp only [Set.mem_Ici] at hu hv
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exfalso
    have hv_eq : v = (v - 1) + 1 := by omega
    rw [hv_eq] at huv
    exact c_not_mem_prefix hu (by omega) huv.symm
  · rfl
  · exfalso
    have hu_eq : u = (u - 1) + 1 := by omega
    rw [hu_eq] at huv
    exact c_not_mem_prefix hv (by omega) huv

lemma c_greedy_min {s m : ℕ} (hs : 1 ≤ s) (hm : 0 < m)
    (hlt : m < b (s + 1)) (hdisj : m &&& b s = 0) :
    ∃ i ≤ s, 1 ≤ i ∧ b i = m := by
  by_contra! hnot
  have hnot_mem : m ∉ f (s - 1) := by
    rw [mem_build_iff_exists_c]
    rintro ⟨i, hi1, his, rfl⟩
    exact hnot i (by omega) hi1 rfl
  have hs1 : b s = (f (s - 1)).getLastD 0 := by exact (congrArg b (Nat.sub_add_cancel hs)).symm.trans (last _)
  have hs2 : b (s + 1) =
      sInf {x : ℕ | 0 < x ∧ x ∉ f (s - 1) ∧ x &&& (f (s - 1)).getLastD 0 = 0} := by
    have hsub : s = (s - 1) + 1 := by omega
    rw [last, hsub]; simp [f, Nat.sub_add_cancel hs]
  rw [hs1] at hdisj
  have hle : b (s + 1) ≤ m := by
    rw [hs2]
    exact Nat.sInf_le ⟨hm, hnot_mem, hdisj⟩
  omega
theorem submask_mono {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hsub : b u &&& b v = b u) : u ≤ v := by
  by_contra! hvu
  have hne : b u ≠ b v := fun h => (ne_of_gt hvu) (c_injOn hu hv h)
  have hle : b u ≤ b v := by
    rw [← hsub]
    exact Nat.and_le_right
  have hlt : b u < b v := lt_of_le_of_ne hle hne
  have hcu_pos : 0 < b u := c_pos hu
  have hv_gt1 : 1 < v := by
    by_contra! hv1
    have hveq : v = 1 := by omega
    rw [hveq, show b 1 = 1 from rfl] at hlt
    omega
  have hdisj_prev : b (v - 1) &&& b v = 0 := by
    have h := c_disjoint_succ (s := v - 1) (by omega)
    have hvs : (v - 1) + 1 = v := by omega
    rw [hvs] at h
    exact h
  have hcu_disj : b u &&& b (v - 1) = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm (b v), hdisj_prev, Nat.and_zero]
  have hv_succ : (v - 1) + 1 = v := by omega
  rw [← hv_succ] at hlt
  obtain ⟨i, hi_le, hi1, hci⟩ := c_greedy_min (by omega) hcu_pos hlt hcu_disj
  have hi_eq_u : i = u := c_injOn hi1 hu hci
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352920.main := by
  intro small band i hi n hn e
  by_cases hm : i < b (n-1) / 2^i
  · exact Or.inr hm
  left
  have hd := c_disjoint_succ hn
  rw [e,Nat.and_comm,and_mersenne_eq_zero_iff_dvd] at hd
  let q := b (n+1) / 2^i
  have eq : q * 2^i = b (n+1) := Nat.div_mul_cancel hd
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by
    rw [h,zero_mul] at eq
    exact (c_pos (s := n+1) (by omega)).ne eq)
  by_contra! h
  have hit : ∃ j, j < n ∧ b j = q*2^i := by
    rcases lt_or_ge (3*4^(q+1)*11^i) (2*16^i) with a | a
    · obtain ⟨j,hj,hb⟩ := small i n hi hn e q hq a
      exact ⟨j,by omega,hb⟩
    · exact band i n hi hn e (by omega) q hq h a
  obtain ⟨j,hj,hb⟩ := hit
  rw [eq] at hb
  have hj' : 1 ≤ j := by
    by_contra! z
    rw [show j = 0 by omega,show b 0 = 0 from rfl] at hb
    exact (c_pos (s := n+1) (by omega)).ne hb
  exact c_not_mem_prefix hj' hj.le hb.symm

end OMA.R_oeis_a352920_R1
